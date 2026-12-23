#!/usr/bin/env bash
# Run Lean FRO Comparator together with the bundled con-ron and nanoda kernels, using a temporary
# configuration derived from comparator.json (which stays portable). Any arguments are passed on
# to `lake comparator`, for example `--paranoid`.
set -euo pipefail
cd "$(dirname "$0")/.."
config=$(mktemp)
trap 'rm -f "$config"' EXIT
python3 - "$config" "$(lean --print-prefix)" <<'PY'
import json
import sys
from pathlib import Path

target, prefix = map(Path, sys.argv[1:])
config = json.loads(Path("comparator.json").read_text())
assert set(config) == {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"}
config["external_kernels"] = {
    "con-ron": [str(prefix / "bin/con-ron"), "--verified"],
    "nanoda": [str(prefix / "bin/nanoda_bin")],
}
target.write_text(json.dumps(config))
PY
lake comparator --config "$config" "$@"
