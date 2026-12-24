#!/bin/bash
# local.sh [-s PATH].. [-r 'command'] [-g PATH].. [MODULE..]: runs the command in proofs/ and builds the modules, here. The scripts call $GO in its
# place if that is set: a program with the same options that copies the paths -s to another machine and the paths -g back.
[ -d $(dirname $0)/../../.lake/packages ] || { echo "no .lake/packages: not a Lake directory with its packages" >&2; exit 1; }
cd "$(dirname "$0")"/../.. || exit 1; r=true; while [ "${1:0:1}" = - ]; do [ $1 != -r ] || r=$2; shift 2; done
[ -e "$(tar -tJf generated.tar.xz 2> /dev/null | head -n 1)" ] || bash tools-machine/certificates.sh unpack || exit 1      # lakefile.py lists what is in place
export LEAN_NUM_THREADS=${J:-4} PATH=$PWD/.lake/build/bin:$PATH; python3 tools/lakefile.py --release --serial . > lakefile.toml
bash -c "$r" && { [ $# = 0 ] || { ONLY=Small/ python3 tools-machine/fresh.py; lake build "$@"; }; }
