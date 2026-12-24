#!/usr/bin/env bash
# Makes a copy of the folder code under WORK, patches it unless FORM is base, and prints a report. It builds for x86-64-v3.
#
#   run.sh WORK short|long|base example NAME [WORD...]    an example of serac, under the feature lab
#   run.sh WORK short|long|base rows [WORD...]            the benchmark of serac, summed up by sum.py (streams=whitened
#                                                         builds it under the feature whitened)
#   run.sh WORK short|long|base test CRATE [WORD...]      tests of a crate, under the feature lab
set -euo pipefail
[ "$(uname -m)" = x86_64 ] || { echo "not run: this script needs x86-64" >&2; exit 3; }
here=$(cd "$(dirname "$0")" && pwd)
form=$2 step=$3
mkdir -p "$1"
copy=$(cd "$1" && pwd)/$form
shift 3
if [ ! -d "$copy" ]; then
    mkdir "$copy.new"
    tar -C "$here/../.." --exclude=./target -cf - . | tar -C "$copy.new" -xf -
    cp "$here/keys.rs" "$copy.new/serac/examples/"
    if [ "$form" != base ]; then
        patch -s -p1 -d "$copy.new" <"$here/set87.patch"
        python3 "$copy.new/serac/vectors/make.py" "$form" >"$copy.new/serac/src/tables/data.rs"
    fi
    mv "$copy.new" "$copy"
fi
cd "$copy"
export CARGO_TARGET_DIR=$copy/target
export RUSTFLAGS="-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false"
echo "\$ $form $step $*"
case $step in
    example) cargo run --locked --release --quiet -p serac --features lab --example "$1" -- "${@:2}" ;;
    rows)
        [[ " $* " == *" streams=whitened "* ]] && features=whitened
        cargo bench --locked --quiet -p serac --features "${features:-}" --bench rows -- "$@" | python3 "$here/sum.py"
        ;;
    test) cargo test --locked --release --quiet -p "$1" --features lab "${@:2}" 2>&1 | grep '^test result' | sed 's/; finished in.*//' ;;
esac
