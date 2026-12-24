#!/bin/bash
# cosim.sh DIR [GEN]: compiles the translation (Rust/Gen, or the folder GEN) with Cosim.lean in DIR, and runs it on the known answers
# of ../code/tests/vectors for 12 sets and 13 selections of routines. Needs a build. SETS is a pattern for the sets' names.
set -euo pipefail; export LC_ALL=C
here=$(cd "$(dirname "$0")/.." && pwd); dir=$(mkdir -p "$1"/Rust/{Gen,Spec} && cd "$1" && pwd); objects=${OBJECTS:-$dir/objects}
cp "${2:-$here/Rust/Gen}"/{Types,Funs}.lean "$dir"/Rust/Gen; cp "$here"/Rust/Spec/{Types,Outside}.lean "$dir"/Rust/Spec; cp "$here"/lean-toolchain "$here"/tools/Cosim.lean "$dir"
path=$(cd "$here"; lake env printenv LEAN_PATH); cd "$dir"
export LEAN_PATH=$dir:$path
# native.py reads the packages in a folder of that name.
mkdir -p packages; IFS=: read -ra parts <<< "$path"; for p in "${parts[@]}"; do p=${p%/.lake/build/lib/lean}; ln -sfn "$p" packages/"${p##*/}"; done
sed -i 's/^noncomputable section//' Rust/Gen/Funs.lean
for m in Rust/Spec/Types Rust/Gen/Types Rust/Spec/Outside Rust/Gen/Funs Cosim; do lean -o $m.olean -c $m.c $m.lean; rm -f "$m.o"; leanc -c -O2 -w $m.c -o $m.o & done
for _ in 1 2 3 4 5; do wait -n; done
[ -e "$objects"/deps.a ] || LEAN_PATH=$(printf %s/.lake/build/lib/lean: "$dir"/packages/*) python3 "$here"/../../000002-fast-p521-p384/proofs/tools-aeneas/native.py "$objects" Aeneas
leanc -o cosim Cosim.o Rust/*/*.o "$objects"/deps.a -rdynamic
ulimit -s 4000000
for set in {,e}FrodoKEM-{1344,976,640}-{AES,SHAKE}; do for form in {0..12}; do echo $set $form; done; done | grep -E "${SETS:-.}" > runs
xargs -P ${JOBS:-$(nproc)} -L 1 ./cosim "$here"/../code/tests/vectors/frodo.txt < runs > result 2> /dev/null || true
grep ^differs result || true
echo "cosim.sh: $(wc -l < runs) runs, $(grep -c ^equal result) checks equal, $(grep -c ^differs result) differ"
! grep -q ^differs result && [ "$(grep -c ' decapsulate$' result)" = $(($(wc -l < runs) + 2 * $(grep -c ' 0$' runs))) ]
