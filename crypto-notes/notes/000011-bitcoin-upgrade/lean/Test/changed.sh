#!/usr/bin/env bash
# The command for check.py mutate --vectors: links the test program with the C code of the changed modules and runs it.
# A failed build exits with 137, which the tool counts as a limit and not as a refusal.
out=$(mktemp -d) && trap 'rm -r "$out"' EXIT
cp .lake/build/bin/vectors.rsp "$out/objects" || exit 137
for c in $(cd "$MUTANT_ROOT" && find . -name '*.c' -printf '%P\n'); do
    leanc -O1 -DNDEBUG -w -c "$MUTANT_ROOT/$c" -o "$out/${c//\//.}.o" || exit 137
    sed -i "s|.*/build/ir/$c.o.export|\"$out/${c//\//.}.o|" "$out/objects"
done
leanc -o "$out/vectors" "@$out/objects" || exit 137
"$out/vectors"
