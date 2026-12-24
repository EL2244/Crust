#!/bin/bash
# vectors.sh [CASES]: runs the definitions of Fips204 on a file of test cases and on keccak-more.txt and edges.txt, and then each planted
# change of plants.tsv until a case fails. CASES is a path from the folder lean, by default
# ../code/common/mldsa/vectors/cases.txt. JOBS sets the number of runs and of plants at once, and LEAN_NUM_THREADS bounds each call
# of lake. PLANTS=no skips the plants, and ONLY is a pattern for the names of the plants to run. The script prints pass and exits with 0 if each case passes and each plant is seen.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 1
root=$PWD jobs=${JOBS:-4}
work=$(mktemp -d) || exit 2
cases=$work/cases.txt
trap 'rm -rf "$work"' EXIT
cat "${1:-../code/common/mldsa/vectors/cases.txt}" run/keccak-more.txt run/edges.txt > "$cases" || { echo fail; exit 1; }
python3 run/edges.py | cmp - run/edges.txt || { echo fail; exit 1; }
ulimit -s unlimited
lake build fips204-vectors > "$work/build.log" 2>&1 || { tail "$work/build.log"; echo fail; exit 1; }
seq 0 $((jobs - 1)) | xargs -P "$jobs" -I{} sh -c '.lake/build/bin/fips204-vectors "$0" {} "$1" > "$2/out.{}"' "$cases" "$jobs" "$work"
cat "$work"/out.* | awk '{print $1, $2, $4}' | sort | uniq -c
grep -hv ' pass$' "$work"/out.*
bad=$(cat "$work"/out.* | grep -cv ' pass$')
[ "$(grep -cvE '^(#|key )' "$cases")" = "$(cat "$work"/out.* | grep -c ' pass$')" ] || bad=1

# A plant is built in a copy of the few files that the program needs. A plant in Keccak would break the proof that the fast
# permutation equals the definition, so the copy runs the definition itself, on the cases for hashes alone. The copy also drops the proofs on kept states.
plant() {
  local name file old new
  IFS=$'\t' read -r name file old new <<< "$1"
  local w=$work/$name/note/lean
  mkdir -p "$w/.lake" "$w/Common" "$w/Fips204/Statement" "$w/Fips204/Proof"
  ln -s "$root"/../../*-standards "$work/$name"
  cd "$root" || return
  cp -r lakefile.toml lake-manifest.json lean-toolchain run "$w"
  cp Common/{Basic,Seal}.lean "$w/Common"
  cp -r Fips204/Run "$w/Fips204"
  cp Fips204/Statement/{Keccak,Algorithms}.lean "$w/Fips204/Statement"
  cp Fips204/Proof/Keccak.lean "$w/Fips204/Proof"
  for x in packages package-overrides.json; do [ ! -e ".lake/$x" ] || ln -s "$root/.lake/$x" "$w/.lake/$x"; done
  cd "$w" || return
  python3 -c 'import sys; f, a, b = [x.replace("\\n", "\n") for x in sys.argv[1:]]; t = open(f).read(); assert t.count(a) == 1; open(f, "w").write(t.replace(a, b))' \
    "$file" "$old" "$new" || { echo "plant $name: not applied"; return; }
  [ "$file" != Fips204/Statement/Keccak.lean ] || printf '%s\n' 'import Fips204.Statement.Algorithms' \
    'def Fips204.Run.fastF := Keccak.keccakF' 'theorem Fips204.Run.fastF_eq : fastF = Keccak.keccakF := rfl' > Fips204/Run/Quick.lean
  sed -i '/^theorem/,/^$/d' Fips204/Run/Stream.lean
  lake build fips204-vectors > build.log 2>&1 || { echo "plant $name: not built, $(grep -m1 error build.log)"; return; }
  local seen list=order
  [ "$file" != Fips204/Statement/Keccak.lean ] || list=hashes
  seen=$(.lake/build/bin/fips204-vectors "$work/$list.txt" 2> /dev/null | grep -m1 -v ' pass$')
  echo "plant $name: ${seen:-not seen}"
  rm -rf "${work:?}/$name"
}
if [ "${PLANTS:-yes}" = yes ]; then
  export -f plant
  export root work
  # The hashes and one case of each kind and set come first, so that most plants show early.
  { grep '^key ' "$cases"; grep -E '^(sha3|shake|cshake|turbo|kmacxof) ' "$cases" | tee "$work/hashes.txt"
    grep -vE '^(#|key |sha3|shake|cshake|turbo|kmacxof)' "$cases" | awk '!s[$1 $2]++'; grep -E '^(hash)?verify' "$cases"
    grep -vE '^(#|key |sha3|shake|cshake|turbo|kmacxof|verify|hashverify)' "$cases"; } > "$work/order.txt"
  grep -v '^#' run/plants.tsv | grep -E "^(${ONLY:-[^	]*})"$'\t' > "$work/plants.in"
  tr '\n' '\0' < "$work/plants.in" | xargs -0 -P "$jobs" -I{} bash -c 'plant "$1"' _ {} | sort | tee "$work/plants.out"
  chosen=$(grep -c '' "$work/plants.in") seen=$(grep -v ': not ' "$work/plants.out" | grep -cE '^plant .* (fail|bound)$')
  # Two controls change a comment alone, and no case may fail on them.
  printf '%s\t%s\t%s\t%s\0' same-a Fips204/Statement/Algorithms.lean 'Algorithm 9. ' 'Algorithm 9.  ' same-k Fips204/Statement/Keccak.lean 'Keccak-f[1600]. ' 'Keccak-f[1600].  ' |
    xargs -0 -P 2 -I{} bash -c 'plant "$1"' _ {} | sed s/^plant/control/ | tee "$work/controls.out"
  [ "$(grep -c ': not seen$' "$work/controls.out")" = 2 ] || bad=1
  echo "plants: $seen of $chosen seen"
  [ "$chosen" -gt 0 ] && [ "$seen" = "$chosen" ] || bad=1
fi
if [ "$bad" = 0 ]; then echo pass; else echo fail; exit 1; fi
