#!/bin/sh
# build.sh WORK [SET...]: builds this folder on the objects that tools/build.py left in WORK.
# It reads in place the modules of notes 000003, 000014 and 000015 that this folder imports.
set -e
here=$(cd "$(dirname "$0")" && pwd); work=$(cd "$1" && pwd); shift
three=$here/../../../000003-fast-mlkem-mldsa/lean
root=${LEANROOT:-$(cd "$here/.." && lean --print-prefix)}
fail() { echo "FAILED: $*"; exit 1; }
build() { mkdir -p "$(dirname "$to/$2")"; LEAN_PATH=$out:$work/$s "$root/bin/lean" -DautoImplicit=false -Dlinter.all=false -R "$1" -o "$to/$2.olean" "$1/$2.lean"; }
take() { # a module of this folder or of another note, after those that it imports
  case $1 in Standards/* | Forms/* | Isa/*) to=$work/$s;; *) to=$out;; esac      # a library lies in one folder
  [ -e "$to/$1.olean" ] && return
  case $1 in Standards/* | Forms/*) from=$here/../../../000014-standards/lean;; Isa/*) from=$here/../../../000015-processor-model/lean;; Spec/* | TCB/* | Proof/*) from=$three;; NistP/*) from=$three/base;; Level) from=$here/$s;; Statement | Reveals | Bridge/*) from=$here;; *) return 0;; esac
  [ -f "$from/$1.lean" ] || fail "$from/$1.lean is missing; notes 000003, 000014 and 000015 must lie beside this note"
  for d in $(sed -n 's|^import ||p' "$from/$1.lean" | tr . /); do (take $d) || exit 1; done
  build "$from" $1 || fail "$1 does not build at ML-DSA-$s; the proofs here follow the text of Spec/ in note 000003"
}
for s in ${@:-44 65 87}; do
  [ -e "$work/$s/Fips/Sign.olean" ] || fail "no objects for ML-DSA-$s in $work; run tools/build.py first"
  out=$work/bridge-$s; rm -rf "$out"
  for f in $(cd "$here" && ls Bridge/*.lean | sed 's|.lean$||'); do take $f; done
done
echo PASSED
