#!/bin/bash
# usage: Test/vectors.sh [first] [SET...]      (default: the ten parameter sets and a run of the reduction to PGOW)
# The schemes in Lean, run with AES and SHAKE128, reproduce the known answers and refuse altered signatures.
# first: one entry for each set, for tools/lean/mutate.py. It builds a copy with the changed module and by default runs
# the fast sets that use it.
set -euo pipefail
cd "$(dirname "$0")/.."
export ENTRIES=2
if [ "${1:-}" = first ]; then
  shift
  ENTRIES=1
  [ $# -gt 0 ] || case ${MUTANT_MODULES:-} in
    *.MqomOne.*) set -- gf16-fast-ot ;;
    *.Mqom.Ideal) set -- reduction ;;
    *.Mqom.*) set -- gf16-fast-{ct,ot} reduction ;;
    *.Sdith.* | *.Seeds.*) set -- fast{,-cipherpow} ;;
    *.Spec.Scheme | '') set -- gf16-fast-{ct,ot} fast{,-cipherpow} reduction ;;
    *) set -- reduction ;;
  esac
fi
[ $# -gt 0 ] || set -- gf2-shorter-{ot,ct} gf16-short-{ot,ct} short{,-cipherpow} gf16-fast-{ot,ct} fast{,-cipherpow} reduction
if [ -n "${MUTANT_MODULES:-}" ]; then
  ls .lake/build/ir/${MUTANT_MODULES//.//}.c.o* > /dev/null 2>&1 || exit 0  # no program imports it
  trap 'exit 137' ERR
  copy=$(mktemp -d)
  trap 'rm -rf "$copy"' EXIT
  mkdir -p "$copy/note/lean"
  tar --exclude ./ties -c . | tar -C "$copy/note/lean" -x
  ln -s "$PWD"/../../{000006-faest,000014-standards} "$copy"
  ln -s "$PWD/../vectors" "$copy/note"
  cd "$copy/note/lean"
  cp "$MUTANT_ROOT/${MUTANT_MODULES//.//}.lean" ${MUTANT_MODULES//.//}.lean
  trap - ERR
  unset LEAN_PATH
  JOBS=1
  lake build mqomkat sdithkat || exit 0
  if cmp -s {"$OLDPWD",.}/.lake/build/bin/mqomkat && cmp -s {"$OLDPWD",.}/.lake/build/bin/sdithkat; then exit 0; fi
fi
lake build mqomkat sdithkat
ulimit -s unlimited
out=$(mktemp -p .lake)
printf '%s\n' "$@" | LEAN_ABORT_ON_PANIC=1 xargs -L 1 -P "${JOBS:-4}" sh -c '
  case $0 in gf* | reduction) program=mqomkat ;; *) program=sdithkat ;; esac
  out=$(.lake/build/bin/$program $0 2>&1); status=$?; echo "$out"; [ $status = 0 ] || exit 255' > "$out" || status=$?
cat "$out"
# A program that was stopped, or ran out of memory or stack, has refused nothing.
if [ -n "${status:-}" ] && ! grep -qE 'FAILED|no counter|no digests|whole number of bytes' "$out"; then exit 137; fi
passed=$(grep -c 'ok: verification' "$out" || true)
rm "$out"
[ -z "${status:-}" ]
[ "$passed" = $((ENTRIES * $(printf '%s\n' "$@" | grep -vc reduction))) ]
echo "COUNT $passed known answers"
