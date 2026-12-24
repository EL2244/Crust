#!/bin/bash
# mutants.sh build | same | TEST...   the steps of mutants.toml, run in the folder code
# A TEST is a program of tests/, or fences, residue, limits or selects; those after the word sanitized are built as in make check-sanitize.
# It runs only where the changed file can matter: on the targets that use a changed object, and not on the other scheme.
export CCACHE_NOHASHDIR=1 ASAN_OPTIONS=verify_asan_link_order=0
make() { command make -s CC="$(command -v ccache) cc" RUN='stdbuf -oL' "$@"; }
tests() { make run-tests OUT=$out CFLAGS="$flags -DFASTPQ_ALL_WIDTHS -Werror=implicit-function-declaration" TESTS=$out/$1 "${@:2}"; }
changed() { sha256sum --quiet -c build/first 2> /dev/null | cut -d: -f1; }
names() { nm "$1" | awk -v kind="$2" '$(NF - 1) == kind { print $NF }' | sort; }
out=build/test flags=-O2
case $1 in
build)
  grep -qw -e avx512_vbmi2 -e sha3 /proc/cpuinfo || { echo 'this processor does not run all targets'; exit 1; }
  tests processors RUN=true > /dev/null || exit 1
  [ -f build/first ] || sha256sum asm/*/* c/* build/test/*.o > build/first
  exit ;;
same) # the build that marks public values is compared only if the plain one is unchanged
  changed | grep ^build && exit
  make check-limits RUN=true &> /dev/null && for o in build/secrets/*.o; do objcopy -g $o build/o && sha256sum < build/o; done
  exit ;;
esac
file=$(changed | grep -v ^build) only=
for t in portable:0 avx2:1 avx512y:2 avx512:3 neon:4 sha3:5 apple:6 zen:7 v2:8 width2:102 width3:103 width4:104 width8:108; do
  top=build/test/target_${t%:*}.o
  for o in $(changed | grep ^build); do
    [ $o = $top ] || comm -12 <(names $top U) <(names $o T) | grep -q . && only+=${t#*:}, && break
  done
done
[[ $file =~ asm/.*/dsa_(avx.*|neon|wide)\.S ]] && export ONLY_DSA=${BASH_REMATCH[1]}
for test; do
  [ $test = sanitized ] && out=build/sanitize flags='-O1 -fsanitize=address,undefined -fno-sanitize-recover=all' && continue
  case $test:$file in
  *: | *:c/dsa.h | bounds_kem:asm/*/kem* | bounds_kem:*kem_portable* | selects:*portable.c | selects:c/machine* | routines_dsa:*dsa_* | routines_dsa:*edge* | routines_dsa:*keccak_portable*) ;;
  *dsa:*kem* | limits:*kem* | *kem:*dsa* | *sha3:*dsa* | bounds_kem:* | selects:* | routines_dsa:*) continue ;;
  esac
  unset ONLY
  [[ -z $only || $test:$file = routines*portable* ]] || export ONLY=${only%,} # the routines are compared with the portable ones
  case $test in
  fences) awk -f tests/fences.awk asm/*/*.S ;;
  residue | limits | selects) make check-$test ;;
  *) tests $test ;;
  esac || exit 1
done
