#!/bin/bash
# taint.sh BUILT [TOOL..]: follows the secrets through the entries and the shell of build.sh, then requires each tool to report the leaks planted below.
# TOOL: steptaint (x86-64), valgrind (the build of tools/ct/valgrind on PATH), scan.
H=$(dirname "$(realpath "$0")"); K=$H/../../../../tools/ct; B=$(realpath "$1"); shift; J=${JOBS:-$(nproc)}; bad=0
run() { local tool=$1 as=$3 with="--inputs $H/classes.py --accept $H/accept.txt --workers $J --only $4" so=$(ls $2/0/*[0-9].so)
  case $tool in
  steptaint) python3 $K/steptaint/steptaint.py $(printf "%s:$as " $so) --build $B/tools --one-path $([ $as = stale ] || echo --cleared) $with;;
  valgrind) python3 $K/valgrind/taint.py $(printf "%s:$as " $so) --build $B/tools --classes ':(0|high)$' $with;;
  scan) python3 $K/scan/scan.py $(printf "%s:$as " $so) --build $B/tools $with;;
  esac; }
at='s|^  reveal(io, pk, x, 32);|&' sg='s|^    v = 0;|&' sh='s|^  memcpy(r->key, sk, SK); clear();|&' nop='__asm__ volatile("nop");|'
flow='steptaint valgrind' left='steptaint scan' c=44/c/mldsa.c
if [ $(uname -m) = aarch64 ]; then image='44/a64/image.s@/^m_keccak_f:/{n;s/\(byte \([0-9]*,\)\{12\}\)\([0-9]*,\)\{4\}/\133,0,0,180,/}'      # cbz x1 for a load
else image='44/x64/image.s@0,/72,193,192,[0-9]*/s//132,192,116,0/'; fi                                                                              # test al, al; jz for a rotation
plants() { cat <<P      # name, build, operation, argument, tools, report, file, change
branch@gcc@keygen@taint@$flow@branch@$c@$at if (coins[3] == 77) $nop
address@gcc@keygen@taint@$flow@address|value@$c@$at { volatile uint32_t z = p_twiddles[coins[3]]; (void)z; }|
division@gcc@keygen@taint@$flow@variable|value@$c@$at { volatile uint32_t z = 1000000u / (coins[3] + 1u); (void)z; }|
refused@gcc@keygen@taint@$flow@branch@$c@s|^      n += m\[t\] & 1;|& if (!(m[t] \& 1) \&\& s[t] == 47) $nop
reply@gcc@keygen@taint@$flow@branch@$c@s|^  io->reply(io->ctx, pk, 1312|  pk[40] ^= coins[3]; &|
signer-K@clang@sign@taint@$flow@branch@$c@$sg if (sk[63] == 77) $nop
signer-s@clang@quick@taint@$flow@branch@$c@$sg if (s[1023] == 77) $nop
signer-t@clang@sign_mu@taint@$flow@branch@$c@s|^      if (v == 0) {|& if (i == 3 \&\& t[1023] == 77) $nop
short@gcc@sign_short@taint@$flow@branch@$c@s|^  if (priv_len != 2560 .. msg_len != 64) {|& if (priv[40] == 77) $nop
binary@binary@keygen@taint@$flow@branch@$image
stale@gcc@keygen@stale@$flow@branch@$c@s|^  wipe(&work->keygen, sizeof work->keygen);|if (work->keygen.x[0] == 77) __asm__ volatile("nop"); &|
stack@gcc@keygen@taint@$left@(left on the )?stack@$c@/^  burn(/d
workspace@gcc@keygen@taint@$left@(left on the )?heap@$c@/^  mldsa_keygen_body(/{n;d}
shell-branch@binary@shell_sign@taint@$flow@branch@shell/shell.c@$sh if (r->key[40] == 77) $nop
shell-output@binary@shell_sign@taint@$flow@branch@shell/shell.c@s|^  memcpy(sig, r->sig, SIG);|& sig[5] ^= r->key[40];|
shell-status@binary@shell_sign@taint@$flow@branch@shell/shell.c@s|^  return leave(r, M, n, k.ok);|  int a = r->key[40], b = a; __asm__("" : "+r"(b)); return leave(r, M, n, k.ok) + a - b;|
shell-memory@binary@shell_sign@taint@$left@(left on the )?heap@shell/shell.c@s|explicit_bzero(r, sizeof \*r); ||
shell-registers@gcc@shell_sign@taint@$left@left in registers|registers|vectors@shell/shell.c@s|static void clear(void) {|& return;|
shell-mode@gcc@shell_sign@taint@steptaint@MXCSR@shell/shell.c@s|0x1fbf;|0x1f80;|
P
}
for tool in "$@"; do make -s -C $K/$tool OUT=$B/tools || exit 2
  echo "== $tool"; run $tool $B taint . || bad=1
  [ $tool = scan ] || { echo "== $tool, secrets in the workspace"; run $tool $B stale '[0-9].(keygen|sign|quick)$' || bad=1; }
  while IFS=@ read -r name build op as by report file edit; do case " $by " in *" $tool "*) p=$B/planted/$name
    if [ ! -d $p ]; then mkdir -p $p; cp -r $H/../../code $p; sed -i "$edit" $p/code/$file; CODE=$p/code BUILDS=$build SETS=44 bash $H/build.sh $p; fi
    r=$(run $tool $p $as "44.$op$" | grep -E "^     ($report)") && echo "planted $name: seen, $(head -1 <<< "$r" | cut -c6-70)" || { echo "planted $name: NOT SEEN"; bad=1; };;
  esac; done < <(plants); done
echo $([ $bad = 0 ] && echo PASS || echo FAIL); exit $bad
