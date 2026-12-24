#!/bin/bash
# taint.sh CHECK BUILT [OPTION...]: follows secrets through the cases, in a folder made by build.sh such as out/marked. LEVELS names levels (best v3 base).
#   step    steptaint on the timed cases (x86-64 with AVX-512)      once   steptaint, one run, on the others but x86_ and app_passwords
#   memcheck  Memcheck on BUILT+memcheck (aarch64): the timed cases, then the others but x86_ with two random inputs each
#   scan    what each call of the interface leaves behind
#   leaks   the planted leaks, which steptaint or, on aarch64, Memcheck has to report, and for steptaint BUILT+mode
#   faults  scan on the builds BUILT+FAULT, each of which has to leave its secret
# The last line is PASS or FAIL. taint.sh record ARCH FILE...: joins such outputs in results/ct/taint-ARCH.txt.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd); kit=$here/../../../../tools/ct
if [ "${1:-}" = record ]; then
    verdict=PASS; [ -z "$(tail -qn1 "${@:3}" | grep -vx PASS)" ] || verdict=FAIL
    tail -vn+1 "${@:3}" | sed -E '/^PASS$/d; s/^==> .*\/(.*)\.txt <==/== \1/; s/ at [0-9]+ places.*trials//; s/ sylvanite//' | cut -c1-160 | (cd "$here/../.." &&
        python3 $kit/../check/record.py write taint results/ct/taint-$2.txt $verdict Cargo.toml rust-toolchain.toml code vectors/{P192T,V192,V192T,B192}.json vectors/bin/V192-pk.bin tools/ct/{Cargo.toml,src} \
            bench/ct/{Cargo.toml,Cargo.lock,src,build.sh,mark.py,classes.py,taint.sh,accept.txt} '!code/*/tests/*' '!code/wasm/*')
    exit
fi
check=$1; so=$2/0/x.so; built=$2; shift 2
set -- --inputs "$here/classes.py" --workers ${JOBS:-4} "$@"; accept="--accept $here/accept.txt"
arm=$(readelf -h $so | grep -o AArch64); levels='best v3 base'; [ -z $arm ] || levels=best; levels=${LEVELS:-$levels}
# The cases that are not timed, each opened alone. In app_near_token no secret of the tape reaches the call.
untimed=$(grep -ohE 'c[(]"(api|app|client|server|load|nizk|keygen|x86)_\w+' $here/../../tools/ct/src/cases/*.rs | grep -v near | sed 's/^.../,/')
at() { for l in $levels; do for p in ${2:-""}; do echo $1:$l$p; done; done; }
brief() { sed -uE 's/, (left|input [0-9]+ reread).*//; s/ [[]0x[0-9a-f]+ / [/' | stdbuf -oL cut -c1-240; }
exec 3>&1; show() { local x; x=$(cat); echo "$x" >&3; echo "$x"; }
case $check in
step) python3 $kit/steptaint/steptaint.py $(at $so) $accept --one-path --only '^(?!.* (leak_|app_near))' "$@" | brief ;;
once) STEPTAINT_HEAP=1024 python3 $kit/steptaint/steptaint.py $(at $so "$(grep -vE 'passwords|x86_' <<< "$untimed")") $accept --once "$@" | brief ;;
memcheck) so=$built+memcheck/0/x.so; python3 $kit/valgrind/taint.py $(at $so) $accept --only '^(?!.* (leak_|app_near))' "$@" | brief &&
    python3 $kit/valgrind/taint.py $(at $so "$(grep -v x86_ <<< "$untimed")") $accept --classes '^ref:' "$@" | brief ;;
scan) python3 $kit/scan/scan.py $(at $so "+left,api_planted $(grep -E 'ap[ip]_|x86_' <<< "$untimed" | sed 's/^/+left/')") $([[ $built != *-s ]] || echo $accept) "$@" ;;
leaks) set +o pipefail; tool=steptaint/steptaint.py index=address divide=variable; [ -z $arm ] || so=$built+memcheck/0/x.so tool=valgrind/taint.py index=value divide=value
    want="leak_branch:branch leak_once:branch leak_index:$index leak_divide:$divide leak_carry:branch leak_choice:branch leak_joined:branch ok_public:ok ok_reset:ok api_planted:ok"
    python3 $kit/$tool $so:best,leak_,ok_public,ok_reset,api_planted "$@" | brief | show |
        awk -v want="$want" '/^(ok|FAIL)/ { seen[(op = $4) $1] } /^ / { seen[op ($1 == "variable" ? $1 : substr($1, 1, length($1) - 1))] }
            END { n = split(want, w); for (i = 1; i <= n; i++) if (!(w[i] in seen)) exit 1 }' &&
    { [ $arm ] || python3 $kit/$tool $built+mode/0/x.so:best,api_planted "$@" | brief | sed 's/^/mode: /' | show | grep ":  *MXCSR" > /dev/null; } ;;
faults) set +o pipefail; for f in general:in_registers vectors:in_vectors $([ $arm ] || echo wide:in_vectors masks:in_vectors) stack:on_stack frame:on_stack heap:in_blocks; do
        python3 $kit/scan/scan.py $built+${f%:*}/0/x.so:best+left,api_planted,api_p192t "$@" | sed "s/^/${f%:*}: /" | show | grep left_${f#*:} > /dev/null || bad=1
    done; [ -z ${bad:-} ] ;;
*) sed -n '2,8s/^# //p' "$0" >&2; exit 2 ;;
esac && echo PASS || { echo FAIL; exit 1; }
