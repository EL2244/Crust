#!/bin/bash
# time.sh BUILT OUT GROUP [options of run.py]: times one group of operations on the adapters of build.sh; ten to fifteen minutes on four cores.
H=$(dirname "$(realpath "$0")"); B=$1; O=$2/$3; group=$3; shift 3
long='secrets|famul|mask|commit_to|hidden_ball|lows_joint|hinted|finish|quiet_pass|quiet_refused|quick_pass'
case $group in
short) set -- binary-65-parts " (?!($long)$)\w+$" 10 "$@";;
long) set -- binary-65-parts " ($long)$" 15 "$@";;
plain) set -- plain-65-parts " ($long|bounded|shake256_3|fntt|backward|answer_joint)$" 15 "$@";;
sets) set -- 'binary-44-parts binary-87-parts' ' 44 (bounded|secrets|unpack18|tops|wrap44|pack_w|lowfails|answer_joint|commit_to|lows_joint|hinted)$| (fplaces|hidden_ball|quiet_pass)$' 15 "$@";;
entries) set -- 'binary-44 binary-65 binary-87' ' (keygen|sign)$|65 (quick|shell_keygen|shell_sign)$' 20 "$@";;
gcc|clang) set -- $group-65-parts ' (keccak_f|shake256_3|bounded|pack_t|secrets|fntt|backward|famul|mask|commit_to|fplaces|hidden_ball|lows_joint|answer_joint|hinted|quiet_pass)$' 15 "$@";;
compiled) set -- 'gcc-65 clang-65' ' (keygen|sign)$|gcc.*shell_(keygen|sign)$' 20 "$@";;
*) exit 2;;
esac
python3 $H/../../../../tools/ct/run.py $O $(printf "$B/@/%s.so " $1) --build $B/tools --inputs $H/classes.py --only "$2" --seconds $3 --finer $(($3 / 2)) --rounds 2 "${@:4}"
