# farm.sh SECONDS TAG PLAN:COPIES... : runs searches on idle cores, each from pickPLAN.txt if it is there
secs=$1; tag=$2; shift 2
a=$(grep '^cpu[0-9]' /proc/stat); sleep 1; b=$(grep '^cpu[0-9]' /proc/stat)
cores=($(paste <(echo "$a") <(echo "$b") | awk '{print ($13+$14+$15+$18+$19)-($2+$3+$4+$7+$8), substr($1,4)}' | sort -n | cut -d" " -f2))
i=0; T=(${TEMPS:-0.3 0.7 1.5 0.5 1 2.5})
for x in "$@"; do p=${x%:*}; for k in $(seq ${x#*:}); do taskset -c ${cores[$i]} ./order $p $secs $tag$k pick$p.txt ${T[$(((k-1)%${#T[@]}))]} > l$p-$tag$k.log 2>&1 & i=$((i+1)); done; done; wait; touch done$tag
