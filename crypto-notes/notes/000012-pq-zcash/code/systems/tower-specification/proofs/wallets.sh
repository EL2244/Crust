#!/bin/bash
# wallets.sh CIRCUITS FILES PAYMENTS COUNT OUT [JOBS] : proves COUNT payments in JOBS processes, and joins their records in OUT
set -e; here=$(cd "$(dirname "$0")"; pwd); jobs=${6:-$(nproc)}; step=$(( ($4 + jobs - 1) / jobs )); ulimit -s 65536; export OMP_NUM_THREADS=1
for (( i = 0; i < $4; i += step )); do
  n=$(( $4 - i < step ? $4 - i : step ))
  $here/bin/${PAY:-pay4096} $1 $2 $3 $i $n $5.$(printf %06d $i) > $5.log.$i & pids="$pids $!"
done
for q in $pids; do wait $q || echo "a prover failed" >> $5.log.0; done
cat $5.log.* | awk '!/^payments/ { print; bad = 1 } END { exit bad }'
cat $5.[0-9]* > $5; rm "$5".[0-9]* "$5".log.*
echo "$4 payments, $(stat -c %s $5) bytes, SHA-256 $(sha256sum < $5 | cut -c1-32)"
