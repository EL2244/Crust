#!/bin/bash
# times.sh WORK : times of the baseline and of the blinded keys on one idle core, from the files that ../run.sh leaves in WORK
here=$(cd "$(dirname "$0")"; pwd); C=$here/../../..; W=$C/shared/wallet-proof; cd "$1" || exit; ulimit -s 65536; export OMP_NUM_THREADS=1
size() { od -An -tu4 -j12 -N4 $1; }   # bytes of a program's record
echo "== baseline: the host's steps"; $C/systems/tower-specification/proofs/bin/pay4096 circuits baseline baseline.pay 0 64 /dev/null 2>&1 | grep medians
echo "== blinded keys: the host's steps"; $here/bin/host run three 2 three.pay/plans /dev/null
echo "== checks of records by their programs"
python3 - <<E
v, s = $(size baseline/V.prog), $(size baseline/S.prog)
b = open('baseline.rec', 'rb').read((v + s) * 64)
open('S0.rec', 'wb').write(b''.join(b[(v + s) * i + 32:(v + s) * i + 64] + b[(v + s) * i + 32 + v:(v + s) * (i + 1)] for i in range(64)))
for name, n in ('V', v), ('S', $(size three/S.prog)): open(name + '1.rec', 'wb').write(open('three.run/%s.rec' % name, 'rb').read(n * 64))
E
echo "spend proof: $($W/bin/check three/V.prog -t V1.rec 4)"
echo "signature proof: $($W/bin/check baseline/S.prog -t S0.rec 4)"
echo "authority side: $($W/bin/check three/S.prog -t S1.rec 4)"
echo "== batches of 1,024 groups"
(cd baseline || exit; $W/batch/bin/prove batch.kf ../baseline.rec /dev/null 3 2>&1 | grep "^median\|^slots")
(cd three || exit; $W/batch/bin/prove batch.kf ../three.run/pairs.rec /dev/null 3 2>&1 | grep "^median\|^slots")
