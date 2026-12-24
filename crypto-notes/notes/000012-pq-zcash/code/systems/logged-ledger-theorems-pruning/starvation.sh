# starvation.sh: three cases of the relay policy's tests, each with the policy on and then with the rule off that the plain rules lack
# (one weight for all caps; no unpaid items from peers). A block is (honest payments mined, left waiting, others' fees in kB).
set -o pipefail; cd "$(dirname "$0")/../../wallets/pool-relay-flooding" || exit 1
(cd ../../systems/logged-design/chain && python3 -c 'import hostile' >/dev/null 2>&1) || { echo "run bash build.sh base in ../logged-design/chain first" >&2; exit 1; }
for s in Q M; do echo stage $s; BR=0:$s:64+128+256 NB=6 NM=1200 ONLY=3,20,55 python3 pool_cases.py | grep '^   caps' | cut -c9- || exit; done
