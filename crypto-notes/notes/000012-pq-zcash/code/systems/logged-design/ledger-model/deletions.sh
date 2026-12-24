# deletions.sh [N] : each clause that run.py finds (named literally, or met in 18 base worlds) deleted in turn, up to N worlds each (default 12)
# The test of the pool counter is off throughout, so that it hides no supply event.
set -eo pipefail; cd "$(dirname "$0")"; export PYTHONHASHSEED=0
python3 run.py del ${1:-12} j=${J:-2} m=v.pool | cut -c1-120
