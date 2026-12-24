# relay_cases_all.sh : every case of relay_cases.py in the second stage, then case c21 in the first
cd "$(dirname "$0")" || exit 1; set -o pipefail; ulimit -s 262144
C= python3 relay_cases.py || exit 1; echo 'case c21 in the first stage'; C=c21 BR=0:Q:64+128+256 python3 relay_cases.py | grep ' c21 '
