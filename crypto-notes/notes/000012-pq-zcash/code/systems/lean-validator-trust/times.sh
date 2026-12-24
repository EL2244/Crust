# times.sh DIR [CHAINS [VALIDATORS]] : seconds on one core, files loaded apart, of the Lean validators and of the prototype's second validator, on chains that run.sh left in DIR
cd "$(dirname "$0")"; B=../logged-design/chain/build; export QUIET=1 LEAN_NUM_THREADS=1
for c in ${2:-full/full chains/honest2 chains/honest4 chains/cross}; do f=$1/$c.ch; d=$(dirname $f)/files
  t=$( { /usr/bin/time -f %e env FILES=$B/files $B/validate $f > /dev/null; } 2>&1 ); head -1 $f > $1/none$$.ch; u=$( { /usr/bin/time -f %e env FILES=$B/files $B/validate $1/none$$.ch > /dev/null; } 2>&1 )
  for v in ${3:-validate supply}; do build/$v $f $d | awk -v c=$c -v v=$v -v t=$t -v u=$u '/files true/{l=($1=="files"?$3:$3+$7)/1000} /^same/{printf "%s, %s: load %.0f s, blocks %.1f s; second validator %.2f s; ratio %.0f\n",c,v,l,$NF/1000,t-u,$NF/1000/(t-u)}'; done; done
