# compare.sh DIR : the verdicts of both Lean validators and of the prototype's second validator on the chains in DIR and DIR/alt, beside those that the first validator recorded. J = processes, CHAIN = the prototype's folder
cd "$(dirname "$0")"; export H=$PWD D=$1 QUIET=1; rm -rf "${D:?}/v"; mkdir -p $D/v; B=${CHAIN:-$H/../logged-design/chain}/build; V="FILES=$B/files $B/validate"
for f in $D/*.ch $D/alt/*.ch; do [ -f $f ] || continue; n=$(basename $(dirname $f))-$(basename $f .ch); e=READY; [ ${n%%-*} = alt ] && e=TESTED; echo "$e=1 $H/build/validate $f $D/files > $D/v/validate.$n"; echo "$e=1 $H/build/supply $f $D/files > $D/v/supply.$n"; echo "$V $f > $D/v/second.$n"; done | xargs -d '\n' -P ${J:-4} -n 1 bash -c
sum(){ cat "$@" | awk '/^same/{n++; s+=$2; d+=$4; for(i=5;i<NF;i++)if($i=="skipped")k+=$(i+1)} END{print "files",n+0,"same",s+0,"differ",d+0,"skipped",k+0}'; }
b=$(basename $D); echo "all chains:" $(python3 tally.py $D/files $D/*.ch); one=$(grep -l ^same $D/v/supply.$b-* | sed "s|.*/supply.$b-|$D/|; s|$|.ch|"); echo "chains with one branch and type:" $(python3 tally.py $D/files $one)
for v in validate supply second; do echo "$v, chains:" $(sum $D/v/$v.$b-*); ls $D/alt/*.ch >/dev/null 2>&1 && echo "$v, with altered blocks:" $(sum $D/v/$v.alt-*); done
ls $D/alt/*.ch >/dev/null 2>&1 && echo "altered blocks:" $(cat $D/log/alt-* | awk '{n+=$4} END{print n}') "in all," $(for f in $one; do cat $D/log/alt-$(basename $f).out; done | awk '{n+=$4} END{print n}') "on chains with one branch and type"
echo "files load:" $(cat $D/v/validate.$b-* | grep -c "files true") "of" $(ls $D/v/validate.$b-* | wc -l) "chains; a wallet fits on" $(cat $D/v/validate.$b-* | grep -c "^ready (some")
grep DIFFER $D/v/* | sed "s|$D/v/||; s/-[0-9]*:/:/; s/ [0-9]* ms//"
python3 judged.py $D
