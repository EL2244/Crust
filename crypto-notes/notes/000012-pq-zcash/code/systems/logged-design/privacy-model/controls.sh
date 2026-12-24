# bash controls.sh > controls.out : one leak item, test or rule cut at a time; each line counts the scripts whose views differ
set -eo pipefail; cd "$(dirname "$0")"; p(){ python3 environment.py "$@" | sed -u 's/ {.*//'; }
l(){ k=$1; shift; printf "$k:%s," "$@" | sed 's/,$//'; }
echo "# leak items"
p 40 steps=220 each=$(l drop R len half lb key par tx out in list acct t mem chg had seat date o.tr y.tr r.l r.ro r.fee r.bd r.fr r.tr p.bd p.fr p.S p.bid p.lent p.par p.lm x.c x.b x.k x.deep)
echo "# variants of the functionality"
p 40 steps=220 each=$(l var trall early byhandle notake nobatch)
p 40 steps=240 pm=short each=$(l var sureall scanall inpar reball)
echo "# host, wallet and encrypted witness"
p 40 steps=240 each=$(l pm notip nonm nocoin),$(l mut tipin notn rebnofp)
STAGES=switch p 24 each=$(l mut keplan+nuplan keone+nuone nuplan)
echo "# halting events under unsound proofs"
p 40 steps=180 uns=1 each=$(l uns list name dev reply rcm show leaf rplan rspend guess early mint blind)
