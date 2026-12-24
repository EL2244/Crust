# run.sh PART.. : writes PART.out. Parts: signature relation prover builder closer grab limits tables node node_real node_cases load_times. J = processes
cd "$(dirname "$0")"; export H=$PWD PYTHONHASHSEED=0 THR=2; B=${B:-$H/build}; export B; C=$H/../logged-design/chain; ulimit -s 262144; J=${J:-4}
[ -x $B/Signature ] || { echo "run build.sh first" >&2; exit 1; }
fresh() { export D=$H/build/work/$1; rm -rf "$D"; mkdir -p $D; }
each() { xargs -P $J -I{} bash -c "$1"; }      # a job for each line of input
hexof() { xxd -p -c 999 -s $2 -l $3 $1; }
signature() { python3 signature_cases.py $D/cases; $B/Signature $D/cases; }
relation() { python3 releases.py $D; for i in $(seq 0 11); do $B/Prover $D/table $D/$i relation; done; $B/Prover $D/table $D/7 altered 0; $B/Prover $D/table $D/3 altered 1; }
prover() { python3 releases.py $D > /dev/null; mkdir $D/odd; python3 odd_payments.py $D/odd; P=$(hexof $D/0/net 0 31)
  { for i in 0 1 3 5 7 8; do echo "$i prove"; done; echo "0 simulate $D/sim"; echo "odd fresh $D/free"; } | each 'set -- {}; $B/Prover $D/table $D/$1 $2 $3 > $D/$1.$2'
  for i in 0 1 3 5 7 8; do echo "release $i:" $(cat $D/$i.prove); done; cat $D/0.simulate; cp $D/0/{heads,records} $D/sim; cp $D/odd/{heads,records} $D/free
  echo "the prototype's check on programmed challenges:" $(build/tapetest_64 check $P $D/sim 0 $D/sim/points) "; on real ones:" $(build/tapetest_64 check $P $D/sim 0 | cut -d' ' -f1)
  cat $D/odd.fresh; echo "the prototype's check at fee 0:" $(build/tapetest_64 check $P $D/free 0 | cut -d' ' -f1); }
builder() { python3 wishes.py make $D; seq 0 4 | each 'w=$D/wish.{}; [ {} = 4 ] && w=-; s=$SECONDS; $B/Builder pay $D/chain $D/files $w $D/block.{} > $D/{}.log; echo "block {}: $((SECONDS - s)) s" >&2'
  for i in 0 1 2 3 4; do echo "block $i:" $(cat $D/$i.log); done; python3 wishes.py judge $D
  for i in 0 1 2 3 4; do echo "block $i, second validator:" $(QUIET=1 FILES=$C/build/files $C/build/validate $D/chain.$i | tail -1); done; }
closer() { python3 sealed_blocks.py $D; seq 0 4 | each '$B/Closer $D/chain.{} $D/files $D/bodies.{} > $D/{}.log'; cat $D/?.log; }
grab() { for s in 1 2 3; do python3 grab_chains.py $D $s; for k in mined approval payee signature; do echo "chain $s, $k:" $($B/Grab $D/$k.ch $D/$k.json); done; done; }
limits() { E1=NSEAL=2:SLOW=2:ROOM=9:GROUPS=3:NIT=3:XN=0:BURN=9:RIPE=1:SUB=100000; E2=PRC=3:ROUTES=3:BCAP=38000:TCAP=16400:NC=90000:NZ=50000; E3=ROUTES=5:TCAP=16107:DS=1:DE=1:USIG=1598:UID=7:NC=0:NZ=0
  for b in 0:Q:64,40:Q:64:PRC=2:NSEAL=2 0:Q:64,40:Q:256 0:Q:64,9:Q:64:$E1,15:Q:64:$E2,20:Q:64:$E3 0:Q:64+256,1050:Q:256:PRC=2 0:Q:256 0:Q:64,60:Q:64:PRC=2:SUB=9999999999999,500:Q:256; do BR=$b python3 nets.py $D; done
  ls $D/*.ch | each '$B/Builder limits {} $D/files > {}.log'; cat $D/*.log | sort -u | cut -d' ' -f2- | sort | uniq -c; }
tables() { python3 releases.py $D > /dev/null; $B/ExtendedTables $D/table $(hexof $D/0/net 32 144); }
total() { cat $D/*/counts | python3 -c "
import sys, ast, collections; c = collections.Counter()
for l in sys.stdin: c.update(dict(ast.literal_eval(l)))
[print(*k, v) for k, v in sorted(c.items())]"; cat $D/*/log | awk '/DIFFERS/{print} /^same/{s+=$2; d+=$4} END{print "moves with the same verdict", s, "; with another", d}'; }
node() { seq 10 | each 'mkdir $D/{}; python3 node_moves.py $D/{} {} 410 > $D/{}/counts; $B/Node $D/{} lax > $D/{}/log'; total
  for r in x.stop x.mint x.deposit vname.0 vanchor.life; do echo "control, the prototype without $r:" $(for s in 1 2 3 4 5 6; do rm -rf "$D/c"; mkdir $D/c; DEL=$r python3 node_moves.py $D/c $s 410 > /dev/null 2>&1; $B/Node $D/c lax; done | grep -c DIFFERS) of 6 runs differ; done; }
node_real() { REAL=lans python3 -c "import chain, ledger"; seq 11 20 | each 'mkdir $D/{}; REAL=lans python3 node_moves.py $D/{} {} 140 | tail -1 > $D/{}/counts; $B/Node $D/{} > $D/{}/log'; total; }
node_cases() { python3 node_cases.py $D; for d in $D/*/; do echo "the node on $(basename $d):" $($B/Node $d lax); done
  for n in 24 36; do mkdir $D/$n; REAL=lans LARGE=$n python3 node_cases.py $D/$n | tail -1; echo "the node, with real proofs:" $($B/Node $D/$n/large 2>&1); done
  for d in junk routes; do echo "real files, $d:" $($B/Node $D/24/$d); done; }
load_times() { for k in 64 256 64+256; do mkdir $D/$k; REAL=lans STEPS=$k python3 node_cases.py $D/$k; echo "K $k:" $(for i in 1 2 3; do LOUD=1 $B/Node $D/$k/plain | head -1 | cut -d, -f2; done); done; }
set -E; trap bad=1 ERR      # the exit status is 1 if a command of a part fails
for p in "$@"; do fresh $p; $p > $p.out; done; exit ${bad:-0}
