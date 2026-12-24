# bash views.sh > views.out : real against simulated views; each line counts the scripts whose views differ
set -e; cd "$(dirname "$0")"; p(){ python3 environment.py "$@"; }
echo "# sound proofs"
p 150 steps=260 s0=0 opt=halt ct=1
STAGES=switch p 100 steps=260 s0=150 opt=halt,hostonly
p 100 steps=260 s0=250 pm=short opt=halt
STAGES=switch p 60 steps=260 s0=350 pm=short opt=halt
echo "# unsound proofs, up to the halting events"
p 80 steps=200 s0=410 uns=1 ct=1
p 40 steps=200 s0=490 pm=short uns=1
echo "# equal leak, hidden facts changed"
p 100 steps=260 s0=530 each=alt:tx+pay+who+par+file
p 50 steps=260 s0=630 each=alt:t2
p 60 steps=260 s0=680 pm=short each=alt:tx+pay+par+file
echo "# changes that show: swapped inputs, a threshold of three, firmware that lists other texts"
p 100 steps=260 s0=530 each=alt:in
p 50 steps=260 s0=630 each=alt:t3
p 60 steps=260 s0=680 pm=short each=alt:who
echo "# locality: a fresh simulator told simulated plans only; told opened plans too"
p 40 steps=260 s0=740 each=var:loc,var:loc+locb
echo "# larger batches: sound, then unsound"
p 300 steps=260 s0=780 opt=halt
STAGES=switch p 400 steps=260 s0=1080 opt=halt
p 500 steps=300 s0=1480 opt=halt
p 150 steps=200 s0=1980 uns=1
