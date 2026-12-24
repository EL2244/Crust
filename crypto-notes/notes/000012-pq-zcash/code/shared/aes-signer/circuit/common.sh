# sourced by the run.sh of a circuit folder after S=c|p; builds into ./build and defines the steps. env BLAKE3 = folder of the BLAKE3 C sources (suite p); VEC = a finished output folder of ../build.sh (optional)
H=$PWD;A=$(cd ../../../shared/aes-signer&&pwd);L=$A/../row-layout;mkdir -p build&&cd build||exit 1;export TOOLS=$PWD/tools
[ -n "$VEC" ]||{ VEC=$PWD/vec;bash $A/build.sh $S $VEC||exit 1;};sh $L/build.sh $TOOLS&&python3 $A/circuit/tap.py $A/suite-$S .||exit 1
F="-std=c++17 -O2 -march=native -w";[ $S = c ]||X="-I$BLAKE3 $VEC/libb3.a";K="python3 $A/circuit/check.py"
# set NAME PAR [flags] : expander library, tool and parameter file
set_(){ g++ $F -I. -DPAR=$2 $3 $H/expander.cpp $X -o $1.x&&g++ $F -I. -DPAR=$2 $3 -shared -fPIC -Wl,-Bsymbolic $H/expander.cpp $X -o $1.so&&./$1.x>$1.json;}
# rows NAME HIDDEN g.. : g verifiers generated, laid, checked against the text and run on honest signatures
rows(){ n=$1;h=$2;shift 2;for g;do python3 $H/generator.py $n.json $g $n$g.wit>$n$g.phases;echo "$n $g $(WV=$n.so sh $L/lay.sh $n$g.wit $n$g 16000)";$TOOLS/layout_check $n$g;$K honest $n$g $n.so $g $h;done;}
# vector NAME FILE i
vector(){ export NET=$(python3 -c "import json;print(json.load(open('$VEC/$2'))[$3]['net'])");./$1.x>v.json;python3 $H/generator.py v.json 1 v.wit>/dev/null;WV=$1.so sh $L/lay.sh v.wit v 16000 >/dev/null;$K vector v $VEC/$2 $3;unset NET;}
link(){ NET=$(python3 -c "import json;print(json.load(open('$VEC/vec-outer.json'))[0]['net'])") ./p5s.x>v.json;python3 $H/link.py v.json $VEC/vec-outer.json link.wit;echo "link $(sh $L/lay.sh link.wit link 16000)";$K link link $VEC/vec-outer.json;}
# census NAME n : every variable and byte changed once on two rows, n false wires
census(){ echo census $1;$TOOLS/census $PWD/${1}2 $PWD/$1.so 5 $2|grep -a 'honest\|PASS\|public\|native';}
