# run.sh [rank] : builds into build/, runs the tests, the error terms and the Python verifier; with "rank" the rank tests. Python needs numpy and pycryptodome.
cd "$(dirname "$0")";mkdir -p build;G="g++ -O3 -fno-strict-aliasing -w";T=build/test
if [ "$1" = rank ];then $G -march=native -o build/rank rank.cpp||exit 1;for a in "0 0 1" "1 0 1" "0 0 2" "1 1 1" "1 2 1" "0 3 1" "1 5 1" "0 20 1";do build/rank $a;done;exit;fi
$G -march=native -o $T test.cpp||exit 1;$G -mavx2 -mpclmul -o $T-avx2 test.cpp||exit 1;$G -march=native -shared -fPIC -fvisibility=hidden library.cpp -o build/libapproval.so||exit 1
echo native build;$T t 10 1;echo AVX2 build, every 999th flip;$T-avx2 t 10 999;python3 errors.py $($T c)
(for i in 1 0 2 3 4 5;do $T v $i 0;done;$T v 6 0 100 3;$T v 7 0 120)>build/vectors.jsonl;for b in 1 2 3 4 5 6 7;do $T v 1 $b;done>build/false.jsonl
python3 verify.py build/vectors.jsonl 2 build/libapproval.so;python3 verify.py build/false.jsonl
