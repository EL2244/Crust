# build.sh OUT : builds layout, layout_check, census and libwitness.so into OUT
H=$(dirname $0);mkdir -p $1;G="g++ -std=c++17 -O2 -march=native -w"
for f in layout layout_check census;do $G $H/$f.cpp -o $1/$f -ldl||exit 1;done;$G -shared -fPIC $H/witness.cpp -o $1/libwitness.so -ldl||exit 1
