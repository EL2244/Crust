# plant.sh: plants LIST PROGRAM CHECK builds PROGRAM once for each line of LIST (name, file, old text, new text), on the altered file, and runs CHECK on the folder.
# Sourced by run.sh in this folder, which sets N and JOBS.
plant(){ local d=build/plant/$1.$2; rm -rf "$d"; mkdir -p $d; cp -r *.h formal $d
 python3 -c "import sys; n,f,a,b=open('formal/$1').read().split('\n')[$2-1].split('\t'); s=open(f).read(); assert s.count(a)==1,'not planted: '+n; open('$d/'+f,'w').write(s.replace(a,b)); print(n,end=': ')" &&
 g++ $N -O1 -I$d -I$d/formal $d/formal/$3.cpp build/t$g.o -o $d/p -ldl && $4 $d; rm -rf "$d"; }
plants(){ n=$(wc -l < formal/$1); for i in $(seq $n); do while [ $(jobs -r | wc -l) -ge $JOBS ]; do wait -n; done; plant $1 $i $2 $3 > build/plant.$1.$i 2>&1 & done; wait; for i in $(seq $n); do cat build/plant.$1.$i; done; ! grep -h '^AssertionError: not planted' build/plant.$1.* >&2 || exit 1; }
