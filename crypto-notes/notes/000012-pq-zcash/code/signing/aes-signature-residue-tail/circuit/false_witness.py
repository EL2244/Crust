# false_witness.py FMT : a false witness proved honestly, expanded as committed. MODE 1: the prover's own low words of W (only P is false); MODE 2: low words fitted, leaves as committed (only columns are false)
import sys,os,random,ctypes as c,subprocess as sp
f=sys.argv[1];s=open('build/signer.h').read()
for a,b in (("if(!c){frw(&wk[0],P.j,P.wl","int MO=atoi(getenv(\"MODE\"));if(MO==1){FILE*F=fopen(getenv(\"TF\"),c?\"w\":\"r\");c?fwrite(&wk[0],1,16,F):fread(&wk[0],1,16,F);fclose(F);frw(&wk[0],P.j,P.wl,&O.W[0]);}else if(!c||MO==2){if(c){wk[0]=wk[1]=0;FILE*F=fopen(getenv(\"TF\"),\"w\");fwrite(c,2,P.nr*P.D1,F);fclose(F);}frw(&wk[0],P.j,P.wl"),("cur.push_back({p,leaf2(","if(atoi(getenv(\"MODE\"))==2){vector<u16>cf(P.nr*P.D1);FILE*F=fopen(getenv(\"TF\"),\"r\");fread(&cf[0],2,cf.size(),F);fclose(F);column(P,&cf[0],p,P.nr,&w[0]);}cur.push_back({p,leaf2(")):assert s.count(a)==1;s=s.replace(a,b)
os.makedirs('build/t',exist_ok=1);open('build/t/signer.h','w').write(s);p=[l.split()[1:] for l in open('../reference/formats.txt') if l.split()[1]==f][0]
sp.run('cp build/relation.h build/t/ && g++ -std=c++17 -O2 -march=native -w -DPAR=%s -I"$BLAKE3" -Ibuild/t expander.cpp build/blake3*.o -shared -Wl,-Bsymbolic -fPIC -o build/t/t%s.so && TOOLS=build WV=build/t/t%s.so bash ../../../shared/row-layout/lay.sh build/%s-1.txt build/t/o%s 16000 >/dev/null'%(','.join(p),f,f,f,f),shell=1,check=1)
d=os.path.abspath('build/t/o'+f);so=c.CDLL(os.path.abspath('build/t/t%s.so'%f));e=c.CDLL(d+'/libwitness.so');o=(c.c_uint64*3)();os.environ['TF']=d+'/tf';os.environ['MODE']='0';assert e.e_open(d.encode(),o);W=(c.c_uint64*o[2])()
G=random.Random(1)
for m in '012':
  os.environ['MODE']=m
  for at,x in((0,0),(77,1),(300,128),(490,4)):sd,mm=G.randbytes(32),G.randbytes(32);pk=c.create_string_buffer(32);g=c.create_string_buffer(o[1]);so.ls_key(sd,pk);so.ls_false(sd,mm,g,at,x);print(f,'mode',m,'wire',at,x,'bad',e.e_wit(b'\1'+bytes(7)+mm+pk.raw+g.raw,W,2),flush=1)
