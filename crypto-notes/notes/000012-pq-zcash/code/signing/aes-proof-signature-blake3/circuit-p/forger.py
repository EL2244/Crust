# forger.py DIR expander.cpp : a cheating prover from the tapped headers in DIR, written to DIR/forger. ls_test(seed, m, sig, at, xor, how): how 1 one round unground (at >> 16), 2 a repeated column, 4 top coefficient as committed, 8 a long nonce; the coefficients go to file FULLC; the expander then opens columns, nodes (and, mode byte 1, the top coefficient) as committed
import sys,os,shutil;D=sys.argv[1];os.makedirs(D+'/forger',exist_ok=True);s=open(D+'/signer.h').read()
def R(a,b):
  global s
  assert s.count(a)==1,a;s=s.replace(a,b)
R("struct Tr{","static int UG=-1,LN=-1,DUP,LAX,TOP;static vector<K>FC;struct Tr{")
R("return!(t[3]&((1ull<<g)-1))&&good(c0);","return(LAX||!(t[3]&((1ull<<g)-1))!=(UG==e))&&good(c0);")
R("{return pos(P,o,O.J);}","{if(!DUP&&!LAX)return pos(P,o,O.J);int b=0,r=0;while(1<<b<P.N)b++;O.J.clear();for(int i=0;i<l;i++){int p=o[i/(64/b)]>>i%(64/b)*b&(1<<b)-1;if(p>=P.N)return false;r+=std::count(O.J.begin(),O.J.end(),p);O.J.push_back(p);}return LAX||r>0;}")
R("if(!P.plain)XR.push_back","if(LAX&&TOP&1){c=&FC[4];O.V[d]=M0(d);for(int r=0;r<rows;r++)O.V[d]+=a[r]*c[r*D1_+d];c=0;}if(!P.plain)XR.push_back")
R("T.io(&root,32);","T.io(&root,32);LAX=0;if(FILE*f=fopen(getenv(\"FULLC\")?:\"\",\"rb\")){FC.resize(5+P.nr*(P.d+1));fread(&FC[0],8,FC.size(),f);fclose(f);LAX=!memcmp(&FC[0],&root,32);TOP=FC.back();}")
R("int nc=P.rows+2;vector<K>w(P.nr);","int nc=P.rows+2;vector<K>w(P.nr);if(LAX){LAX=0;for(int p=0;p<P.N;p++)column(P,&FC[4],p,P.nr,&w[0]),XN[p]=leaf(p,sid,&w[0],P.nr);for(int s=1;s<=P.ht;s++)for(int p=0;p<P.N>>s;p++){D b[2]={XN[s-1<<16|2*p],XN[s-1<<16|2*p+1]};XN[s<<16|p]=tree(T_NODE,s<<24|p,sid,b,8);}for(int p:O.J)column(P,&FC[4],p,P.nr,&w[0]),XL.push_back(p),XL.insert(XL.end(),w.begin(),w.end());return 0;}")
R("if(out){while(!tr())if(++x>>8*nb){","if(out){if(LN==e)x=256;while(!tr())if(++x>>8*nb&&LN!=e){");R("else{io(&x,nb);","else{io(&x,nb);if(LAX&&TOP&2&&e==3)x|=256;")
open(D+'/forger/signer.h','w').write(s);shutil.copy(D+'/relation.h',D+'/forger');s=open(sys.argv[2]).read()
R("int at,int x){init();","int at,int x,int how){init();UG=how&1?at>>16:-1;DUP=how&2;LN=how&8?3:-1;at&=65535;")
R("c,s);s.resize(SL);","c,s);UG=LN=-1;DUP=0;{FILE*f=fopen(getenv(\"FULLC\"),\"wb\");K t=how>>2&3;fwrite(&s[0],1,32,f);fwrite(&c[0],8,c.size(),f);fwrite(&t,8,1,f);fclose(f);}s.resize(SL);")
R("ls_false","ls_test")
open(D+'/forger/expander.cpp','w').write(s)
