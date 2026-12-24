# tap.py SUITE OUT : the reference headers with taps that record what the verifier reads; every check stays
import sys;s=open(sys.argv[1]+'/signer.h').read()
def R(a,b):
  global s
  assert s.count(a)==1,a;s=s.replace(a,b)
R("struct Tr{","static vector<K>XR,XA,XL;static std::map<int,D>XN;static int LEAST;\nstruct Tr{")
R("else{io(&x,nb);if(!tr())bad=1;}","else{io(&x,nb);if(LEAST){K y=x;for(x=0;x<y;x++)if(tr())bad=1;}if(!tr())bad=1;if(e)XR.insert(XR.end(),(K*)msg,(K*)msg+n);if(nb)XR.push_back(x);}")
R("+=g[u]*DUAL[u%8];","+=g[u]*DUAL[u%8];XA.assign((K*)&a[P.w0],(K*)&a[rows*k]);XA.insert(XA.end(),(K*)&a[(rows+1)*k],(K*)&a[0]+2*a.size());")
R("O.V.push_back(y*linv(E[k-1]));","O.V.push_back(y*linv(E[k-1]));if(!P.plain)XR.push_back(O.V[d].a),XR.push_back(O.V[d].b);")
R("cur.push_back({p,","XL.push_back(p);XL.insert(XL.end(),w.begin(),w.end());cur.push_back({p,")
R("nx.push_back({p>>1,","XN[s<<16|p&~1]=b[0],XN[s<<16|p|1]=b[1];nx.push_back({p>>1,")
R("while(T.p<T.end)","for(size_t p=0;p<top.size();p++)XN[P.ht<<16|p]=top[p];while(T.p<T.end)")
open(sys.argv[2]+'/signer.h','w').write(s);open(sys.argv[2]+'/relation.h','w').write(open(sys.argv[1]+'/relation.h').read())
