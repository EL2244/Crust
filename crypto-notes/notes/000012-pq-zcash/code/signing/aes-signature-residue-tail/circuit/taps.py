# taps.py : build/signer.h = the reference signer with taps that record the verifier's values
s=open('../reference/signer.h').read()
def R(a,b):
  global s
  assert s.count(a)==1,a;s=s.replace(a,b)
R("struct Tr{","static vector<K>XR,XA,XL;static std::map<int,D>XN;static int LEAST,TAP;\nstruct Tr{")
R("else{io(&x,nb);if(!tr())bad=1;}","else{io(&x,nb);if(LEAST){K y=x;for(x=0;x<y;x++)if(tr())bad=1;}if(!tr())bad=1;if(e)XR.insert(XR.end(),(K*)msg,(K*)msg+n);if(nb)XR.push_back(x);}")
R('lg("y_final"','XA.assign((K*)&pw[0],(K*)&pw[0]+2*pw.size());lg("y_final"')
R("if(HOOK)HOOK(O.a);","for(u16 x:O.a)XA.push_back(sk(x));XA.insert(XA.end(),(K*)O.psi.data(),(K*)(O.psi.data()+O.psi.size()));")
R("D o=tree(T_LEAF,p,sid,pl,","if(TAP){XL.push_back(p);XL.insert(XL.end(),(K*)pl,(K*)pl+8*P.ng_);for(int i=0;i<P.nr;i++)XL.push_back(sk(w[i]));}D o=tree(T_LEAF,p,sid,pl,")
R("nx.push_back({p>>1,node(","XN[s<<16|p&~1]=b[0],XN[s<<16|p|1]=b[1];nx.push_back({p>>1,node(")
R("while(T.p<T.end)","for(size_t p=0;p<top.size();p++)XN[P.ht<<16|p]=top[p];while(T.p<T.end)")
open('build/signer.h','w').write(s);open('build/relation.h','w').write(open('../reference/relation.h').read())
