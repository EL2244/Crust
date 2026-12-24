# one class of in-circuit calls is left out of the re-queries: each of the ten omissions is a win with no event; two further mutants follow
src=open('mutants.py').read(); exec(src[:src.index("for a in [(")])
def forge(d): return lambda c,z:d[c[1]](z) if c[1] in d else None
def child(w):
    (x,L,acc),loc=badraw(w); dl,n=w.chain(L); return x,L,acc,loc,dl,n,w.newh()
def up(w,it,acc,r,d): return [wrap(w,w.prove(MV,it[0][2],dict(ch=[(it,acc,w.M2(LEAF,r))]),fake=forge(d)),1)]
def s_item(w): v,y=yf(w); return [wrap(w,w.prove(LEAF,y,dict(w=v+1),fake=forge({'item':lambda z:(y,)})),1)]
def s_sn(w): a=w.leaf(2); v,y=yf(w); return [wrap(w,w.prove(MV,y,dict(ch=[a],pick=(y,0,0)),fake=forge({'sn':lambda z:(a[0][0][2],)})),1)]
def s_claim(w):
    o,r,e=falsehint(w,badleaf(w)); m=w.mv(o,q=errq(w,cls(w,o,r),e,())); b=((0,1),w.Gv((0,1)))
    return [w.prove(MV,m[0][0][2],dict(ch=[(m[0],b,m[2])]),fake=forge({'claim':lambda z:(m[0][0][3],) if z==b else None}))]
def s_f(w):
    o,r,e=falsehint(w,badleaf(w)); return [wrap(w,w.prove(MV,o[0][0][2],dict(ch=[o],q=errq(w,cls(w,o,r),e,(77,))),fake=forge({'f':lambda z:(0,77)})),1)]
def s_s2(w):
    x,L,acc,loc,dl,n,h=child(w); w.register(h,dict(L=L,loc=loc),(77,)); lf,pc,root=w.tree(1,[h]*N)
    pi=dict(root=root,pc=pc,h=h,y=w.P(h,x,77),no=0); pi['sib']=tuple(lf[j^1] for j in pos(w.O((1,'s3'),w.z3(5,pi,dl,n))[1]))
    return up(w,(x,dl,n,pi),acc,77,{'s2':lambda z:(5,77)})
def lateW(w,root):
    x,L,acc,loc,dl,n,h=w.tmp; s2,r=w.O((1,'s2'),(w.O((1,'s1'),w.z1(x,dl,n))[0],root)); w.register(h,dict(L=L,loc=loc),(r,)); return s2,r
def s_s3(w):
    w.tmp=x,L,acc,loc,dl,n,h=child(w); lf,pc,root=w.tree(1,[h,h]+[None]*6); s2,r=lateW(w,root)
    return up(w,(x,dl,n,dict(root=root,pc=pc,h=h,y=w.P(h,x,r),no=0,sib=(lf[1],)*T)),acc,r,{'s3':lambda z:(0,0)})
def s_tree(kind):
    def f(w):
        w.tmp=x,L,acc,loc,dl,n,h=child(w); lf,pc,root=w.tree(1,[None]*N); s2,r=lateW(w,root); l2,p2,r2=w.tree(1,[h]*N)
        pi=dict(root=root,pc=p2 if kind=='root' else pc,h=h,y=w.P(h,x,r),no=0); q=pos(w.O((1,'s3'),w.z3(s2,pi,dl,n))[1])
        pi['sib']=tuple((lf if kind=='leaf' else l2)[j^1] for j in q)
        d={'root':lambda z:(root,),'node':lambda z:(pc[l2.index(z[0])>>1],),'leaf':lambda z:(lf[z[1]],)}
        return up(w,(x,dl,n,pi),acc,r,{kind:d[kind]})
    return f
def s_s1(w):
    x,L,acc,loc,dl,n,h=child(w); w.register(h,dict(L=L,loc=loc)); lf,pc,root=w.tree(1,[h]*N); s2,r=w.O((1,'s2'),(9,root))
    y=w.P(h,x,r); dl,n=w.chain(solve(w,r,(y-w.mix(w.M2(LEAF,r),r))*pow(r,-K2,w.p)%w.p))
    pi=dict(root=root,pc=pc,h=h,y=y,no=0); pi['sib']=tuple(lf[j^1] for j in pos(w.O((1,'s3'),w.z3(s2,pi,dl,n))[1]))
    return up(w,(x,dl,n,pi),acc,r,{'s1':lambda z:(9,)})
for k,H in dict(item=s_item,sn=s_sn,claim=s_claim,f=s_f,s1=s_s1,s2=s_s2,s3=s_s3,root=s_tree('root'),node=s_tree('node'),leaf=s_tree('leaf')).items(): run('not re-queried',{'skip':(k,)},H)
def s_cls(w):   # the class is not among the listed words
    a=w.O((0,'g0'),(4,)); w.__dict__.setdefault('false',set()).add(a[0]); x,L,acc=w.trace((1,LEAF,a[0]),dict(w=4),forge({'item':lambda z:a}))
    return [wrap(w,w.prove(LEAF,a[0],dict(w=4),raw=(x,L,acc),ship=(('h',(0,'g0'),(4,),a),L[1])),1)]
run('class unlisted',{'nocls':1},s_cls)
def s_const(w):  # mutant: the simulation trapdoor's constant is made by the trapdoor's own hash from a known input, which is then a preimage
    w.c=(w.O((0,'g0'),(1,),'S')[0],w.O((0,'g1'),(1,),'S')[0]); v,y=yf(w); return [w.prove(MV,y,dict(trap=(1,)))]
run('public constant in the class of the trapdoor',{'trap':1},s_const)
