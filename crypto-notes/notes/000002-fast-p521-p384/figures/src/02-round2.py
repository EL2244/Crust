from kit import *; from curve import *
# ---------- the data, exact state (50,7,2); lengths in units of sigma: X=(x-x1)/s, Y=y/s
s,t,e=50.,7.,2.; w=t+e; D=state(s,t,e); F=D['F']; G=D['G']; lam2=D['l2']
x1=D['P2'][0]; ux=lambda x:(x-x1)/s
P0=(ux(D['P'][0]),D['P'][1]/s); M2=(0.,-D['P2'][1]/s); Q2=(0.,D['P2'][1]/s); P4=(ux(D['P4'][0]),D['P4'][1]/s); M4=(P4[0],-P4[1])
l0=D['l0']          # slopes as Y per X are the same numbers (both axes / s)
ell=lambda X:M2[1]+l0*X; m=lambda X:M2[1]-D['l1']*X
tan4=lambda X:P4[1]+lam2*(X-P4[0])
near=lambda a,b:abs(a-b)<1e-7*(1+abs(a)+abs(b))
cut=tan4(0); foot=ell(P4[0]); S,E,T,W,H=e**3*s,None,F*F,None,t*t*F; W=H-S; E=W-T
claims=[('first leg passes P',near(ell(P0[0]),P0[1])),('second leg passes 4P',near(m(P4[0]),P4[1])),
 ('chord 2P,-2P is t^2',near(Q2[1]-M2[1],t*t)),('chord 4P,-4P is F',near(P4[1]-M4[1],F)),('-4P to the first tangent is w^2',near(M4[1]-foot,w*w)),
 ('4P to the first tangent is sigma e',near(P4[1]-foot,G)),('F = sigma e - w^2',near(F,G-w*w)),
 ('tangent at 4P cuts the chord at sigma\'/F above -2P',near(cut-M2[1],S/F)),('and w\'/F below 2P',near(Q2[1]-cut,W/F)),
 ('H = sigma\'+e\'+t\', all positive',near(H,S+E+T) and min(S,E,T)>0),('sigma\' = e^2 * sigma e',near(S,e*e*G)),('widths e, t',near(-P4[0],e) and near(P0[0],t))]
s8=step(s,t,e)
claims.append(('next state by the doubling is (S,T,E)/(eF)',all(near(a,b/(e*F)) for a,b in zip(s8,(S,T,E)))))
x8=x1+s*P4[0]-s8[0]*s8[2]; M8=((x8-x1)/s,tan4((x8-x1)/s)); claims.append(('tangent at 4P meets the curve again at -8P',near((M8[1]*s)**2,x8**3+D['a']*x8+D['b'])))
claims.append(('the program DBL2 gives H, t\', sigma\' = t^2 F, F^2, e^2 G',check(DBL2,dict(H=lambda v:v['t']**2*(v['s']*v['e']-v['w']**2),tp=lambda v:(v['s']*v['e']-v['w']**2)**2,sp=lambda v:v['s']*v['e']**3,etap=lambda v:v['eta']*(v['s']*v['e']-v['w']**2)),['w','t','e','s','eta'])))
claims.append(('integers 81 49 4 100 19 931 361 400 531 170',all(near(a,b) for a,b in zip((w*w,t*t,e*e,G,F,H,T,S,W,E),(81,49,4,100,19,931,361,400,531,170)))))
for n,ok in claims: assert ok,n
ALT='A real cubic curve with the points P, −2P, 4P, −8P joined by tangents. The four multiplications of round 2 are drawn as rectangles. The chord F from 4P to −4P is a side of the square F·F = t′ and of the rectangle η·F = η′. The rectangle at the left is e² wide and σe high, from 4P down to the tangent at P; its area is σ′. The rectangle at the right, H, is t² high and F wide; a horizontal line from the point where the tangent at 4P crosses the chord from 2P to −2P divides it into σ′ below and w′ = t′ + e′ above.'
if __name__=='__main__':
    p=3.92; kx=27.; ETA=8.5; U=5.5
    BL,GR,OR='#d6e6f2','#d3eee4','#fce9c2'; BAND='#e9edf1'; GD=P['g3']
    nose=min(ux(float(z.real)) for z in __import__('numpy').roots([1,0,D['a'],D['b']]) if abs(z.imag)<1e-9)
    wd=[e*e*p,ETA*p,F*p,F*p]
    RIGHT=516; R=RIGHT-34-wd[3]; x1p=R-U-63; wall=x1p-e*kx; X=lambda x:wall+(x+e)*kx
    xs=[24.,0,0,R]; right2=X(nose)-12-U; xs[2]=right2-wd[2]; xs[1]=xs[2]-18-wd[1]
    print('left of eta',xs[1]-9-xs[0]-wd[0]-U,'nose',X(nose),'xs',xs,'wall',wall,'x1p',x1p,'R',R,'gap3-2',xs[1]-12-xs[0]-wd[0])
    y0=315; Y=lambda y:y0-p*y
    v=SVG(540,800,ALT)
    v.title('Round 2 of the slope-plane doubling:\nthe four multiplications as areas','Both axes are divided by $σ$. The sides of the rectangles are\ndrawn at the vertical scale; $σ,_{ }t,_{ }e = 50, 7, 2$.')
    foot_y=Y(foot); yb=foot_y; gd=dict(color=P['line'],w=.8)
    top4,bot4,top2,bot2,yc=Y(P4[1]),Y(M4[1]),Y(Q2[1]),Y(M2[1]),Y(cut); wl=wall
    # band of F and the horizontals
    v.rect(xs[1]-12,top4,wl-xs[1]+12,F*p,fill=BAND)
    v.line(xs[0],top4,wl,top4,**gd); v.line(xs[1]-12,bot4,wl,bot4,**gd); v.line(xs[0],yb,wl,yb,**gd)
    v.line(x1p,top2,R,top2,color=GD,w=1); v.line(x1p,bot2,R,bot2,color=GD,w=1)
    # wedge, curve
    v.poly([(x1p,bot2),(wl,top4),(wl,yb)],color='none',w=0,fill=P['orangeWash'],closed=True)
    Ytop,Ybot=47,-86
    for seg in branch(D['a'],D['b'],x1-s*6,x1+s*4,n=1600):
        up_=[(ux(a),b/s) for a,b in seg]
        v.poly([(X(a),Y(-b)) for a,b in reversed(up_) if -b>=Ybot]+[(X(a),Y(b)) for a,b in up_ if b<=Ytop],color=P['g2'],w=1.4)
    xt=(Ytop-M2[1])/l0
    # uprights
    so=U; hu=U/2+.4
    v.line(wl+hu,top4,wl+hu,yb,color=C['sigma'],w=U)
    v.line(wl-hu,bot4,wl-hu,yb,color=C['w'],w=U); v.line(wl-hu,top4,wl-hu,bot4,color=P['ink'],w=U)
    v.line(wl,yb,x1p,bot2,color=P['ink'],w=1.1,dash='4 3'); v.line(x1p,top2,x1p,bot2,color=C['t'],w=U)
    # lanes: tint, then operand sides outside of it, each of its exact length
    v.rect(xs[0],top4,wd[0],G*p,fill=OR); v.rect(xs[2],top4,wd[2],F*p,fill=BL)
    a1=M2[1]+S/F; a2=a1+E/F
    for a,b,c in ((M2[1],a1,OR),(a1,a2,GR),(a2,Q2[1],BL)): v.rect(R,Y(b),wd[3],(b-a)*p,fill=c)
    v.line(R,Y(a2),R+wd[3],Y(a2),color='white',w=1.4)
    top=lambda i,y,c: v.rect(xs[i],y-U,wd[i],U,fill=c)
    top(0,top4,C['e']); top(2,top4,P['ink']); top(3,top2,P['ink']); v.rect(xs[1]-12,top4-U,wd[1]+12,U,fill=C['eta'])
    rs=lambda i,a,b,c: v.rect(xs[i]+wd[i],a,U,b-a,fill=c)
    rs(0,top4,yb,C['sigma']); rs(1,top4,bot4,P['ink']); rs(2,top4,bot4,P['ink']); v.rect(R-U,top2,U,bot2-top2,fill=C['t'])
    for dx in (-6,1): v.line(xs[1]+dx-3,bot4+1,xs[1]+dx+3,top4-U-1,color='white',w=2.6)
    # the cut
    v.line(x1p,yc,R+wd[3],yc,color=P['ink'],w=1.1)
    v.line(X(M8[0]),Y(M8[1]),wl,top4,color=P['ink'],w=2); v.line(wl,top4,x1p,yc,color=P['ink'],w=1.6)
    v.poly([(X(xt),Y(Ytop)),(x1p,bot2),(wl,top4)],color=P['ink'],w=2)
    px=lambda a,b:abs(a-b)<1e-6
    assert px((bot2-top2)*wd[3],H*p*p) and px((bot4-top4)*wd[2],T*p*p) and px((yb-top4)*wd[0],S*p*p) and px(bot4-top4,F*p) and px(bot2-top2,t*t*p) and px(yb-bot4,w*w*p) and px(yb-top4,G*p)
    assert px((bot2-yc)*wd[3],S*p*p) and px((yc-top2)*wd[3],W*p*p) and px(wd[2],bot4-top4) and px(Y(a1),yc) and px((Y(a2)-top2),F*p)
    mid=lambda x,y,n,c=P['ink'],size=21,b=True: v.math(x,y+6,n,size=size,color=c,anchor='middle',bold=b)
    cx=R+wd[3]/2
    mid(cx,Y((a2+Q2[1])/2),'t′',C['t']); mid(cx,Y((a1+a2)/2),'e′',C['e']); mid(cx,Y((a1+M2[1])/2),'σ′',C['sigma'],24); mid(xs[2]+wd[2]/2,Y(0),'t′',C['t']); mid(xs[1]+wd[1]/2,Y(0),'η′',C['eta']); v.math(xs[0],yb+23,'σ′',size=24,color=C['sigma'],bold=True)
    bx=R+wd[3]+6; v.path(f'M{bx:.2f},{top2:.2f} h5 V{yc:.2f} h-5',color=C['w'],w=1.3); v.math(bx+9,(top2+yc)/2+6,'w′',size=20,color=C['w'],bold=True)
    la=lambda i,y,n,c,dx=0: mid(xs[i]+wd[i]/2+dx,y-U-14,n,c,20,c!=P['ink'])
    la(0,top4,'e^2',C['e'],2); la(1,top4,'η',C['eta'],2); la(2,top4,'F',P['ink']); la(3,top2,'F',P['ink'])
    mid(cx,bot2+17,'H',b=False)
    # points
    for q in (Q2,M4): v.dot(X(q[0]),Y(q[1]),r=3.4,ring=1.8,color=P['g2'])
    for q in (M2,P4,M8): v.dot(X(q[0]),Y(q[1]),r=4.2,ring=2)
    v.dot(x1p,yc,r=3.2,ring=1.8)
    k=dict(size=18); kg=dict(size=18,color=P['sub'])
    v.math(x1p+9,bot2+19,'−2P',**k); v.math(x1p-9,top2-1,'2P',anchor='end',**kg); v.math(wl+4,top4-13,'4P',**k); v.math(wl-so-15,bot4+16.5,'−4P',anchor='end',**kg)
    v.math(X(M8[0])+2,Y(M8[1])-13,'−8P',anchor='middle',**k); v.rich(X(xt)+8,Y(Ytop)+11,'tangent at $P$',size=15.5,color=P['sub'])
    v.math(wl-so-8,Y(0)+6,'F',size=22,anchor='end'); v.math(wl-so-8,Y(-34),'w^2',size=22,color=C['w'],bold=True,anchor='end'); v.math(wl+so+7,Y(-34),'σe',size=23,color=C['sigma'],bold=True); v.math(x1p+7,Y(15.6),'t^2',size=22,color=C['t'],bold=True)
    # widths
    yr=yb+32
    v.line(wl,yb,wl,yr+11-U/2,**gd); v.line(x1p,bot2+8,x1p,yr-U/2,**gd)
    xe=R+24
    v.line(wl,yr,x1p,yr,color=C['e'],w=U)
    for yy,c,xa in ((yr,C['t'],x1p),(yr+11,C['w'],wl)):
        v.line(xa,yy,xe,yy,color=c,w=U)
        for dx in (0,6): v.line(xe-17+dx,yy+5,xe-13+dx,yy-5,color='white',w=2.4)
    v.math((wl+x1p)/2,yr-9,'e',size=20,color=C['e'],anchor='middle',bold=True); v.math((x1p+xe)/2,yr-9,'t',size=20,color=C['t'],anchor='middle',bold=True); v.math((wl+xe)/2,yr+33,'w',size=20,color=C['w'],anchor='middle',bold=True)
    v.h=int(yr+56)
    v.save('02-round2')
