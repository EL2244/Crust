
from kit import *; from curve import *
s_,t_,e_=18,3,2; w_=t_+e_
S=state(s_,t_,e_); sg=float(s_)
x1,y1=S['P2']; fx=lambda x:(x-x1)/sg; fy=lambda y:y/sg      # both axes divided by sigma: slopes unchanged
P0=(fx(S['P'][0]),fy(S['P'][1])); M2=(0.,-fy(y1)); P4=(fx(S['P4'][0]),fy(S['P4'][1]))
l0=S['l0']; m1=-S['l1']                                      # slopes in and out at -2P
ell=lambda X:M2[1]+l0*X; em=lambda X:M2[1]+m1*X
A=[]
def claim(name,a,b): assert abs(a-b)<1e-9,(name,a,b); A.append(name)
claim('t = (x(P) - x(2P))/sigma = 3',P0[0]-M2[0],3); claim('e = (x(2P) - x(4P))/sigma = 2',M2[0]-P4[0],2); claim('w = e + t = 5',P0[0]-P4[0],5)
f=lambda x:x**3+S['a']*x+S['b']
for n,(x,y) in (('P',S['P']),('-2P',(x1,-y1)),('4P',S['P4'])): claim(n+' is on the curve',(f(x)-y*y)/max(1,y*y),0)
claim('first leg is the tangent at P',l0,(3*S['P'][0]**2+S['a'])/(2*S['P'][1])); claim('first leg passes -2P',ell(P0[0]),P0[1])
claim('second leg is the tangent at -2P',m1,(3*x1*x1+S['a'])/(-2*y1)); claim('second leg passes 4P',em(P4[0]),P4[1])
claim('the tangents at run 1 before -2P are sigma = 18 apart',em(-1)-ell(-1),18)
claim('sigma = slope in - slope out',l0-m1,18)

u=84; vv=8.4; xw=76; top=124
X=lambda x:xw+(x+2)*u
Y=lambda y:top+(P0[1]-y)*vv
snap=lambda z:round(z*2.5)/2.5
v=SVG(540,800,'A real curve with points P, minus 2P and 4P joined by two segments, each tangent to the curve where it starts. Guides project their x-coordinates onto bars e of 2 units, t of 3 and w of 5. The vertical gap between the two tangent lines, one unit to the left of minus 2P, is the orange bar sigma, 18 units. Lines lead the four values into the lanes of a register: e, sigma, w, t.')
v.title('The slope-plane state of a point','Segments: the tangents at $P$ and at $−2P$. Both axes are divided\nby $σ$; the vertical scale is one tenth of the horizontal.')
foot=ell(-1); TH=5.6; yr=snap(Y(foot)+62); yreg=snap(yr+56); DB=13; ch=68; yw=snap(yreg+ch+38); cw=70; p=cw/u
cx={'e':X(-1-p),'s':X(-1),'w':X(-1+p),'t':X(-1+2*p)}
# wedge
v.poly([(X(0),Y(M2[1])),(X(-1),Y(em(-1))),(X(-1),Y(foot))],color='none',w=0,fill=P['orangeWash'],closed=True)
# guides
G=lambda x,a,b: v.line(X(x),a,X(x),b,color=P['line'],w=.8)
hb=TH/2
G(-2,Y(P4[1]),yr-hb); G(-2,yr+hb,yreg); G(-2,yreg+ch,yw-hb); G(3,Y(P0[1]),yr-hb); G(3,yr+hb,yw-hb); G(0,Y(M2[1]),yr-hb)
# curve
ylo=foot-.6
for seg in branch(S['a'],S['b'],-400,x1+3.19*sg,n=4000):
    up=[(fx(x),fy(y)) for x,y in seg]
    v.poly([(X(a),Y(b)) for a,b in up],color=P['g2'],w=1.4)
    v.poly([(X(a),Y(-b)) for a,b in up if -b>ylo],color=P['g2'],w=1.4)
# sigma: an upright at run 1, its ends cut along the two tangents
h=2.8/u
v.poly([(X(-1-h),Y(em(-1))),(X(-1),Y(em(-1))),(X(-1+h),Y(em(-1+h))),(X(-1+h),Y(ell(-1+h))),(X(-1),Y(foot)),(X(-1-h),Y(foot))],color='none',w=0,fill=C['sigma'],closed=True)
for i in range(1,18):
    yy=Y(foot+i); v.rect(X(-1)-3,yy-(.8 if i%5==0 else .4),6,1.6 if i%5==0 else .8,fill='#ffffff')
# legs
v.line(X(3),Y(ell(3)),X(0),Y(M2[1]),color=P['ink'],w=2); v.line(X(0),Y(M2[1]),X(-2),Y(P4[1]),color=P['ink'],w=2)
v.line(X(0),Y(M2[1]),X(-1),Y(foot),color=P['ink'],w=1.1,dash='4 3')
v.math(X(-1)-12,Y((em(-1)+foot)/2)+10,'σ',size=24,color=C['sigma'],anchor='end',bold=True)
# rulers
def bar(a,b,y,c,lab,lx,ly,gap={}):
    v.line(X(a),y,X(b),y,color=c,w=TH)
    for i in range(int(a)+1,int(b)): g=gap.get(i,1.2); v.rect(X(i)-g/2,y-TH/2-.3,g,TH+.6,fill='#ffffff')
    v.math(lx,ly,lab,size=21,color=c,anchor='middle',bold=True)
dt=yreg; v.line(cx['e'],yr,cx['e'],dt,color=C['e'],w=1.4); v.line(cx['t'],yr,cx['t'],dt,color=C['t'],w=1.4); v.line(cx['w'],yreg+ch,cx['w'],yw,color=C['w'],w=1.4)
bar(-2,0,yr,C['e'],'e',X(-1.5),yr-13,{-1:4.0}); bar(0,3,yr,C['t'],'t',X(1.5),yr-13); bar(-2,3,yw,C['w'],'w',X(.5),yw+25)
v.rect(X(0)-.6,yr-TH/2-.3,1.2,TH+.6,fill='#ffffff')
v.line(X(-1),Y(foot),X(-1),dt,color=C['sigma'],w=1.4)
yb=snap(Y(foot)+14); v.bracket(X(-1),X(0),yb); v.text(X(-.5),yb+22,'1',size=17,color=P['sub'],anchor='middle',font=MATH)
# register
for i,k in enumerate('eswt'):
    v.rect(cx[k]-cw/2,yreg,cw,ch,fill='#ffffff',stroke=P['g2'],sw=1.2)
    v.text(cx[k],yreg+ch-11,{'s':'18','e':'2','t':'3','w':'5'}[k],size=17,color=P['sub'],anchor='middle',font=MATH)
    v.math(cx[k],yreg+30,{'s':'σ'}.get(k,k),size=26,color=C['sigma'] if k=='s' else C[k],anchor='middle',bold=True)
v.text(cx['t']+cw/2+10,yreg+ch/2+5,'four lanes',size=15.5,color=P['faint'])
assert abs(cx['s']-X(-1))<1e-9 and X(-2)<cx['e']<X(-1) and X(0)<cx['t']<X(3) and X(-2)<cx['w']<X(3) and cx['e']<cx['s']<cx['w']<cx['t']
assert abs(vv*10-u)<1e-9; A.append('heights at one tenth of widths')
A.append("sigma's wire has its upright's abscissa; those of e, t, w lie within their bars; order e sigma w t"); print(len(A),A)
# points
for (a,b),n,dx,dy,an in ((P0,'P',-13,-3,'end'),(M2,'−2P',13,6,'start'),(P4,'4P',-2,-14,'middle')):
    v.dot(X(a),Y(b),r=4.2); v.math(X(a)+dx,Y(b)+dy,n,size=20,anchor=an,halo=True)
svg=''.join(v.parts)
for i,k in enumerate('eswt'):
    if k!='w': assert f'x2="{cx[k]:.2f}" y2="{yreg:.2f}"' in svg
print('wires of e, sigma, t end on the cells')
v.h=int(yw+46); print('h',v.h)
v.save('02-register')
