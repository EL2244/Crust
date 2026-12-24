from kit import *; from curve import *
s_,t_,e_=18,3,2; S=state(s_,t_,e_); w_=e_+t_; F_=s_*e_-w_*w_
x1=S['P2'][0]
UX,UY=54,9; WX=236; Y0=394.5            # px per unit of sigma across, upright; the wall x2; the axis y=0
px=lambda X:WX+UX*(X+e_)                # X = (x-x1)/sigma
py=lambda Y:Y0-UY*Y                     # Y = y/sigma
N=lambda p:((p[0]-x1)/s_,p[1]/s_)
A=N(S['P']);B=(0,-N(S['P2'])[1]);D=N(S['P4'])       # P, -2P, 4P
l=lambda X:A[1]+S['l0']*(X-t_)          # tangent at P
m=lambda X:D[1]+(-S['l1'])*(X+e_)       # tangent at -2P
q=lambda X:l(X)+(X-t_)**2               # parabola
k=lambda X:q(0)+(S['l0']-2*t_)*X        # the parabola's own tangent at 2P
f=lambda X:(X*s_+x1)**3+S['a']*(X*s_+x1)+S['b']
c=lambda X:max(f(X),0)**.5/s_           # the curve
z=lambda a,b:abs(a-b)<1e-9
CL=[]
def claim(name,ok): assert ok,name; CL.append(name)
claim('P, -2P, 4P, 2P, -4P on the curve',all(abs(c(p[0])-abs(p[1]))<1e-9 for p in(A,B,D)))
claim('widths x0-x1=t, x1-x2=e, x0-x2=w in units of sigma',z(A[0],t_) and z(D[0],-e_) and z(A[0]-D[0],w_))
claim('tangent at P touches the curve at P and passes -2P',z(l(0),B[1]) and z(S['l0'],(3*S['P'][0]**2+S['a'])/(2*S['P'][1])))
claim('tangent at -2P touches the curve there and passes 4P',z(m(0),B[1]) and z(-S['l1'],(3*x1*x1+S['a'])/(-2*S['P2'][1])))
claim('parabola = tangent at P + X^2; passes P, 2P, -4P',z(q(t_),A[1]) and z(q(0),-B[1]) and z(q(-e_),-D[1]))
claim('t^2 = fall from parabola to tangent at x1 = 2P to -2P',z(q(0)-l(0),t_**2))
claim('w^2 = fall at x2, -4P to the tangent',z(-D[1]-l(-e_),w_**2))
claim('e^2 = fall at x2 from the parabola (-4P) to its tangent at 2P',z(q(-e_)-k(-e_),e_**2))
claim('slope of the green tangent is the parabola slope at 2P',abs((q(1e-5)-q(-1e-5))/2e-5-(S['l0']-2*t_))<1e-6)
claim('sigma = opening at unit run, sigma e = opening at x2',z(m(-1)-l(-1),s_) and z(m(-e_)-l(-e_),s_*e_))
claim('F = chord 4P to -4P = sigma e - w^2',z(2*D[1],F_) and z(m(-e_)-l(-e_)-w_**2,F_))
for j in range(1,w_+1): claim(f'fall at run {j} from P is {j*j}',z(q(t_-j)-l(t_-j),j*j))
# program
LV1=[('r3','*','e','e'),('r2','*','s','e'),('r1','*','w','w'),('r0','*','t','t')]
check(LV1,dict(r3=lambda v:v['e']**2,r2=lambda v:v['s']*v['e'],r1=lambda v:v['w']**2,r0=lambda v:v['t']**2),['e','s','w','t'])
claim("the curve's own tangent at 2P passes -4P, unlike the green one",z(-B[1]+S['l1']*(-e_),-D[1]) and not z(k(-e_),-D[1]))
claim('F = G - u',z(F_,S['G']-w_**2))
ALT="A curve with points P, −2P, 4P. A parabola is tangent to it at P and passes through 2P and −4P. It lies t² above its tangent at P at the x-coordinate of 2P, and w² above it at −4P; it lies e² above its tangent at 2P, drawn in green, at −4P. The tangents to the curve at P and −2P differ in slope by σ and are σe apart at the x-coordinate of 4P, and F = σe − w². Horizontal lines carry the four values into four lanes, which multiply e, σ, w, t by e, e, w, t. Drawn for σ = 18, t = 3, e = 2."
XR=3.17; KR=0; CV=('#c4cbd3',3.2); YT=172

H=764; s=SVG(540,H,aria=ALT)
CO=dict(e=C['e'],s=C['sigma'],w=C['w'],t=C['t']); SY=dict(e='e',s='σ',w='w',t='t')
VAL=dict(e=e_,s=s_,w=w_,t=t_)
CW,CH,BW=37,27,18; cx0=42                      # register cells
bx={r:cx0+CW*(i+.5) for i,r in enumerate(['r3','r2','r1','r0'])}
W=px(-e_); yt,y2,yf=py(D[1]),py(-D[1]),py(l(-e_))      # the wall; 4P, -4P, foot
UW=5                                            # width of an upright
xs,xe=W-UW-5,W+UW/2                   # sigma e to the left of the wall, e^2 touching it on the right
foot=yf+18; ry=foot+19
# wash
s.poly([(W,yt),(px(0),py(B[1])),(W,yf)],color='none',w=0,fill=P['orangeWash'],closed=True)
# vertical guides down to the ruler
for X,Y in ((-e_,l(-e_)),(0,B[1]),(t_,A[1])): s.line(px(X),py(Y),px(X),ry-2.75,P['g4'],.9)

# horizontal guides, upright at the curve to bar in its lane
L=lambda r:bx[r]-BW/2
for a,b,Y in [(L('r2'),W,D[1]),(L('r3'),xe,-D[1]),(L('r2'),W,l(-e_)),(L('r0'),px(0),q(0)),(L('r0'),px(0),l(0)),(L('r3'),W,k(-e_))]: s.line(a,py(Y),b,py(Y),P['g4'],.9)
# real curve
import numpy as np
Xl=(min(z_.real for z_ in np.roots([1,0,S['a'],S['b']]) if abs(z_.imag)<1e-9)-x1)/s_
upx=[(Xl+(XR-Xl)*u*u) for u in np.linspace(0,1,500)]
s.poly([(px(X),py(-c(X))) for X in reversed(upx) if -c(X)>l(-e_)+1]+[(px(X),py(c(X))) for X in upx],CV[0],CV[1])
pt=lambda fn,X:(px(X),py(fn(X)))
# uprights
def up_(x,Ya,Yb,col,w=UW): s.line(x,py(Ya),x,py(Yb),col,w)
up_(px(0),q(0),l(0),C['t']); up_(W,-D[1],l(-e_),C['w']); up_(W,D[1],-D[1],P['ink'])
up_(xs,D[1],l(-e_),C['sigma']); E5=-e_+UW/UX; s.rect(W-.8,y2,UW/2+.8,py(k(-e_))-y2+.6,fill='white'); 
s.poly([pt(k,-e_),(W+UW/2+.1,py(k(-e_))),(W+UW/2+.1,y2),(W,y2)],'none',0,fill=P['orangeWash'],closed=True); s.poly([pt(q,-e_),pt(q,E5),pt(k,E5),pt(k,-e_)],'none',0,fill=C['e'],closed=True)
h_=UW/2/UX; s.poly([pt(m,-1-h_),pt(m,-1+h_),pt(l,-1+h_),pt(l,-1-h_)],'none',0,fill=C['sigma'],closed=True)
# tangent at 2P (green), path, parabola
s.poly([pt(k,KR),pt(k,-e_+.005)],C['e'],1.5,cap='butt')
s.poly([pt(l,t_),pt(l,0),pt(m,-e_)],P['ink'],1.8)
s.poly([pt(l,0),pt(l,-e_)],P['ink'],1.1,dash='4 3',cap='butt')
s.poly([pt(q,X) for X in np.linspace(-e_,XR-.055,200)],P['ink'],2.6)
for p in ((0,-B[1]),(D[0],-D[1])): s.dot(px(p[0]),py(p[1]),P['g2'],r=3.4,ring=1.8)
for p in (A,B,D): s.dot(px(p[0]),py(p[1]),r=4.2,ring=1.8)
# lanes
ends=dict(r3=(k(-e_),q(-e_)),r2=(l(-e_),m(-e_)),r1=(l(-e_),q(-e_)),r0=(l(0),q(0)))
CR=dict(r3=C['e'],r2=C['sigma'],r1=C['w'],r0=C['t'])
ytop=YT; yres=foot+6
for o,op,a,b in LV1:
    x=bx[o]; lo,hi=ends[o]
    claim(f'lane {o}: bar length {hi-lo:g} = {VAL[a]} x {VAL[b]}',z(hi-lo,VAL[a]*VAL[b]))
    top=D[1] if o=='r1' else hi
    s.line(x,ytop+2*CH,x,py(top),P['g4'],.8); s.line(x,py(lo),x,yres,P['g4'],.8)
    n,hh=VAL[b],VAL[a]
    s.rect(x-BW/2,py(hi),BW,UY*(hi-lo),fill=CR[o])
    for j in range(1,n): s.line(x-BW/2-.5,py(lo+j*hh),x+BW/2+.5,py(lo+j*hh),'#ffffff',1.5)
    for r,v in ((0,a),(1,b)):
        s.rect(x-CW/2,ytop+r*CH,CW,CH,stroke=P['outline'],sw=1); s.math(x,ytop+r*CH+19.5,SY[v],20,CO[v],anchor='middle',bold=True)
    s.rect(x-CW/2,yres,CW,CH+3,stroke=P['outline'],sw=1)
    s.math(x,yres+21.5,(SY[a]+'^2') if a==b else 'σe',20,CR[o],anchor='middle',bold=True)
xf=bx['r1']; s.line(xf,yt,xf,y2-.9,P['ink'],UW); s.math(xf+7,py(-.9),'F',20)
s.text(cx0,ytop-8,'four lanes',15.5,P['faint']); s.text(24,ytop+CH+19.5,'×',18,P['sub']); s.text(24,yres+21,'=',18,P['sub'])
# ruler
def seg(a,b,y,col,n):
    s.rect(px(a),y-2.75,(b-a)*UX,5.5,fill=col)
    for j in range(1,n): s.line(px(a)+j*UX,y-3.2,px(a)+j*UX,y+3.2,'#ffffff',1.4)
seg(-e_,0,ry,C['e'],e_); seg(0,t_,ry,C['t'],t_); seg(-e_,t_,ry+10,C['w'],w_)
s.line(px(0),ry-3.2,px(0),ry+3.2,'#ffffff',2.4)
s.math(px(-1),ry-8,'e',20,C['e'],anchor='middle',bold=True); s.math(px(1.5),ry-8,'t',20,C['t'],anchor='middle',bold=True); s.math(px(.5),ry+30,'w',20,C['w'],anchor='middle',bold=True)
# labels
s.math(px(t_)-11,py(A[1])-3,'P',20,anchor='end')
s.math(px(0)-10,py(q(0))-8,'2P',20,P['sub'],anchor='end'); s.math(px(0)+11,py(B[1])+6,'−2P',20)
s.math(W-3,yt-10,'4P',20,anchor='middle'); s.math(xs-9,y2+20,'−4P',20,P['sub'],anchor='end')
s.math(px(-1)+7,py(-11.5),'σ',22,C['sigma'],bold=True)
s.bracket(px(-1),px(0),py(l(-1))+8,'1',size=18,math=True,color=P['g1'])
s.text(px(1.72),py(21),'parabola',16,P['ink'],anchor='end',bold=True)
s.text(px(2.02),py(-20.6),'curve',16,P['g2'])
s.math(W+8,py(-.9),'F',20); s.math(W+8,py(-20.6),'w^2',20,C['w'],bold=True); s.math(xs-7,py(-20.6),'σe',20,C['sigma'],anchor='end',bold=True); s.math(xe+9,py(-11.6),'e^2',20,C['e'],bold=True); s.math(px(0)-6,py(-1.4),'t^2',20,C['t'],anchor='end',bold=True)
s.title('Round 1\u200a of the slope-plane doubling','Squares: vertical distances from the parabola to its tangents.\nBoth axes are divided by $σ$, the sum of the tangent slopes.')
s.save('02-round1'); print(len(CL),'claims')
