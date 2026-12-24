#!/usr/bin/env python3
# figure.py out.svg : Figure 1, from the lines of timing.out that give sizes and proving times
import os,re,sys
from math import log
P={}
for l in open(os.path.dirname(os.path.abspath(__file__))+'/timing.out'):
    if m:=re.match(r'(\S+) ([a-z0-9]+)\S* \| sent (\d+) .* proving ([0-9.]+) s',l): P.setdefault((m[1],m[2]),[]).append((float(m[4]),int(m[3])/1e3))
S=[('joined, one tree, 5,236 calls','#000000',('one-tree-joined','joined'),None),('joined, three trees','#56B4E9',('three-trees-joined','joined'),None),
   ('signature, 2,720 calls','#D55E00',('dials-signature','signature'),('base-signature','signature')),('test circuit, 1,532 calls','#0072B2',('one-tree-test','test'),('base-test','test')),
   ('592 calls','#009E73',('one-tree-small','calls594'),None),('228 calls','#CC79A7',('one-tree-small','calls228'),None)]
X=lambda t:91.2+148.8*log(t/.05); Y=lambda b:360-168*log(b/15); o=[]
text=lambda x,y,s,c='#5b6573',a='middle',e='':o.append(f'<text fill="{c}" text-anchor="{a}" x="{x:.1f}" y="{y:.1f}"{e}>{s}</text>')
line=lambda a,b,c,d,s,w=1,e='':o.append(f'<line stroke="{s}" stroke-width="{w}" x1="{a:.1f}" y1="{b:.1f}" x2="{c:.1f}" y2="{d:.1f}"{e}></line>')
text(8,18,'The flat proof roughly halves the base proof; more time buys little','#111','start',' font-weight="700"')
o.append('<rect fill="#fff" height="10" width="10" x="58" y="33" stroke="#5b6573" stroke-width="2"></rect><circle cx="183" cy="38" r="5" fill="#5b6573"></circle>'); text(76,43,'base proof',a='start'); text(196,43,'flat proof',a='start')
for b in 15,20,30,50,70: line(58,Y(b),640,Y(b),'#e3e6ea'); text(52,Y(b)+4,b,a='end')
for t in .05,.1,.2,.5,1,2: line(X(t),62,X(t),392,'#e3e6ea'); text(X(t),409,t)
text(349,428,'prover time, seconds on one core (logarithmic)'); o.append('<text fill="#5b6573" text-anchor="middle" transform="translate(16,227) rotate(-90)">proof size, kB (logarithmic)</text>')
last=0
for name,c,k,base in S:
    p=[(X(t),Y(b)) for t,b in sorted(P[k])]
    if base: t,b=P[base][0]; line(X(t),Y(b),*p[0],c,1,' stroke-dasharray="2 4"'); o.append(f'<rect fill="#fff" height="10" width="10" x="{X(t)-5:.1f}" y="{Y(b)-5:.1f}" stroke="{c}" stroke-width="2"></rect>')
    for a,b in zip(p,p[1:]): line(*a,*b,c,2)
    o+=[f'<circle cx="{x:.1f}" cy="{y:.1f}" r="5" fill="{c}"></circle>' for x,y in p]; last=max(last+17,p[-1][1]+4-8*('three' in name)); text(648,last,name,c,'start')
open(sys.argv[1],'w').write('<svg font-family="-apple-system,Segoe UI,Helvetica,Arial,sans-serif" font-size="13" viewBox="0 0 860 440" xmlns="http://www.w3.org/2000/svg"><rect fill="#fff" height="440" width="860"></rect>'+''.join(o)+'</svg>\n')
