# Reads the rows of a layer table on standard input. For each layer that is not staggered, prints the bits of the sample round and of the
# projection round by the list test, with 17 bits of grinding, rounded down. The shape files of these layers all have eta=2, sig0=2 and lw0=118.0941.
import os,sys
from math import floor
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../terminal-common'))
from list_test import epsdp
for l in sys.stdin:
    if '| st |' in l or l[0]!='|': continue
    c=[x.strip().replace(',','') for x in l.split('|')]; L,D=map(int,c[2].split()); k,t,t0,a=int(c[4]),int(c[7]),int(c[8]),int(c[9]); m_,r=c[6].split('·'); b_,e_=r.split('^'); n=int(m_)*int(b_)**int(e_)
    e1,e2=epsdp(n,k,L,2,D,t,t0,a,118.0941,2)
    print(c[1],floor(10*(17-e1))/10,floor(100*(17-e2))/100)
