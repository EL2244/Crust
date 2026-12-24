# Megabytes per day read by the channel wallet, the stateful wallet in the recursive design's specification.
# Servers keep one set of lookup tables per epoch. Block headers and Merkle paths (witnesses) are counted, and sends are not.
from lookup_cost import *
RATES=(1,6.7,10,12,100)
def tables(r,x,c,notes,pad):
    "name: (records, mean bytes, most bytes, needs) at fill x of the open epoch; buckets of 32 prints, runs of 32 leaves"
    n=r*E*x; lv=375*r; lg=ceil(log2(lv)); k=ceil(lv/32); w=lambda a,v:32+a*v; top=32+6*sqrt(32)+4; ul=lambda v:34+32*v+37*(v/5+1)+32*max(lg-5,0)
    return dict(first=(.2*n,1772,1772,2),tags=(2.8*n/32,w(4,32),w(4,top),pow2(2*c+4) if pad else 2*c+1),memo=(2.8*n,204,204,4),
                words=(5.5*n/32,w(8,32),w(8,top),pow2(notes+8) if pad else notes+1),paths=(4096*x*k,ul(lv/k),ul(min(lv,32)),4),repeats=(.01*n,518,1772,2))
G=dict(first=2,tags=32,memo=4,words=16,paths=4,repeats=2)   # needs a pass
NEED=dict(first=.2,memo=2,paths=2,repeats=.01)              # unpadded: single reads a day
def rd(k,t,g,pad): N,l,mx,q=t; return table(f3(N),round(l),round(mx),g,ceil(q/g)+(k=='tags' and pad))
def history(r,q): N,l=runs(4*r*E,128,3); return table(f3(max(N,1)),l,l,8,ceil(q/8))[0]+8*N   # one closed epoch's file
lists=lambda r:86400*r*(1.6+.81)+1152*40   # clear lists of first tags and repeats, a day
def day(r,c=30,notes=12,pad=1):
    p={}
    for k in G:
        T=lambda x:tables(r,x,c,notes,pad)[k]
        if not pad and k in NEED: p[k]=NEED[k]*rd(k,T(.5)[:3]+(1,),1,0)[0]; continue
        p[k]=3/4*sum(rd(k,T(x),G[k],pad)[0] for x in FILL)+EP*rd(k,T(1),G[k],pad)[0]   # three syncs and the closing read
        if k=='tags' and not pad: p[k]+=rd(k,T(.5),G[k],0)[2]
    p.update(history=EP*history(r,pow2(notes) if pad else notes),clear=HEADERS+lists(r)+(3+EP)*2*13*72)
    return p
if __name__=='__main__':
    P=lambda t,f:print('%-44s'%t,' / '.join(mb(f(r)) for r in RATES),flush=True); tot=lambda *a,**o:sum(day(*a,**o).values())
    print('MB at',RATES,'payments a second')
    for pad,t in((1,'padded'),(0,'unpadded')):
        P(t+', 30 channels, twelve notes',lambda r:tot(r,pad=pad)); P('  witness reads in it',lambda r:day(r,pad=pad)['paths']+day(r,pad=pad)['history']); P('  73 channels',lambda r:tot(r,73,pad=pad))
    for nt in(40,100,377): P('padded, %d notes'%nt,lambda r:tot(r,notes=nt))
    P('history, a year',lambda r:Y*history(r,16))
    P('a year asleep, padded, history apart',lambda r:Y*(sum(rd(k,t,G[k],1)[0] for k,t in tables(r,1,30,12,1).items())+(HEADERS+lists(r))/EP))
    P('a send session adds',lambda r:rd('words',tables(r,.5,30,12,0)['words'],16,1)[0]+128*HEADERS/1152+min((table(f3(4*r*E),32,32,g,ceil(8/g)) for g in(1,2,4,8,16,32)),key=score)[0])   # one pass on the words, clear reads taken at the size of 128 headers (assumed), 8 file words
    P('posts of 4,128 B read whole, a year back',lambda r:Y*r*E/30*4128)
    print('repeat list under full junk blocks, GB a day: %.2f'%(1152*(2**21-6e4)/232*81/1e9))
