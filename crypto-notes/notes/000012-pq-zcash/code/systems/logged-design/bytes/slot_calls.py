# slot_calls.py: hash calls of a group proof's Check, with or without a signature checked inside it, against the room of a node's slot
from math import ceil
SIG={'none':(0,0),'short hash signer':(1,2298),'SLH-DSA-128f':(12,2136)}   # blocks of 64 calls, lanes of the signature's port
def leaf(K,mu,sig,ew):   # K epochs, fold mu, ew encrypted witness -> calls on columns, messages, positions
    t,s,kd,sc,c0=(40,640,40,1,128) if mu==4 else (59,860,44,0,96)    # t columns opened, s degree of the random modulus
    hb,ct=SIG[sig]; beta=hb+1+2*K//64; rp=8//mu; m3=4*beta+1
    pl=32+8+(4+8 if ct else 0)+ct+(8+75+1 if ew else 0)    # lanes of the ports
    ms=[4+pl+512,8+2*s,8+632,8+312,8+2*(5*(m3-1)+1),8+2*(1664-kd)+2*(94+m3-1),8+(1792-kd)*mu//4]
    by=c0+16*sc+128*rp*(hb+1)+92*rp*(2*K//64); col=(by+8+135)//136   # live places only (23 of 32 a read), 136-byte blocks, salt in block 0
    return t*(col+10),sum(x//17+1 for x in ms),ceil(t/8)
print('room of a slot',64*31,64*35)
for sig in SIG:
    for ew in (0,1): print(sig,'encrypted witness',ew,[(K,)+min((sum(leaf(K,m,sig,ew)),m) for m in (4,8) if 8*(1+8//m*(SIG[sig][0]+1+K//32))<=(512 if m==4 else 256)) for K in (128,256,512)])
