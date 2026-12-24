# best shapes at exact payloads (64 / 256 / 1,024 MiB at lg p bits a symbol); prints bytes and program arguments
from math import *
K={1:47616,2:91648,4:179712,8:355840}
def chk(a,b,vm,KP,NC,DG):
    k1=4096*KP; m1=ceil(a/k1); v=max(16,2**ceil(log2(vm))); u=m1*(b//32//vm); d1=1-(min(a,k1)-1)/(4096*NC); d2=1-(vm-1)/(8*v)
    if u>64 or m1>8 or NC*m1*4096>6.1*a or d1<.5: return 9e9,0
    c=ceil(41.5/-log2(1-d2*(d1-1/32)/2)); lt=ceil(log2(32768*NC))
    return (2*DG*a+c*(2*DG*vm+64*u+32*(log2(v)+lt-5))+1152,c) if c<=128 else (9e9,0)
box=lambda R,nq,k,key:key+R*(42+(R>60000))/8+ceil(ceil(nq/2048)/k)*7424+2.25*nq
for form in ('any','unchecked','self'):
  for nck,KK in ((0,K),(1,{1:513024})):
    for lg in (26,28,30):
      N=2**lg*8/log2(61441); best=(9e9,)
      for k,key in KK.items():
        if form=='unchecked': best=min(best,min((box(a,b,k,key),'code_rows %d %d 1 0 1 4 1 1,0,%d'%(a,b,k)) for a in range(1024,60000,64) for b in [ceil(N/a/32)*32]))
        elif form=='self':
          for T0 in range(1,33):
            for vm in range(17,257):
              b=32*T0*vm; a=ceil(N/b/32)*32+224; m1=ceil(a/4096); u=m1*T0
              if b>60000 or u>64 or m1>8: continue
              v=2**ceil(log2(vm)); c=ceil(41.5/-log2(1-(1-min(a,4096)/16384)*(1-vm/8/v)+1/61441))
              best=min(best,(box(b,a,k,key)+12*a+c*(12*vm+64*u+32*(log2(v)+12))+2144,'self_checking_rows %d %d %d 1 6 %d %d 1'%(b,a,vm,k,c)))
        else:
          for T0 in range(1,33):
            for vm in range(9,257):
              b=32*T0*vm; a=ceil(N/b/256)*256
              if T0*vm%2 or a>40000: continue
              for KP in (1,2,3):
                for NC in range(1,16):
                  x,c=chk(a,b,vm,KP,NC,4)
                  best=min(best,(box(a,b,k,key)+10*b+x,'KP=%d NC=%d two_level %d %d %d 1 5 %d %d 1'%(KP,NC,a,b,vm,k,c)))
      print(form,'levelled' if nck else 'circular','2^%d B:'%lg,int(best[0]),'|',best[1])
