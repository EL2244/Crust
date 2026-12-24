# flips.py wires count step out : groups of eight wires, seven with one bit flipped (every step-th byte) and one honest
# flips.py verdicts flipped check program [pin] : counts the bulk check's verdicts and compares them with the lone check's
import sys,random,subprocess,os
a=sys.argv
if a[2].isdigit():
    w=open(a[1],'rb').read(); n=int(a[2]); L=len(w)//n; g=random.Random(1); o=[]
    for k,p in enumerate(range(0,L,int(a[3]))):
        x=bytearray(w[k%n*L:][:L]); x[p]^=1<<g.randrange(8); o.append(bytes(x))
        if k%7==6: o.append(w[k%n*L:][:L])
    open(a[4],'wb').write(b''.join(o[:len(o)//8*8]))
else:
    v=open(a[1],'rb').read(); w=open(a[2],'rb').read(); L=len(w)//len(v); os.makedirs('f',exist_ok=True)
    for i in range(len(v)): open(f'f/{i}','wb').write(w[i*L:][:L])
    r=subprocess.run(a[3:]+['c']+[f'f/{i}' for i in range(len(v))],capture_output=True,text=True).stdout.split('\n')[:-2]; assert len(r)==len(v),'the lone check gave %d verdicts'%len(r)
    print(f'bulk check, flips accepted {sum(v)-sum(v[7::8])}/{len(v)//8*7}, honest neighbour {sum(v[7::8])}/{len(v)//8}, verdicts that differ from the lone check {sum((l[0]=="a")!=x for l,x in zip(r,v))}')
