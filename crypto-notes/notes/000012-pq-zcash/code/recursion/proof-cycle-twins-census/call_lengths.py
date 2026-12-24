# Lengths in words of the keyed call classes (leaves, caps, fold steps, headers), against the lengths 5 and 9 of other keyed calls.
sh={'Z':(52,[(6,13,48),(5,13,16)],1),'S':(52,[(6,14,36),(4,14,14)],0),'W':(106,[(7,11,237),(4,10,91),(4,9,32)],0),'D':(106,[(7,12,63),(5,11,21)],0)}
S=set()
for k,(R,lv,z) in sh.items():
    leaf=[R+(11 if z else 0)+1]+[3*2**a+1 for a,_,_ in lv[1:]]; root=[8*t for *_,t in lv]
    print(k,'leaf',leaf,'root',root); S|=set(leaf+root)
def split(n): return [4+min(124,n-i) for i in range(0,n,124)]
for nm,n,z in [('1 slot Z',1,1),('2 slots Z',2,1),('1 slot plain',1,0),('wc',8,0),('wr',64,0)]:
    s=split(11*n+(19 if z else 0)); print(nm,s); S|=set(s)
# tree node 8; sumcheck step 10; step 1 and the pads' commitment 12; pads 162 or 126; header 175 or 139; step 1 with a record's digest 16
S|={8,10,12,162,126,175,139,16}
print(sorted(S),'meets 5 or 9:',bool(S&{5,9}))
print('blocks off zone and public block',15872//4-64-1)
for w in (139,175):
    b=-(-w//8); print('header words',w,'blocks',b+(b>16),'row+header+F+F1 =',1663+b+(b>16)+2)
print('record room, narrow / wide MB',3*2**14*24/1e6,3*2**19*24/1e6)
