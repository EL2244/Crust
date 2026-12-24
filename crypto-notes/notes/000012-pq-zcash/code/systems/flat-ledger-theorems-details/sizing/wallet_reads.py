# What column wallets and validating wallets ('full node') read per day (S9), at 75 and 910 payments per block.
# Three figures in a row are for memo entries of 848, 1,168 and 1,648 bytes (ML-KEM-512, -768, -1024). Entries and totals are in GB, and other parts in MB unless marked.
# Inputs: an assumed header of 1,500 + 256 bytes, and block proof sizes over SLH-DSA wallet proofs of six rounds (shared/keccak-block-proof/means.out), then seven (modeled, block_proof.out).
for pb in (75,910):
    pay=pb*1152; nm=2*pay; E=32768
    hdr=1152*(1500+128+128)/1e6
    fil=2*pb*E*32/1e9; leaves=2*pb*E/3
    print(pb,'pay/day',pay,'hdr',round(hdr,2),'names',round(nm*32/1e6,1),'file GB',round(fil,3),'calls M',round(2*leaves/1e6,1),
      'cm',round(pay*114/1e6,1),'a+m+pad+fee',round(pay*79/1e6,1),'entries',round(pay*848/1e9,3),round(pay*1168/1e9,3),round(pay*1648/1e9,3),
      'treecalls M/day',round(nm/1e6,2))
    col=hdr+nm*32/1e6+pay*193/1e6
    print(' column wallet MB less entries',round(col,1),'total GB',round(col/1e3+pay*848/1e9,2),round(col/1e3+pay*1168/1e9,2),round(col/1e3+pay*1648/1e9,2))
    for seal in ((253e3,108e3) if pb==75 else (311e3,140e3)):
        st=312 if seal in(253e3,311e3) else 364
        full=hdr+(pay*(254+st)+1152*seal)/1e6
        print(' full node MB less entries',round(full),'total MB',*[round(full+pay*e/1e6) for e in (848,1168,1648)])
    print(' year restore TB', round(col*365/1e6+pay*848*365/1e12,3),round(col*365/1e6+pay*1168*365/1e12,3), round(col*365/1e6+pay*1648*365/1e12,3))
for pb in (75,910):
    p=pb*1152; c=1152*(1500+128+128)/1e6+p*(64+114+79)/1e6
    print('column, buffered',pb,round(c+p*848/1e6),round(c+p*1168/1e6),round(c+p*1648/1e6),'buffer GB',round((32768+4608)*pb*64/1e9,2),'calls M/day',round((c+p*848/1e6)/136,1),round((c+p*1168/1e6)/136,1),round((c+p*1648/1e6)/136,1))
# A payment of class n has n names, n commitments and n - 1 entries. A flood fills each block with 2^14 inputs, in class 16.
per=lambda n,e:n*(32+57)+79+(n-1)*e
print('class 4 over class 2',*[round(per(4,e)/per(2,e),1) for e in (848,1168,1648)])
print('flood GB/day',*[round(1152*1024*per(16,e)/1e9,1) for e in (848,1168,1648)],'buffer GB',round((32768+4608)*2**14*32/1e9,1))
# What relays carry: the bodies of S1 at K = 128 and 512, on six rounds and on seven.
print('bodies GB/day at 910 a block',*[round(1152*910*b/1e6) for b in (639,840,285,400)])
