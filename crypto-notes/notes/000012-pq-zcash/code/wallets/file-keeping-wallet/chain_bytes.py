# On-chain bytes per payment for the stateful light wallet on the recursive design, and the comparison with Tachyon.
import os, re, sys
sys.dont_write_bytecode = True
CODE = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')
sys.path.insert(0, os.path.join(CODE, 'shared', 'tachyon-sizes'))
import tachyon_sizes as tachyon
PROOFS=(107480,59840)                  # block proofs of the 128 kB and the 81 kB variant
SHORT=(14600,28760)                    # shortest and longest of the experimental block proofs for the 81 kB variant
OPENING=1632; FIRST=.2                 # what a first contact adds (ML-KEM-1024, padded); share of first contacts
POST=2300/30                           # a monthly post of 2.3 kB, at one send per day
WEEKLY=(180,540)                       # the same for a weekly sender, rounded: the smallest post (about 0.8 kB) or one of 2.3 kB, over 30/7 payments
bare=lambda n,c=1:60+64*n+32*c         # body without memo: n actions in c groups
SCAN=bare(4)+4+32*(3+6+2+49)           # the scanning wallet: one group, a 4-byte expiry, and a memo of 3 + 6 words, 2 of text and 49 of ciphertext
T_PROOF=tachyon.BLOCK_PROOF+tachyon.STAMP   # Tachyon's proof for a merged block, with its stamp
SHAPES=(('two inputs, three new notes',4,96),('two inputs, change folded',3,64),('one input, change folded',2,64))   # name, actions, memo
even=lambda proof,saving:max(3,round((proof-T_PROOF)/saving)) if saving>0 else 'never'   # one or two payments are shorter unmerged, at 7 kB each
if __name__=='__main__':
    for name,n,memo in SHAPES:
        b=bare(n); extra=memo+FIRST*OPENING+POST   # both sides carry the same memos and posts
        t=tachyon.merged(n); s=t-b
        print(name)
        print('  bare %d, repeat %d, first contact %d, mean with posts %.0f'%(b,b+memo,b+memo+OPENING,b+extra))
        for k in(75,500):
            ours=[b+extra+p/k for p in PROOFS]; theirs=t+extra+T_PROOF/k
            print('  mean with block proof at %d per block: %.0f (81 kB variant %.0f), Tachyon %.0f, ratio %.2f'%(k,*ours,theirs,ours[0]/theirs))
        print('  saving %.0f; break-even at %s payments per block (81 kB variant %s; short block proofs %s to %s)'%(s,*[even(p,s) for p in PROOFS+SHORT]))
        print("  mean for a weekly sender: %.0f to %.0f"%tuple(b+extra-POST+w for w in WEEKLY))
        print("  with a weekly sender's posts on our side alone: %s to %s"%tuple(even(PROOFS[0],s-(w-POST)) for w in WEEKLY))
    print('three new notes on our side, two on Tachyon\'s: break-even at %d'%even(PROOFS[0],tachyon.merged(3)-bare(4)))
    print('scanning wallet: bare %d, with memo %d; Tachyon\'s mean payment with three new notes %.0f'%(bare(4)+4,SCAN,tachyon.merged(4)+96+FIRST*OPENING+POST))
    print('saving on a repeat with ML-KEM-1024, -768, -512: %d, %d, %d'%tuple(SCAN-d-bare(4)-96 for d in(0,480,800)))
    flat=open(os.path.join(CODE,'systems','flat-ledger-memos','prices.out')).read().replace(',','')
    for k in(910,75):
        ours=list(map(int,re.search(r'repeat %d +(\d+) \((\d+)\)'%k,flat).groups()))   # the flat wallet's repeats, and with set W
        t=tachyon.block(k,3,58)/k; print('flat design at %d per block: Tachyon with 58 bytes of memo %.0f, ratios %.1f (%.1f)'%(k,t,ours[0]/t,ours[1]/t))
