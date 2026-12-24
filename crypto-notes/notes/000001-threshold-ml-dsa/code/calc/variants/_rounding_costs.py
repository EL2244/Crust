"""Bytes of the secret rounding and of a signature on each engine, for the capped window and for the smoothed rounding.

window(engine, m) prices a signature of the capped window at margin m, and coarse(name, b) one attempt of the smoothed rounding on b + 4 bits.
An argument form names them 'window' and 'smoothed'. Bits are per coefficient of w unless said. A Show is one form of degree two in wires,
opened under a mask. K attempts make a batch.
"""
import itertools
from collections import Counter
from math import ceil, comb, exp, log, log2, sqrt

q, NW, NZ, E, G = 8380417, 1536, 1280, 32, 523776
Z, KT, AES = 3200, 256*9*23/8, 7.0e9*8/1.5     # a response at 20 bits; key tags among three; bits of stream per second
cell = lambda b: -(-q >> b)
HX, HY = (0, 3000, 6000, 9000, 11000, 13000, 16000), (0.9951, 0.9923, 0.9828, 0.9565, 0.9074, 0.8246, 0.62)
def hints(extra):                               # chance that 55 hints serve, for noise of this deviation beside c t0 (simulated by rounding_codes.py; the last point is extrapolated)
    i = max(j for j in range(len(HX)-1) if HX[j] <= extra); t = (extra**2 - HX[i]**2)/(HX[i+1]**2 - HX[i]**2)
    return 1 - exp((1-t)*log(1 - HY[i]) + t*log(1 - HY[i+1]))
# ---- adder networks
def node(cols):
    n, c, s = len(cols), 0, 0
    for i in range(n-1):
        c = (cols[i] + c)//2
        if i == n-2: c = min(c, 1)              # only the parity of the carries enters the top place
        s += c
    return s
CODES = {(11,5): [(3, [1,2,2,2,3,3,4,4,4,5,5])], (13,6): [(2, [1,1,1,1,2,2,2,2,3,3]), (3, [1,1,1,2,3,3,3,4,4,4,6,6,6])],
  (17,8): [(2, [1]*5+[2]*5+[3]*3), (3, [1,1,1,1,2,3,3,3,3,4,4,4,4,6,6,6,6])],
  (25,12): [(3, [1]*4+[2]*4+[3]*3+[4]*3+[5]*4+[6]*3+[7]*2), (3, [1]*4+[2]*4+[3]*3+[4]*4+[5]*3+[6]*3+[7]*3)],
  (25,8): [(3, [1,1,1,1,2,3,3,3,3,4,4,4,4,6,6,6,6]), (4, [1,1,2,3,3,4,5,5,7,7,8,8,10,10,12,12,14,14])], (13,4): [(3, [1,1,2,2,4,5,5,6,6])]}
def resilient(k, cols, f):
    for u in range(1, 1 << k):
        w = sum(bin(u & v).count('1') & 1 for v in cols)
        if w < f or (w == f if u & (u-1) else w > f+1): return False
    return True
def network(k, cols, f, places, public):
    """Shows per output, dealers per output, largest number of summands. A row of weight f takes the summand of the other parties, which holds the
    public number. A heavier row takes the public number as an addend on the places in 'public'."""
    assert resilient(k, cols, f)
    cnt = Counter(cols); tot = sum(node([c]*places) for v, c in cnt.items() if c > 1 and v & (v-1)); rows = []
    for s in range(k): rows.append({v for v in cnt if v >> s & 1 and v & (v-1)})
    nxt = 1 << k
    while True:
        C = Counter(p for r in rows for p in itertools.combinations(sorted(r), 2))
        if not C or max(C.values()) < 2: break
        (a, b), _ = max(C.items(), key=lambda kv: (kv[1], kv[0]))
        for r in rows:
            if a in r and b in r: r -= {a, b}; r.add(nxt)
        nxt += 1; tot += node([2]*places)
    top = 0
    for s, r in enumerate(rows):
        w = sum(c for v, c in cnt.items() if v >> s & 1); ops = len(r) + cnt.get(1 << s, 0)
        tot += node([ops + (1 if w == f or i in public else 0) for i in range(places)]); top = max(top, w + (w == f))
    return tot/k, len(cols)/k, top, k
# ---- engines for an honest majority among the M parties that prepare
class Eng:
    def __init__(s, N, f, T, mode='seeds', g=2, k=1, M=None, codes=True):
        s.N, s.f, s.T, s.mode, s.g, s.k, s.M, s.codes = N, f, T, mode, g, k, M or N, codes
        s.additive = mode == 'keys' and k > 1
        M = s.M; s.d = f+k-1; s.win = 2*s.d+1; assert s.win <= M; out = M-f
        if mode == 'seeds':
            s.keys = comb(M-1, f); s.show = 1 if k == 1 else 5/(3*k); s.mask = s.rnd = s.wit = s.qx = 0
        else:
            tg = max(M-s.d-g, 0)/(g-1); s.keys = comb(M-1, g-1); s.rnd = (5*tg + 2*k)/(3*k); s.wit = tg/k
            s.show = 1 if k == 1 else 5/(3*k)*(1 + (k-1)/(g-1)/out); s.mask = s.rnd/out; s.qx = max(M-f-g, 0)/(g-1)/out
            sp = M-s.d-2; per = max(comb(sp, g-2), 1); con = lambda n, o, d: sum(comb(n, o-i)*comb(d, i)*(n-o+i) for i in range(1, o+1))
            s.elt = (comb(M-2, g-2) + comb(M-1, g-1)/M)/per + ((con(M-2, g-2, sp) + con(M-1, g-1, sp+1+k)/M)/per + 30)*AES/2e10/5   # stream per dealt polynomial, products counted as stream
    def nets(s, places, public):
        return [network(1, [1]*s.f, s.f, places, public)] + ([network(k, c, s.f, places, public) for k, c in CODES.get((s.M, s.f), [])] if s.codes else [])
    def fixed(s, rows, leaves):                 # bytes per batch: folded check of the gates, link, echoes, ledger
        r = ceil(log(max(rows/s.k, 16), 16)); b = (31*r + 7)*E*(1 + 3*s.mask) + 64 + 4*32*(s.M-1) + 4*E + 1100 + 32*(s.M-1)
        if leaves: n = ceil(log2(leaves/s.M + 600)); b += ((n*(n-1) + 2*n + 1) + 2*ceil(log2(n)) + 6)*E*(1 + s.wit) + 9*66/8*(1 + s.wit) + s.M*8*E
        return b
    def ahead(s, form, b, r, K):
        """one attempt before the message: (pool of Shows, pool of dealings, cap on a party's dealings, bytes from each preparer, cut, Shows, seconds) for each network"""
        places = b+4; public = range(b-(r-4), b) if form == 'window' else range(b); out = []
        for sh, D, top, kx in s.nets(places, public):
            if s.k > 1: sh2 = sh + 4            # packed top bits are unpacked
            else: sh2 = sh
            if form == 'window':
                deal = D*23 if s.mode == 'seeds' else D*(places*s.rnd + (23-b)*s.wit); every = r + (0 if s.mode == 'seeds' else 23*(1 + s.qx))
                if s.additive: every = r + 23*((s.wit*s.k + (s.k-1)/(s.g-1))/(s.M-s.f) + 2 + D*(s.k-1)/s.M)/s.k    # a packed sum, then additive shares for all signers from streams
            else: deal = D*places*s.rnd; every = places
            tags = (2 if form == 'window' else 1)*E*s.T*(1 if s.additive else 1 + s.qx)
            each = (every + sh2*s.mask)*NW/8 + tags + s.fixed(K*NW*sh, K*NW*23*D if form == 'window' else 0)/K
            # a value known to a dealer takes all seeds at the dealer and the share (M-1-f)/(M-1) at each other party, so (M-f)/M in the mean
            st = NW*s.keys*(sh2*(1 if s.k == 1 else 5/3) + D*(places if form == 'smoothed' else 67)*(s.M-s.f)/s.M + 50)/AES if s.mode == 'seeds' else NW*s.elt*5/(3*s.k)*(sh2*s.M/(s.M-s.f) + D*(places + 14*(form == 'window')) + 28)/AES
            if form == 'window': st += 14e-9*K*NW*23*D/s.M*(9.5 + 4*(s.M-1))/K      # the link: products in GF(2^256)
            dn = (sh2*(s.show + s.mask) + (deal if s.mode == 'seeds' else deal/s.M + every) + (23 if form == 'window' else places))*NW/8 + (s.fixed(K*NW*sh, 0) + (s.M*17000 if form == 'window' else 0))/K
            out.append((sh2*s.show*NW/8, deal*NW/8, deal*NW/8/(D*kx), each, (top-1)*cell(b) + 2*top + 1, sh, st, kx, D, dn))
        return out
    def busiest(s, A, a, on_s, on_h):           # spread Shows and dealings so that the busiest party sends least
        sh, deal, cap, each = (A*x for x in a[:4]); H = s.M - s.T; pool = s.win*sh + deal
        if H <= 0: return each + on_s + pool/s.T, 0
        low, high = (max(s.win - s.T, 0)*sh + max(deal - s.T*cap, 0))/H, min(s.win/H, 1)*sh + min(cap, deal/H)      # no party is twice in a window or among the dealers of a group
        x = min(high, max(low, (pool + s.T*(on_s - on_h))/s.M)); return max(each + on_s + (pool - H*x)/s.T, each + on_h + x), each + on_h + x
def lowpass(lost): return (1 - lost/q)**NW
def window(e, m, ok=0.984, K=32, lean=True, ymk=600, reuse=False):
    """kB from the busiest party per signature, attempts, rounds after the message, and the choices. first: a whole batch with one signature, where each helper hands off K nonces"""
    best = None; T, f = e.T, e.f; snd = T if e.additive else min(f+1, T); sl = snd/T
    for b in range(13, 21):
        for r in (10, 11, 12, 13):
            o = 1/(ok*hints(sqrt(e.M*(ymk**2 + (q/2**r)**2/12))))
            for a in e.ahead('window', b, r, K):
                lost = 32*m + a[4]; p = 0.9999*lowpass(lost); A = o/p; forms = []
                full = 23*sl
                if e.mode == 'seeds' and T > f+1: full = min(23*(f+kp)/(kp*T) for kp in (1, 2, 3, 6) if f+kp <= T)
                forms.append((A*(full*192 + E*(T-1)), 2*A + o, 'whole'))
                if lean:
                    for j in range(4, 11):
                        band = min(1, (snd*2**(23-j) + lost)/q)
                        forms.append((A*sl*192*(j + band*(23-j)) + o*(sl*192*(1-band)*(23-j) + E*(T-1)), 3*A + 2*o, 'top %d' % j))
                low, rounds, how = min(forms)
                on_s = A*(768 + E*(T-1)) + low + o*Z; on_h = (o if reuse else A)*Z
                up, hp = e.busiest(A, a, on_s, on_h)
                if best is None or up < best['kB']*1e3:
                    best = dict(kB=up/1e3, helper=hp/1e3, A=A, rounds=rounds, b=b, r=r, how=how, code=a[7], shows=a[5], cut=a[4], after=on_s/1e3, secs=a[6]*A, ahead=e.busiest(1, a, 0, 0)[0]/1e3, first=e.busiest(K, a, on_s, K*Z)[0]/1e3, rel=o, down=(A*(a[9] + 800 + (4416 if how == 'whole' else 1900)) + (0 if how == 'whole' else o*4416))/1e3)
    return best
def window_blocks(e, m, blocks, ok=0.984, K=32):
    """the same with cores kept apart: psi' opens block by block, and the core of an unopened block serves again under a new dither (sketch)"""
    best = None; T, f = e.T, e.f; snd = T if e.additive else min(f+1, T); sl = snd/T; n1 = f+1
    for b in range(14, 21):
        for r in (11, 12):
            o = 1/(ok*hints(sqrt(e.M*(600**2 + (q/2**r)**2/12))))
            for a in e.ahead('window', b, r, K):
                lost = 32*m + a[4] + 2; p = 0.9999*lowpass(lost); A = o/p; fr = sum(p**(i/blocks) for i in range(blocks))/blocks
                top = (r-5) + node([n1+2, n1+1, n1+1, n1+1]) + (4 if e.k > 1 else 0); own = r*192 + E*T*(1 + e.qx); core_each = a[3] - own + (blocks-1)*E*T*(1 + e.qx)
                a2 = (fr*a[0] + top*e.show*192, fr*a[1] + n1*4*e.rnd*192, fr*a[2] + 4*e.rnd*192, fr*core_each + own + top*e.mask*192)
                full = 23*sl if not (e.mode == 'seeds' and T > f+1) else min(23*(f+kp)/(kp*T) for kp in (1, 2, 3, 6) if f+kp <= T and 6//blocks % kp == 0)
                j = 7; band = min(1, (snd*2**(23-j) + lost)/q)
                low, rounds = min((A*fr*full*192 + o*E*(T-1), A*(1 + fr*blocks) + 2*o), (A*fr*sl*192*(j + band*(23-j)) + o*(sl*192*(1-band)*(23-j) + E*(T-1)), A*(1 + 2*fr*blocks) + 2*o))
                up, hp = e.busiest(A, a2, A*(768 + E*(T-1)) + low + o*Z, o*Z)
                if best is None or up < best[0]*1e3: best = (up/1e3, rounds)
    return best
def coarse_eng(e, b, K=32):
    """one attempt of the smoothed rounding with its release: kB from the busiest party, from a helper, after the message; Shows; seconds of stream. batch: K attempts ahead, with the helpers' nonces"""
    T, f = e.T, e.f; sl = min(f+1, T)/T; on_s = 768 + E*(T-1) + Z; best = None
    for a in e.ahead('smoothed', b, 0, K):
        up, hp = e.busiest(1, a, on_s, Z)
        if best is None or up < best['kB']*1e3: best = dict(kB=up/1e3, helper=hp/1e3, after=on_s/1e3, batch=e.busiest(K, a, 0, K*Z)[0]/1e3, shows=a[5], secs=a[6], code=a[7], down=(a[9] + 800)/1e3, makers=e.M, noise=q/2**(b+4)*sqrt(e.M/12), rounds=2)
    return best
# ---- three parties on the dealt adder
TAG, PT, MAC, CD, CE = 26, 32, 32, 300, 200
adder = lambda b, nu, first: ((b+nu-1) + (1 if first == 2 else 4) + (b-first), (b-first) + nu)
def three_window(m, own=False, ok=0.984, lean=True, K=32):
    best = None
    for b in range(12, 18):
        for r in ((10, 11, 12) if own else (0,)):
            o = 1/(ok*hints(sqrt(3*(600**2 + ((q/2**r)**2/12 if own else 0))))); dw, ew = adder(b, 4, 2); lost = 32*m + 2*cell(b)
            for j, staged in [(j, False) for j in range(14, 19)] + ([(j, True) for j in range(3, 8)] if lean else []):
                p = 0.9999*lowpass(lost + (0 if staged else 2**(23-j) - 1)); A = o/p; band = (2**(23-j) + lost)/q; t = A*(2 if staged else 1) + o
                D = A*(192*(dw + r) + 2*PT + CD + 2*TAG + (2*KT + 1200)/K + (Z if own else 0)); Eq = A*(192*(ew + r) + CE + 80 + 1200/K) + MAC*t
                E1 = Eq + (A*band*NW*7/8 if staged else 0) + o*(4416 + TAG)
                E2 = Eq + A*192*j + (A*band*NW*(23-j)/8 if staged else 0) + o*(Z + TAG + 192*(23-j)*(1 - band*staged))
                if best is None or max(D, E1, E2) < best['kB']*1e3: best = dict(kB=max(D, E1, E2)/1e3, all=(D+E1+E2)/1e3, D=D/1e3, E1=E1/1e3, E2=E2/1e3, A=A, rounds=t, b=b, r=r, how=('top %d' if staged else 'filter %d') % j, cut=2*cell(b), rel=o)
    return best
def three_coarse(b, own=False, K=32):
    dw, ew = adder(b, 4, 2); n = b+4
    D = 192*(dw + own) + 2*PT + CD + 1200/K + own*Z; E1 = 192*(ew + own*n) + CE + 80 + 2*MAC + 1200/K; E2 = E1 + Z
    return dict(kB=max(D, E2)/1e3, all=(D+E1+E2)/1e3, D=D/1e3, E1=E1/1e3, E2=E2/1e3, makers=3, noise=q/2**n*sqrt(3/12), rounds=1.5)
# ---- all but one corrupt. Oblivious transfer: the packed adder of Nunatak on oblivious transfer, for w alone
RHO, HASH, RM = 128, 384, {15: 6, 17: 7, 21: 8}
def terms(g, b, top, root=True):
    if g == 1: return 0
    l, r = g//2, g - g//2
    return ((b-1) if root else (b+top-2))*g*(g-1) + (1 + (top-1 if root else 0))*l*r + terms(l, b, top, False) + terms(r, b, top, False)
depth = lambda g: 0 if g == 1 else 1 + depth(g - g//2)
_c = {}
def code(n, size):
    if (n, size) not in _c:
        best = None
        for tw in range(150, 6000, 5):
            e = ceil(n*(1 - 2**(-RHO/tw))); k = (n-e+2)//2 - tw - RHO
            if k > 0 and n+k <= size and 3*e < n-k-tw-RHO and (best is None or k > best[0]): best = (k, tw, e)
        _c[(n, size)] = best
    return _c[(n, size)]
merkle = lambda n, t: t*max(1, log2(n/t) + 1)*HASH
NS = [(15, n) for n in range(3000, 26000, 1000)] + [(17, n) for n in range(6000, 96000, 2000)]
def ot(T, b2, form, atts, silent=False, b=0, nonces=0, sigs=32, batches=8):
    """MB per signature at 'atts' roundings (and 'nonces' roundings of a nonce at precision b, for the control)"""
    best = None; o, base = (1.5, 3.12e6) if silent else (32, 1.92e6)
    for m, n in NS:
        if silent and m != 15: continue
        c = code(n, 2**m)
        if c is None: continue
        k, tw, e = c; t = tw + RHO; kb = RM[m]; width = kb*k; reps = ceil((RHO + log2(n))/m); cy, cr = NZ*nonces, NW*atts
        gy, gr = ceil(sigs*cy/width), ceil(sigs*cr/width); d = depth(T)
        x = (gy*terms(T, b, 3) + gr*terms(T, b2, 4))/T*n*(27*(o+3) if silent else m*(o+m)); ra = d*(gy*(b+2) + gr*(b2+3)); br = kb*(gy*(b+3) + gr*(b2+4))
        x += ra*n*m + (ra*(m+2) + br + RHO + (4 + 3*d)*reps)*tw*m + tw*HASH + merkle(n, tw) + RHO*(k+t)*m + reps*(k+t+n+d*n)*m + gr*width*(b2+4)
        if form != 'smoothed':
            x += (kb*(gy*(b+20) + gr*(b2+23)) + RHO*(ceil(log2(br+2)) + 1) + 24)*200*23 + merkle(8*(k+200), 200) + 35*(k+200)*23
            x += (T-1)*sigs*(cy*(17/5+1) + cr*(17/6+1.2))*23 + (T-1)*sigs*9*30*23 + sigs*(cy*23 + cr*27 + (NZ*12 if nonces else NZ*23) + (cy*3 + cr*4)*n/k*m/kb)
        else: x += (T-1)*sigs*cr*4*(o+1) + sigs*(cr*4 + NZ*23*atts + cr*4*n/k*m/kb)
        x += (T-1)*8*(base + 130e3)/batches
        if best is None or x < best: best = x
    return best/8e6/sigs
def ot_window(T, m, silent=False, ok=0.976):
    return min((ot(T, b, 'window', 1/(ok*lowpass(32*m + ceil((T-1)*(q/2**b + 4)) + 2)), silent), 1/(ok*lowpass(32*m + ceil((T-1)*(q/2**b + 4)) + 2)), b) for b in range(13 + int(log2(T-1)), 18 + int(log2(T-1))))
# ---- all but one corrupt, arithmetic modulo q, on silent squares
SQ = {3: (344, 3.83), 17: (866, 10.13)}   # silent squares in long batches: kB for the Gyre circuit's rounding, and bytes for a lane with its opening (silent_squares_costs.out, part 5)
squares = lambda T, form, b=0: SQ[T][0]/1e3 if form == 'window' else SQ[T][1]*NW*(2*b + 3)/1e6
SET = {'3 of 5': Eng(5,2,3), '4 of 7': Eng(7,3,4), '5 of 9': Eng(9,4,5), '7 of 13': Eng(13,6,7), '9 of 17': Eng(17,8,9),
  '13 of 25, seeds': Eng(25,12,13), '13 of 25, keys of 2': Eng(25,12,13,'keys',2), '13 of 25, keys of 3': Eng(25,12,13,'keys',3), '13 of 25, keys of 5': Eng(25,12,13,'keys',5), '13 of 25, keys of 7': Eng(25,12,13,'keys',7),
  '5 of 5, f 2': Eng(5,2,5), '7 of 7, f 3': Eng(7,3,7), '9 of 9, f 4': Eng(9,4,9), '13 of 13, f 6': Eng(13,6,13), '17 of 17, f 8': Eng(17,8,17), '25 of 25, f 12, seeds': Eng(25,12,25), '25 of 25, f 12, keys of 3': Eng(25,12,25,'keys',3),
  '5 of 7, f 2': Eng(7,2,5), '9 of 13, f 4': Eng(13,4,9), '9 of 13, f 4, packed 3': Eng(13,4,9,k=3),
  '17 of 25, f 8, keys of 2, packed 5': Eng(25,8,17,'keys',2,5), '17 of 25, f 8, keys of 3, packed 5': Eng(25,8,17,'keys',3,5), '17 of 25, f 8, seeds': Eng(25,8,17), '17 of 25, f 8, seeds, packed 5': Eng(25,8,17,k=5)}
def coarse(name, b):
    """one attempt of the smoothed rounding with its release. Names: those of SET, 'three', 'three, own', and ('ot' | 'silent' | 'squares', T), which give kB too"""
    if name == 'three': return three_coarse(b)
    if name == 'three, own': return three_coarse(b, True)
    if isinstance(name, tuple):
        k, T = name; x = ot(T, b, 'smoothed', 1.1, k == 'silent')/1.1 if k in ('ot', 'silent') else squares(T, 'smoothed', b) + 0.0065
        return dict(kB=x*1e3, makers=T, noise=q/2**(b+4)*sqrt(T/12), rounds=3)
    return coarse_eng(SET[name], b)
