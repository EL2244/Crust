"""The network and an honest coordinator for flurry_variants_inputs.py. A site is a pair of a process and a life."""
from itertools import combinations, permutations

from _flurry_variants_parties import *


class World:
    """A list with its pair keys, and the messages that any coordinator can send. It reads replies, and the keys of corrupt parties."""

    def __init__(w, net, f=b"", corrupt=(), counted=False, source=None):
        w.net, w.fb, w.f, w.C, w.counted, w.source, w.by, w.n, w.hs, w.link = net, f, read_form(f), set(corrupt), counted, source or {}, "lead", 0, {}, {}
        w.lst, pair = listed(net, f), {(i, j): net.rng.bytes(32) for i in ALL for j in ALL if i <= j}
        w.disk = {i: {w.lst.lid: {j: pair[min(i, j), max(i, j)] for j in ALL}} for i in ALL}
        w.P = {i: w.start(i) for i in ALL}

    def start(w, i, f=None): return Process(w.net, i, w.disk[i], w.fb if f is None else f, i in w.C, w.counted, w.source.get(i))
    def known(w, c, j): assert c in w.C; return w.disk[c][w.lst.lid][j]
    def name(w): w.n += 1; return w.n
    def numbers(w, x): return {} if on(w.net, "digest in the subkey") else dict(nums=bytes(x))
    def batch(w, i, p=None): n = w.name(); w.hs[n] = (p or w.P[i]).batch(by=w.by, lid=w.lst.lid, name=n); return n, w.hs[n]
    def offer(w, i, keep=1):
        n, got = w.batch(i)
        return got if not w.f.spot or not got else (w.P[i].show(by=w.by, name=n, hs=got, keep=keep) or {}).get("kept")

    def key(w, D=ALL, gated=0, offers=None, nums=None, told=None, between=lambda k: True):
        """Runs Open and Finish on one offer of each maker. Gives what the coordinator keeps, or None."""
        D, lst, salt, terms = b(*D), w.lst, w.net.rng.bytes(32), terms_of(gated)
        x = {i: (offers or {}).get(i) or w.offer(i) for i in D}
        if not all(x.values()): return None
        o, nums = {i: parts(lst, i, x[i]) for i in D}, [(nums or {}).get(i, 1) for i in D]
        k = R.Obj(D=D, F=b"".join(o[i].cm for i in D), terms=terms, gated=gated, row=F.row_of(D), x=x, o=o, nums=nums, leak=np.zeros(128), n=0)
        k.kid = F.key_id(lst, D, k.F, salt, terms)
        k.a = dict(zip(D, F.turn(k.kid, D)))
        total = R.pack(sum(R.X(k.a[i], F.below_q(o[i].body)) for i in D) % Q, 23)
        got = {i: w.P[i].open(by=w.by, cm=o[i].cm, request=F.enc(D) + k.F + salt + total + lst.lid + terms, **({"told": told[i]} if i in (told or {}) else {})) for i in D}
        if not all(got.values()): return None
        k.op, k.proof, ops = {i: got[i][0][:48] for i in D}, {i: got[i][1] for i in D}, b"".join(got[i][0][:48] for i in D)
        if not between(k): return None
        k.pk = F.public_key(lst, D, k.kid, k.F, ops, total)
        k.e = {i: R.pack((np.zeros((5, 256), np.int64) + sum(R.X(k.a[j], F.below_q(o[j].e[i])) for j in D if i in o[j].e)) % Q, 23) for i in D}
        k.done = {i: w.P[i].finish(by=w.by, life=o[i].cm, request=ops + F.to(i, D, [got[j][0][48:] for j in D]) + k.e[i], **w.numbers(nums)) for i in D}
        k.site, k.head = {i: (w.P[i], o[i].cm) for i in D}, F.enc(D) + k.kid + k.pk + terms
        return k if all(k.done.values()) else None

    def enter(w, k, i, p=None): p = p or w.start(i); return p, p.enter(by=w.by, request=k.head + k.F + k.e[i] + k.done[i][3309:] + w.net.rng.bytes(32), **w.numbers(k.nums))
    def give(w, site, i, inv, amt):
        site[0].approve("give", site[1], i, amt, inv)
        t = site[0].give(by=w.by, life=site[1], i=i, inv=inv, amt=amt)
        return [(site[0].i, amt, t)] if t else []
    def take(w, site, entries): return site[0].take(by=w.by, life=site[1], inv=site[1], entries=sorted(entries))

    def reveal(w, k, S, M=b"m", sites=None, cheap=True, made=None, texts=None, mu=None):
        """Commit and Reveal. Corrupt signers of a cheap session send only digests that open. Gives the session, whose ops are None if a Reveal failed."""
        S, salt, row, k.n = b(*S), w.net.rng.bytes(32), k.row, k.n + 1
        z = R.Obj(k=k, S=S, M=M, site={**k.site, **(sites or {})}, z={}, ops=None, op={}, made=dict(made or {}))
        ask = F.enc(S) + b"".join(z.site[i][1] for i in S) + u64(*[k.n] * len(S)) if k.gated else None
        z.lab, z.mu, fake = F.label(k.kid, ask) if ask else b"", mu or R.mu_of(R.H(k.pk, 64), b"", M), w.C & set(S) if cheap and not ask else ()
        for i in S:
            if i in fake: z.op[i] = w.net.rng.bytes(48); z.made[i] = R.padded("nonce", k.kid + b(i) + z.op[i], row.bw)[0] + bytes(192 * row.bw)
            elif i not in z.made: z.made[i] = z.site[i][0].commit(by=w.by, life=z.site[i][1], ask=ask)
        if not all(z.made.values()): return z
        z.cm, cms = {i: z.made[i][:64] for i in S}, b"".join(z.made[i][:64] for i in S)
        g = F.spin(k.kid, z.mu, S, cms, salt, z.lab)
        z.sent = (S, cms, salt, R.pack(sum(R.X(x, R.unpack(z.made[i][64:], row.bw)) for x, i in zip(g, S)) % (1 << row.bw), row.bw))
        z.request = F.enc(S) + b"".join(z.sent[1:])
        for i in set(S) - set(fake):
            p, life, text = *z.site[i], (texts or {}).get(i, M)
            p.approve("sign", life, text)
            z.op[i] = p.reveal(by=w.by, life=life, cm=z.cm[i], request=z.request, M=text, **({"mu": z.mu} if p.f.mu else {}))
        if all(z.op.values()): w.opened(z, F.xor(*z.op.values()) if ask else b"".join(z.op[i] for i in S))
        return z

    def opened(w, z, ops):
        try: g, z.ch = F.challenge_of(z.k.kid, z.mu, z.lab, *z.sent, ops, z.k.row)
        except R.Abort: return None
        z.ops, z.g, z.c, z.rq = ops, dict(zip(z.S, g)), z.ch[3], z.k.kid + z.mu + z.lab + z.request
        z.bd, z.cd, z.w = bound(w.net, w.f, z.k.row.bw, z.rq, z.ch[2], z.c), G("content", z.rq).read(64), weight(z.c)
    def ask(w, z, i, what, site=None, by=None, **more): p, life = site or z.site[i]; return getattr(p, what)(by=by or w.by, life=life, cm=z.cm[i], **more)
    def answer(w, z, *who, ops=None):
        """The judge of counts adds the weight of c over k once all k honest responses have left."""
        for i in who or set(z.S) - w.C:
            if (r := w.ask(z, i, "answer", ops=ops or z.ops)) and i not in z.z:
                z.z[i] = F.below_q(r)
                if i not in w.C and (H := set(z.S) - w.C) <= set(z.z): z.k.leak += z.w / len(H)
        return all(i in z.z for i in who or set(z.S) - w.C)
    def combine(w, z, total=None):
        sig = R.Combine([R.centre(sum(z.z.values()) if total is None else total, Q)], z.k.pk, z.ch, b"", None) if set(z.z) == set(z.S) else None
        return bool(sig) and stock(z.k.pk, z.M, sig)
    def sign(w, k, S, M=b"m", **more): z = w.reveal(k, S, M, cheap=False, **more); return bool(z.ops) and w.answer(z, *S) and w.combine(z)
    def signs(w, k, S): return any(w.sign(k, S) for _ in range(2))

    # ---- what corrupt places give the adversary ----
    def cell(w, k, c, dealer, to):
        cm = k.o[dealer].cm
        key = subkey(w.net, w.known(c, dealer + to - c), w.lst.lid, dealer, to, cm, k.nums[k.D.index(dealer)]) if w.f.spot else w.known(c, dealer + to - c)
        return key, cell(w.f, key, w.lst.lid, dealer, to, cm)
    def share(w, k, c): return sum(R.X(k.a[j], w.cell(k, c, j, c)[1] + (F.below_q(k.o[j].e[c]) if c in k.o[j].e else 0)) for j in k.D) % Q
    def mask(w, z, i, c, l=0):
        if not w.f.names: return F.mask_sign(i, c) * F.polys(G("mask", w.known(c, i) + z.k.kid + z.bd + F.both(i, c)), R.L)
        lo, hi = sorted((i, c))
        x = bits(w.cell(z.k, c, lo, hi)[0], w.lst.lid, lo, hi, z.k.o[lo].cm)
        return F.mask_sign(i, c) * (times(wide(w.net, z.k.kid, z.bd, l), x[7:]) + noise(w.net, w.known(c, i), z.bd, l, i, c))
    def strip(w, z, i, v, l=0): return (v - sum(w.mask(z, i, c, l) for c in w.C & set(z.S))) % Q
    def whole(w, k, i, share):  # the key from one honest share and T - 1 corrupt ones
        S = sorted(w.C | {i})
        return forge(w.net, k.pk, k.D, sum(scaled(lag(S, j), share if j == i else w.share(k, j)) for j in S) % Q)
    def pieces(w, k, known):  # the key from the pieces of all makers; corrupt ones follow from their own points
        own = lambda c: sum(scaled(lag(S := [c, c % N + 1, min(k.o[c].e)], j), w.cell(k, c, c, j)[1] + (F.below_q(k.o[c].e[j]) if j in k.o[c].e else 0)) for j in [c, c % N + 1, min(k.o[c].e)])
        return forge(w.net, k.pk, k.D, sum(R.X(k.a[j], known[j] if j in known else own(j)) for j in k.D) % Q)


def certified(net, f, k, vouchers):
    lst = listed(net, f)
    every = read_form(f).names and on(net, "vouches of all makers")
    return rising(vouchers) and set(vouchers) <= set(k.D) and len(vouchers) >= (len(k.D) if every else T) and all(R.MLDSA_Verify(lst.key[j], F.statement(lst, k.D, k.kid, k.pk, k.terms), k.done[j][:3309], F.VOUCH) for j in vouchers)


class Lead(Party):
    """An honest coordinator. Its coins are secret, unless a rule on them is dropped, and then tell(i, value) hands them to a party ahead."""

    def __init__(s, w, tell=lambda i, v: None):
        super().__init__(w.net, "lead")
        s.w, s.named, s.tell, s.copy, s.shown, s.kept, s.num = w, [], tell, {}, {}, {}, {}
    def hear(s, j, what, due, **m):  # where a play holds the link of party j, it puts the passing reply there, unless replies are authentic
        return due if j in s.w.link and not s.keeps("authentic replies") else getattr(s.w.P[j], what)(**m)
    def coin(s, n): return int(s.net.rng.integers(n))

    def vet(s, i):
        """Batch, pick, Show and check. Gives the kept offer, or None."""
        w, kappa, early = s.w, s.w.f.kappa, None
        if not s.keeps("pick after the hashes"): s.tell(i, early := 1 + s.coin(kappa))
        name, hs = w.batch(i)
        if not w.f.spot or not hs: return hs
        if s.keeps("kappa hashes") and len(hs) != kappa: return s.named.append(i)
        count, at = kappa if s.keeps("kappa from the form") else len(hs), lambda m: hs[m - 1] if m <= len(hs) else None  # a missing hash fails the check
        for _ in range(1 if s.keeps("one pick") else 40):
            n = early or (1 + s.coin(count) if s.keeps("uniform pick") else 1)
            if got := w.P[i].show(by=w.by, name=name, hs=hs, keep=n): break
        else: return None if s.keeps("silence names nobody") else s.named.append(i)
        try: [F.below_q(v) for o in [parts(w.lst, i, got["kept"])] for v in [o.body, *o.e.values(), *o.com.values()]]
        except R.Abort: return s.named.append(i)
        ok = len(got["kept"]) == 4480 + 3680 * (N - T + 1) + 1472 * N * w.f.names and sorted(got["shown"]) == [m for m in range(1, count + 1) if m != n] and (not s.keeps("hash of the kept offer") or offer_hash(s.net, w.lst.lid, i, got["kept"]) == at(n))
        again = {m: (o := piece(w.lst, i, seed), dict(zip(ALL, keys))) for m, (seed, keys) in got["shown"].items()}
        if s.keeps("shown offers are formed again"): ok = ok and all(offer_hash(s.net, w.lst.lid, i, dealt(w.f, w.lst, i, o, keys)) == at(m) for m, (o, keys) in again.items())
        s.shown[i], s.num[i] = again, n
        return got["kept"] if ok else s.named.append(i)

    def key(s, D=ALL, gated=0):
        w, lid = s.w, s.w.lst.lid
        x = {i: o for i in D if (o := s.vet(i))}
        bad = set()
        for i, j in permutations(sorted(x), 2):
            cms = [o.cm for o, _ in s.shown.get(i, {}).values()]
            if w.f.spot and s.keeps("each maker has attested"):
                due = attested(lid, i, j, cms, [keys[j] for _, keys in s.shown[i].values()])
                if (got := s.hear(j, "attest", due, lid=lid, dealer=i, cms=cms, **w.numbers(s.shown[i]))) != due:
                    bad.add((i, j))
                    if got: s.named.append((i, j) if s.keeps("a failed Attest names the pair") else i)
            if w.f.names and s.keeps("each pair matches"):
                due = matched(lid, i, j, x[i][:64], parts(w.lst, i, x[i]).com[j])
                if s.hear(j, "match", due, lid=lid, dealer=i, cm=x[i][:64]) != due:
                    bad.add((i, j))
                    if not s.keeps("a failed Match names nobody"): s.named.append(j)
        if not s.keeps("a failure bars only its pair"): x = {i: o for i, o in x.items() if not any(i in p for p in bad)}
        free = next((S for n in range(len(x), T - 1, -1) for S in combinations(sorted(x), n) if not bad & set(permutations(S, 2))), ())
        x = {i: x[i] for i in free}
        def proved(k):
            bad = [i for i in k.D if w.f.names and s.keeps("proofs at Open") and not verify(s.net, k.proof[i], (k.kid, k.D, i, x[i], k.op[i]))]
            s.named += bad
            return not bad
        k = len(x) >= T and w.key(sorted(x), gated, x, s.num, between=proved)
        first = lambda nu: np.full(1, F.start(COUNT[w.f.rows], nu)) if w.f.counted else np.full(128, F.start(BUDGET[w.f.rows] - P * w.f.cancel, nu))
        if k: s.copy |= {life: first(F.nu(k.D, w.lst)) for _, life in k.site.values()}
        return k or None

    def token(s, k, i):
        """With identifiable abort each token is audited with chance 1/2, and another one is asked for."""
        p, life = k.site[i]
        while True:
            pick = s.coin(2) if s.keeps("audit after the digest") else s.tell(i, v := s.coin(2)) or v
            made = p.commit(by=s.w.by, life=life, ask=None)
            if not pick or not made: return made
            seed = p.audit(by=s.w.by, life=life, cm=made[:64])
            if not seed: return None if s.keeps("an empty Audit names nobody") else s.named.append(i)
            if s.keeps("audited seed is tested") and b"".join(nonce(k.row, k.kid, i, seed)[3:]) != made: return s.named.append(i)

    def begin(s, k, S, M=b"m", **more):
        w, nu = s.w, len(S) - T + 1
        res = -(-ONE // nu ** 2) if w.f.counted else F.reserve(nu)
        if any((s.copy[k.site[i][1]] < res).any() for i in S): return None
        made = {i: s.token(k, i) for i in S} if w.f.names else {}
        if not all(made.values()): return None
        for i in S: s.copy[k.site[i][1]] -= res
        z = w.reveal(k, S, M, cheap=False, made=made, **more)
        z.res, z.paid = res, set()
        return z
    def end(s, z, lost=()):
        w, k, e = s.w, z.k, R.Charge(z.c)
        for i in z.S:
            if i not in lost: w.answer(z, i)
            if not w.f.counted: s.credit(z, i, True, F.charge(e, F.nu(z.S, w.lst)) * (e.max() <= P << 32))  # on the challenge, as in the base
        if w.combine(z) or not w.f.names or set(z.z) != set(z.S): return w.combine(z)
        for i in z.S:
            first = [w.ask(z, i, "copies", l=l) for l in (1, 2)]
            if got := w.ask(z, i, "prove"):
                zs = [R.pack(z.z[i], 23)] * s.keeps("statement holds the first reply") or got["zs"][:1]
                if s.keeps("statement holds the first copies"): got["zs"][1:3] = [x or y for x, y in zip(first, got["zs"][1:3])]
                st = (k.kid, k.D, k.F, k.e[i], i, z.S, z.bd, z.c.astype(np.int8).tobytes(), z.g[i], z.made[i], z.op[i], zs + got["zs"][1:],
                      {j: k.o[j].com[i] for j in k.D}, {j: k.o[min(i, j)].com[max(i, j)] for j in z.S if j != i})
                if s.keeps("proofs of responses") and not verify(s.net, got["proof"], st): s.named.append(i)
        return False
    def sign(s, k, S, M=b"m"): z = s.begin(k, S, M); return z and bool(z.ops) and s.end(z)
    def credit(s, z, i, reply, less=0):
        if (reply or not s.keeps("credit on the reply")) and not (i in z.paid and s.keeps("one credit for a token")):
            z.paid.add(i)
            s.copy[(z if s.keeps("no credit across an Enter") else z.k).site[i][1]] += z.res - less
    def cancel(s, z, lost=()):
        w = s.w
        if not z.k.gated: return all([s.credit(z, i, r := i not in lost and w.ask(z, i, "cancel")) or r for i in z.S])
        tags = {i: w.ask(z, i, "drop") for i in z.S if i not in lost}
        return all([s.credit(z, i, r := w.ask(z, i, "refund", tags=[(j, tags[j][i]) for j in sorted(tags) if j != i])) or r for i in tags])
    def slow(s, z):
        tags = {i: s.w.ask(z, i, "slow") for i in z.S}
        return b"".join(s.w.ask(z, i, "slow", tags={j: tags[j][i] for j in z.S if j != i}) for i in z.S) == z.ops
    def refill(s, k, i, givers, amt, false=(), lost=False):
        """Enter, gifts and Take. With the second option the reply says which gifts were kept. Entries of false givers hold the tag that these sent."""
        w, site = s.w, s.w.enter(k, i)
        got = [(j, amt, bytes(32)) if j in false else w.give(k.site[j], i, site[1], amt)[0] for j in givers]
        for j in givers: s.copy[k.site[j][1]] -= amt
        kept = None if lost else w.take(site, got)
        empty, kept = kept is None and s.keeps("an empty Take names nobody"), kept or []
        if w.f.givers and s.keeps("reply among the givers") and not (rising(kept) and set(kept) <= set(givers)): kept = s.named.append(i) or []
        elif w.f.givers and not empty: s.named += [(j, i) if s.keeps("a missing giver names the pair") else j for j in givers if j not in kept]
        counted = kept if w.f.givers and s.keeps("credit by the reply") else givers
        s.copy[site[1]], k.site[i] = s.copy[k.site[givers[0]][1]] * 0 + amt * ((i in counted) + max(0, len([j for j in counted if j != i]) - T + 1)), site
        return site
