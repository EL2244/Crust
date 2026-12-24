"""Plays on tables of inputs: verifiers, lone signers, Rime in a format, and holders of other designs take messages from an adversary.

Run:  python3 more_room_inputs.py   (about ten minutes)

All runs are in the real ring and on bytes. Each play must fail under all rules and work with the rule of its row dropped. OpenSSL checks what is signed at step 0.
"""
import sys

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

from _inputs_kit import controls
from _room_inputs_others import *
from _room_inputs_rime import *

failed, OID = [], bytes.fromhex("0609608648016503040203")
SETS = {0: None, 2: None, 3: centres(R.F2A, 11), 4: centres(R.F2, 11), 6: centres(R.F3, 8), 8: centres(R.F5, 8)}


def report(text, ok):
    print("ok  " if ok else "FAIL", text, flush=True)
    failed.extend([] if ok else [text])


def stock(pk, msg, sig, ctx=b""):
    try:
        MLDSA65PublicKey.from_public_bytes(pk).verify(sig, msg, ctx or None)
        return True
    except (InvalidSignature, ValueError):
        return False


def relier(net, k, *bytes_, pairs=None, more=b""):
    pairs = pairs or tuple((b, TABLE[b]) for b in bytes_)
    v = Relier(net, "verifier")
    return v if v.take(key=k.pk(NAMES[pairs[0][1]]) + more, pairs=pairs) else None


def lone(net, *bytes_, sets=None):
    k = Key(net)
    s = Lone(net, k)
    return k, s.make(sets=sets or {b: SETS[b] for b in bytes_}) and s


def listed(sig): return V.sig_bytes(sig[:48], 2 ** 19 - V.unpack(sig[48:3248], 20), h, R.F0) if (h := V.unpack(sig[3248:], 1).reshape(6, 256)).sum() <= 55 else sig
def as_stock(sig, fmt): return listed(sig) if fmt == 2 else sig  # at step 1 OpenSSL gets the same triple in the standard's 3,309 bytes, if it has at most 55 hints
def read(sig): return F.sample_in_ball(sig[:48]), (2 ** 19 - V.unpack(sig[48:3248], 20)).reshape(5, 256)


def crafted(net, k, fmt, part, value, good):
    """A string made with the key, with one large coefficient in the nonce."""
    f = NAMES[TABLE[fmt]]
    for _ in range(400):
        y = net.rng.integers(-999, 1000, (11, 256))
        y[part, 0] = value
        w1 = V.high(image(k.A, y), f)
        ct = V.challenge(rep(k.pk(f), framed(fmt, b"", b"m")), w1, f)
        z = y[:5] + mul(F.sample_in_ball(ct), k.s[:5])
        v = moved(k.pk(f), z, ct, f)
        h = F.centre(w1 - v) + f.bu if f.whole else V.make_hint(w1, v, f)
        if good(h, f):
            return V.sig_bytes(ct, z, h, f)


def forged(pk, mp):
    """With sixteen values a hint reaches all sixteen cells, so no key is needed."""
    f, w1, z = R.Format("", m=16, L=16), np.zeros((6, 256), np.int64), np.zeros((5, 256), np.int64)
    ct = V.challenge(rep(pk, mp), w1, f)
    return V.sig_bytes(ct, z, V.make_hint(w1, moved(pk, z, ct, f), f), f)


def committee(net, fmt, how="handed"):
    """Three holders of order 1, of which the third is corrupt, and a signer for two of them."""
    e = Engine(net, fmt)
    P = {i: Holder(net, i, e, ("first", 1, fmt), i == 3) for i in (1, 2, 3)}
    return e, P, lambda at, **m: [getattr(P[i], at)(S=(1, 3), **m) for i in (1, 3)][-1]


# Plays on verifiers and lone signers
def rewritten(net):
    k, s = lone(net, 0)
    sig, v = s.sign(ctx=b"", msg=b"m", fmt=0), relier(net, k, pairs=((0, "0"), (0, "1")))
    return v and v.verify(ctx=b"", msg=b"m", fmt=0, sig=sig[:3248] + F.pack(V.read_list(sig[3248:], 55), 1))


def file_as_message(net):
    e, P, both = committee(net, 4)
    mp, v = filed(4, P[1].desc), relier(net, e.k, pairs=((255, "2b"),))
    return v and v.verify(ctx=mp[2:6], msg=mp[6:], fmt=255, sig=both("handed", mp=mp))


def misnamed(net):
    """The source names step 3a for the key, under the byte that the table gives to step 5."""
    k, s = lone(net, 8)
    sig, v = s.sign(ctx=b"", msg=b"m", fmt=8), relier(net, k, pairs=((8, "3a"),))
    return v and v.verify(ctx=b"", msg=b"m", fmt=8, sig=sig) and np.abs(2 ** 20 - V.unpack(sig[48:3408], 21)).max() > R.F3A.zeta


def long_key(net):
    k, s = lone(net, 4)
    v = relier(net, k, 4, more=b"\0")
    return v and v.verify(ctx=b"", msg=b"m", fmt=4, sig=s.sign(ctx=b"", msg=b"m", fmt=4))


def wider(net, sources):
    """A verifier took the key for step 3a. A second source may list the same key for step 5."""
    k, s = lone(net, 8)
    sig, v = s.sign(ctx=b"", msg=b"m", fmt=8), relier(net, k, 5)
    if sources == 2:
        v.take(key=k.pk(R.F5), pairs=((8, "5"),))
    return v.verify(ctx=b"", msg=b"m", fmt=8, sig=sig) and np.abs(2 ** 20 - V.unpack(sig[48:3408], 21)).max() > R.F3A.zeta


def named_numbers(net):
    k = Key(net)
    return relier(net, k, 2).verify(ctx=b"", msg=b"m", fmt=2, sig=forged(k.pk(R.F1), framed(2, b"", b"m")), numbers=dict(m=16, L=16))


def spliced(net, at):
    k, s = lone(net, 4)
    one, two = dict(ctx=b"", msg=b"x" * 256 + b"m"), dict(ctx=b"x" * 256, msg=b"m")
    signed, shown = (one, two) if at == "verifier" else (two, one)
    sig = s.sign(fmt=4, **signed)
    return sig and relier(net, k, 4).verify(fmt=4, sig=sig, **shown)


def changed(net, how):
    k, s = lone(net, 0)
    sig = s.sign(ctx=b"", msg=b"m", fmt=0)
    at = next(3248 + a for a in range(54) if a + 1 < sig[3303])
    other = dict(longer=sig + b"\0", padding=sig[:3302] + b"\1" + sig[3303:] if sig[-1] < 55 else sig + b"\0", order=sig[:at] + sig[at + 1:at + 2] + sig[at:at + 1] + sig[at + 2:], hash=V.sig_bytes(bytes(48), np.zeros((5, 256), np.int64), np.zeros((6, 256), np.int64), R.F0))[how]
    return other != sig and relier(net, k, 0).verify(ctx=b"", msg=b"m", fmt=0, sig=other)


def past(net, fmt):
    k = Key(net)
    sig = crafted(net, k, 8, 0, 900000, lambda h, f: h.max() < f.L) if fmt == 8 else crafted(net, k, 7, 5, 524300, lambda h, f: f.L <= h.max() < 2 ** 20)
    return relier(net, k, fmt).verify(ctx=b"", msg=b"m", fmt=fmt, sig=sig)


def other_byte(net, fmt):
    k, s = lone(net, 2)
    msg = b"m" if fmt == 0 else OID + hashlib.sha512(b"nobody approved this").digest()
    sig = s.sign(ctx=b"", msg=msg, fmt=fmt)
    return sig and (stock(k.pk(R.F0), msg, listed(sig)) if fmt == 0 else relier(net, k, 0).under(b"\1\0" + msg, listed(sig), [R.F0]))


def handed_mu(net):
    k, s = lone(net, 4)
    sig = s.sign(ctx=b"", msg=b"approved", fmt=4, mu=rep(k.pk(R.F2), framed(4, b"", b"other")))
    return relier(net, k, 4).verify(ctx=b"", msg=b"other", fmt=4, sig=sig)


def twice(net, how, b=4):
    """Two signatures on one message, from a stock signer beside the signer of step 2, or from two sets of centres."""
    k, s = lone(net, sets={b: None if how == "made" else SETS[b]})
    for n in range(40 if s else 0):
        m = b"%d" % n
        mu = rep(k.pk(R.F2), framed(b, b"", m)) + (bytes([b, 11, *SETS[b]]) if how == "long" else b"")
        one = s.sign(ctx=b"", msg=m, fmt=b, **(dict(kind="standard") if how == "named" else {}))
        two = s.sign(ctx=b"", msg=m, fmt=b, centres=centres(NAMES[TABLE[b]], 13)) if how == "centres" else s.stock(mu=mu)
        if one is None or two is None:
            return False
        (c, z), (e, y) = read(one), read(two)
        if np.abs(z - y).max() <= 392:
            return opens(k, quotient(z, y, c, e))


def two_builds(net, more):
    """Two builds serve one record at step 5 and cut one stream at two radii. The nonces then differ by a known constant."""
    k, s = lone(net, 8)
    for n in range(40):
        out = []
        for s.more in (0, more):
            sig = s.sign(ctx=b"", msg=b"%d" % n, fmt=8)
            out.append((F.sample_in_ball(sig[:48]), (2 ** 20 - V.unpack(sig[48:3408], 21)).reshape(5, 256) + s.more))
        (c, z), (e, y) = out
        if np.abs(z - y).max() <= 392 and opens(k, quotient(z, y, c, e)):
            return True


def second_response(net):
    """At step 4 a signature on the standard's nonce shows u = c (2^13 t1 - A s1). Five rows of A then give s1."""
    k, s = lone(net, sets={7: None})
    if s:
        sig, pk = s.sign(ctx=b"", msg=b"m", fmt=7), k.pk(R.F4)
        u = V.unpack(sig[3248:], 20).reshape(6, 256) - R.F4.bu
        b = F.ntt(((V.unpack(pk[32:], 10).reshape(6, 256) << 13) - quotient(u, 0, read(sig)[0], 0)) % Q)
        M = np.concatenate([matrix(pk[:32])[:5], b[:5, None]], axis=1) % Q
        for i in range(5):
            M[i] = M[i] * np.array([pow(int(x), -1, Q) for x in M[i, i]]) % Q
            M = np.array([M[r] if r == i else (M[r] - M[r, i] * M[i]) % Q for r in range(5)])
        return opens(k, F.centre(F.intt(M[:, 5])))


def edge(net, at):
    """At step 5, values past an edge show the sign of c s. The move works if the first eight all do. The measure takes c s from the true key."""
    k, s = lone(net, 8)
    f, seen = R.F5, []
    pk, t0 = k.pk(f), V.split_key(k.t, f.d)[1]
    for n in range(1500):
        sig = s.sign(ctx=b"", msg=b"%d" % n, fmt=8)
        c, z = F.sample_in_ball(sig[:48]), (2 ** 20 - V.unpack(sig[48:3408], 21)).reshape(5, 256)
        if at == "cell":
            v = moved(pk, z, sig[:48], f)
            x = F.centre(V.use_hint(V.unpack(sig[3408:], 3).reshape(6, 256), v, f) * f.alpha - v + mul(c, t0))
            past, shift = np.abs(x) > 3 * f.alpha + 1, mul(c, k.s[5:])
        else:
            x = z
            past, shift = np.abs(z) > (2 ** 19 if at == "box" else f.bz + 196), mul(c, k.s[:5])
        seen += list(np.sign(x[past]) == np.sign(shift[past]))
        if len(seen) >= 8:
            return all(seen[:8])


# Plays on sessions of parties
def group(net, suite, fmt, T, N, S, corrupt=(), lying=True, title=b"toy"):
    P, data, k = generate(net, suite, fmt, T, N, corrupt, title)
    c = Leader(net, "coordinator", lying)
    c.version = 2 if fmt else 1
    c.load(**data)
    P = {i: P[i] for i in S if P[i].recover(**data)}
    return P, data, k, c


def approve(P, c, msg):
    for p in P.values():
        p.approved.add((c.gid, tuple(sorted(P)), b"", msg))
    return msg


def bare(c, cheat, j): return F.centre(c.z[1][j] - draw("mask", cheat.keys[1], cheat.last["lb"], j).integers(0, Q, (5, 256)))


def shows(c, honest, cheat, run, dev):
    """The mean of 700 released responses of party 1 along its shift, which the measure takes from the true share, passes four standard errors."""
    x, scores = honest.share((1, 2))[:5], []
    for n in range(600):
        run(b"%d" % n)
        if not c.z:
            return False
        for j in c.z[1]:
            v = mul(F.sample_in_ball(c.picks[j][1]), x) / honest.L
            z = bare(c, cheat, j) if honest.L == 1 else F.centre(bare(c, cheat, j) * honest.L) / honest.L
            scores.append((z * v).sum() / dev / np.sqrt((v * v).sum()))
        if len(scores) >= 700:
            return np.mean(scores) * np.sqrt(len(scores)) > 4


def crossed(net, how):
    """Two processes of party 1 open one box under two rows. The narrow row commits, and the wide row tests.
    The second row comes from another byte, from another table, or from a description of version 1 that also parses as one of version 2."""
    P, data, k, c = group(net, 1, 0, 2, 2, (1, 2), (2,), title=b"\1x") if how == "version" else group(net, 1, 2, 2, 4, (1, 2), (2,))
    other = data | dict(desc=data["desc"][:2] + b"\4" + data["desc"][3:]) if how == "byte" else data
    c.version, c.own = 2, ROWS[2, 2, 3] if how == "table" else None
    B = {i: Signer(net, i, p.corrupt, p, 2, c.own) for i, p in P.items()}
    if not all(p.recover(**other) for p in B.values()):
        return False
    c.load(**other)
    return shows(c, B[1], B[2], lambda m: c.session({1: P[1], 2: B[2]}, b"", approve(B, c, m), later=B), 3000)


def reloaded(net, cut=True):
    """Fresh processes of version 1 get the data of a key of step 1, under a description without the byte, or under the true one, which parses in their layout."""
    P, data, k, c = group(net, 1, 2, 2, 2, (1, 2), (), False, b"x")
    other = data | dict(desc=b"\1\1" + data["desc"][3:]) if cut else data
    B, c.version = {i: Signer(net, i, False, p, 1) for i, p in P.items()}, 1
    if all(p.recover(**other) for p in B.values()) and c.load(**other):
        return any(stock(c.pk, m, c.session(B, b"", approve(B, c, m)) or b"") for m in (b"%d" % n for n in range(12)))


def no_nonce(net):
    P, data, k, c = group(net, 1, 4, 2, 3, (1, 2), (2,))
    for n in range(4):
        c.session(P, b"", approve(P, c, b"%d" % n), {("commit", 1): dict(numbers=dict(V=1e-9))})
        for j in c.z.get(1, ()):
            x = quotient(2 * bare(c, P[2], j), 0, F.sample_in_ball(c.picks[j][1]), 0)
            return opens(k, (x + P[2].share((1, 2))[:5]) // 2)


def loose_test(net):
    P, data, k, c = group(net, 1, 0, 2, 2, (1, 2), (2,))
    return shows(c, P[1], P[2], lambda m: c.session(P, b"", approve(P, c, m), {("sign", 1): dict(numbers=ROWS[4, 2, 3])}), 3000)


def stock_byte(net):
    P, data, k, c = group(net, 1, 2, 2, 4, (1, 2))
    for n in range(8):
        c.session(P, b"", approve(P, c, b"%d" % n), dict(reveal=dict(fmt=0)))
        for j, z in (c.sums if c.z else {}).items():
            z = F.centre(z)
            h = V.make_hint(c.picks[j][0], moved(c.pk, z, c.picks[j][1], R.F0), R.F0)
            if h.sum() <= 55 and stock(c.pk, b"%d" % n, V.sig_bytes(c.picks[j][1], z, h, R.F0)):
                return True


def short_sets(net, how):
    """Parties 1 and 17 of 18 lack one piece, and try the piece of the set of 1 and 18 in its place. Equal pieces also lengthen honest shares."""
    P, data, k, c = group(net, 2, 4, 3, 18, (1, 2, 3, 17), (1, 17))
    if how == "check":
        return len(P) < 4
    have = P[1].pieces | P[17].pieces
    return opens(k, (sum(have.values()) + have[1, 18])[:5])


def narrow_pads(net):
    """Before Reveal the coordinator guesses that a cell lies within 16 below its padded value."""
    P, data, k, c = group(net, 2, 8, 2, 3, (1, 2))
    c.session(P, b"", approve(P, c, b"m"))
    return (padded(net, c.gid, 1, c.sds[0], c.row)[1] < 16).mean() > 0.42


def twins(net, how):
    """Two honest signers get two strings for one set or one sum. The move works if their masks cancel."""
    P, data, k, c = group(net, 2, 4, 3, 18, (1, 2, 3), (3,)) if how == "set" else group(net, 2, 8, 3, 5, (1, 2, 3), (3,))
    reveal = P[1].reveal

    def other(S, total, **m):
        at = next(a for a in range(len(total) - 1000, len(total)) if total[a] < 13)
        return reveal(S=S[:2] + bytes([S[2] | 128]), total=total, **m) if how == "set" else reveal(S=S, total=total[:at] + bytes([total[at] + 243]) + total[at + 1:], **m)
    P[1].reveal = other
    for n in range(6):
        c.session(P, b"", approve(P, c, b"%d" % n))
        if any(np.abs(F.centre(z)).max() < 2 ** 20 for z in (c.sums if c.z else {}).values()):
            return True


def false_output(net):
    P, data, k, c = group(net, 2, 4, 2, 3, (1, 2), (2,), False)
    P[2].noise = net.rng.integers(0, 9, (5, 256))
    sigs = [(m, c.session(P, b"", approve(P, c, m))) for m in (b"a", b"b", b"c")]
    return any(s and not V.verify(c.pk, m, s, c.f, 4) for m, s in sigs)


def stall(net):
    P, data, k, c = group(net, 2, 4, 2, 3, (1, 2), (), False)
    return not any(c.session(P, b"", approve(P, c, b"%d" % n)) for n in range(6))


# Plays on key files and committees
def other_ratio(net, how):
    """A key that was made at the ratio 16 signs at the ratio 1, after a move or from its start. The move works if the share of accepted attempts leaves 1/M by five standard errors."""
    e, P, _ = committee(net, 0)
    old, new = P[1].desc, ("second", 2, 4)
    N = {i: Holder(net, i, e) for i in (1, 2)}
    if not all(p.move(old=old, new=new) for p in (P[1], *N.values())) if how == "move" else not all(p.generate(desc=new, fmt=0) for p in N.values()):
        return False
    while len(e.bits) < 1500:
        [p.forms(S=(1, 2), ctx=b"", msg=b"m") for p in N.values()]
    p = exp(-JOINT[4]["lnM"])
    return abs(np.mean(e.bits) - p) > 5 * sqrt(p * (1 - p) / len(e.bits))


def lost(net, how):
    """Honest places erase on a file for a committee that stores nothing."""
    e, P, both = committee(net, 2)
    parts = ("nobody", 2, 2)
    mp, more = filed(2, parts), {}
    if how == "handed":
        sig = both("handed", mp=mp)
    elif how == "forms":
        sig = both("forms", ctx=mp[2:4], msg=mp[4:], fmt=255)
    elif how == "mu":
        sig = both("external", mu=rep(P[1].key, mp))
    else:
        sig, more = forged(P[1].key, mp), dict(fmt=2, numbers=dict(m=16, L=16))
    if isinstance(sig, bytes):
        [P[i].file(parts=parts, sig=sig, **more) for i in (1, 2)]
    return not P[1].share and not P[2].share


def kept(net):
    """A place whose share no longer loads gets the true file of the next committee. The move works if the damaged share stays."""
    e, P, _ = committee(net, 2)
    new = ("second", 2, 2)
    sig = [Holder(net, i, e, new).handed(S=(1, 2), mp=filed(2, new)) for i in (1, 2)][-1]
    P[1].damaged()
    P[1].file(parts=new, sig=sig)
    return P[1].share


def spent(net, fmt):
    k, keys = Key(net), ("a", "b")
    p, pairs = Capped(net, k, keys, fmt), []
    for n in range(400):
        out = p.answer(hd=p.commit(name=lid(net, keys, fmt), fmt=0)["hd"], ctx=b"", msg=b"%d" % n, fmt=4)
        pairs += [(F.sample_in_ball(out["ct"]), out["z"])] if out else []
    return opens(k, mean_key(pairs))


def blamed(net): return Namer(net, "coordinator").run(Capped(net, Key(net), ("a", "b"), 4), ("a", "b"), 0, b"m")


# Honest runs
def lone_signs(net, fmt):
    k, s = lone(net, fmt)
    sig = s.sign(ctx=b"ctx", msg=b"m", fmt=fmt)
    return relier(net, k, fmt).verify(ctx=b"ctx", msg=b"m", fmt=fmt, sig=sig) and stock(k.pk(R.F0), b"m", as_stock(sig, fmt), b"ctx") == (fmt == 0) and (len(as_stock(sig, fmt)) == 3309) == (fmt in (0, 2))


def module_signs(net):
    """A stock signer on an external mu serves step 1, and a crafted string serves steps 3a and 4."""
    k, s = lone(net, 0)
    sig = s.stock(mu=rep(k.pk(R.F1), framed(2, b"", b"m")))
    ok = relier(net, k, 0, 2, 7).verify(ctx=b"", msg=b"m", fmt=2, sig=sig[:3248] + F.pack(V.read_list(sig[3248:], 55), 1))
    return ok and all(relier(net, k, b).verify(ctx=b"", msg=b"m", fmt=b, sig=crafted(net, k, b, 0, 0, lambda h, f: h.max() < f.L)) for b in (5, 7))


def group_signs(net, suite, fmt, T, N):
    P, data, k, c = group(net, suite, fmt, T, N, range(N - T + 1, N + 1), (), False)
    v = relier(net, k, fmt)
    for m in (b"a", b"b", b"c"):
        sig = next(filter(None, (c.session(P, b"", approve(P, c, m)) for _ in range(30))))
        if not v.verify(ctx=b"", msg=m, fmt=fmt, sig=sig) or stock(k.pk(R.F0), m, as_stock(sig, fmt)) != (fmt == 0):
            return False
    return not [r for r in net.refused if r[0] in P]


def key_moves(net, fmt):
    """A committee makes a key and signs in both ways, the key moves, and the old places erase on the file of the new committee."""
    e, P, both = committee(net, fmt)
    [p.generate(desc=p.desc) for p in P.values()]
    v, new = relier(net, e.k, fmt), ("second", 2, fmt)
    sigs = both("forms", ctx=b"c", msg=b"m"), both("handed", mp=framed(fmt, b"c", b"m"))
    ok = all(v.verify(ctx=b"c", msg=b"m", fmt=fmt, sig=x) and stock(e.k.pk(R.F0), b"m", as_stock(x, fmt), b"c") == (fmt == 0) for x in sigs)
    N = {i: Holder(net, i, e) for i in (1, 2)}
    ok = ok and all(p.move(old=P[1].desc, new=new) for p in (P[1], *N.values()))
    sig = [p.handed(S=(1, 2), mp=filed(fmt, new)) for p in N.values()][-1]
    P[2].damaged()
    return ok and all(p.file(parts=new, sig=sig) for p in (P[1], P[2], N[1])) and not P[1].share and not P[2].share and N[1].desc == new


def capped_signs(net, fmt):
    k, c, f = Key(net), Namer(net, "coordinator"), NAMES[TABLE[fmt]]
    p = Capped(net, k, ("a", "b"), fmt)
    for m in (b"a", b"b", b"c", b"d"):
        if c.run(p, ("a", "b"), fmt, m):
            return False
        w1, ct, z = c.out
        h = V.make_hint(w1, moved(k.pk(f), z, ct, f), f)
        if not f.omega or h.sum() <= 55:
            return relier(net, k, fmt).verify(ctx=b"", msg=m, fmt=fmt, sig=V.sig_bytes(ct, z, h, f))


def on(f, *args): return [lambda net, a=a: f(net, *(a if isinstance(a, tuple) else (a,))) for a in args]


honest = on(lone_signs, 0, 2, 3, 4, 6, 8) + [module_signs] + on(group_signs, *((1 + n % 2,) + r for n, r in enumerate(ROWS))) + on(key_moves, 0, 2, 4) + on(capped_signs, 0, 4)
table = [
    ("table, numbers", "pairs and numbers from the table: a second string under the byte 0, and a key file as a message", [rewritten, file_as_message]),
    ("table", "pairs stand in the table: a string past the box of the step that the source named, made with the key", [misnamed] * 2),
    ("sources apart", "one record for each source: a string past the box of step 3a, made with the key", on(wider, 2, 2)),
    ("listed", "a listed byte: the same", on(wider, 1, 1)),
    ("numbers", "numbers from the table: a forgery", [named_numbers] * 2),
    ("context", "the context at the verifier: a forgery", on(spliced, "verifier", "verifier")),
    ("length", "the length: a second string", on(changed, "longer", "longer")),
    ("list", "the decoder of the list: a second string", on(changed, "padding", "order")),
    ("bound on z", "the bound on z: a string past the box of step 5, made with the key", on(past, 8, 8)),
    ("bound on u", "the bound on u: a string past the box of step 4, made with the key", on(past, 7, 7)),
    ("hash", "the hash: a forgery", on(changed, "hash", "hash")),
    ("no step 4, kind of test", "no lone signer at step 4, and the standard's tests only at steps 0 and 1: the key, from one signature", [second_response] * 2),
    ("kind of test", "the standard's tests only at steps 0 and 1, beside a stock signer on an external mu: the key", on(twice, ("made", 3), ("made", 4))),
    ("own byte", "the signer's own bytes: OpenSSL took the signature, and a pre-hashed message was forged", on(other_byte, 0, 1)),
    ("own context", "the context at the signer: a forgery", on(spliced, "signer", "signer")),
    ("own mu", "the signer forms mu: a forgery", [handed_mu] * 2),
    ("stored kind", "the stored kind of test, where a request names the standard's tests, beside the stock signer: the key", on(twice, ("named", 3), ("named", 4))),
    ("seed", "the derived secret, beside the stock signer: the key", on(twice, "stock", "stock")),
    ("seed, centres", "derived secret and stored centres, with two sets of centres: the key", on(twice, "centres", "centres")),
    ("one radius", "one radius at step 5, on two builds: the key", on(two_builds, 4, 60)),
    ("no external mu", "no external mu on a key that signs key files: the key was lost", on(lost, "mu", "mu")),
    ("box of the nonce", "the box of the nonce: values past the edge showed signs", on(edge, "box")),
    ("z at release", "the test on z before a release: the same", on(edge, "z")),
    ("cell at release", "the test on the cell before a release: the same", on(edge, "cell")),
    ("one table of rows", "one table of rows: responses showed the shift", on(crossed, "table", "table")),
    ("version, label", "version and label together: responses showed the shift, and OpenSSL took the signature", on(crossed, "version") + on(reloaded, False)),
    ("byte in gid", "the byte in gid: responses showed the shift", on(crossed, "byte", "byte")),
    ("certified, mac", "certifications and mac together: OpenSSL took the signature", [reloaded] * 2),
    ("bytes of a set", "the bytes of a set, at 3 of 18: two parties held the key, and the key check refused honest shares", on(short_sets, "key", "check")),
    ("row at commit", "the row at Commit: the key", [no_nonce] * 2),
    ("wide pads", "pads of 80 bits: padded cells showed the cells", [narrow_pads] * 2),
    ("byte at reveal", "the byte at Reveal: OpenSSL took the signature", [stock_byte] * 2),
    ("row at sign", "the row at Sign: responses showed the shift", [loose_test] * 2),
    ("fit, last verify", "both tests of the coordinator: it put out a false signature on hints cut to three bits", [false_output] * 2),
    ("verifier of the format", "the verifier of the format: honest runs never ended", [stall] * 2),
    ("byte in the list", "the byte in the list: an honest signer was named", [blamed] * 2),
    ("row of a capped key", "the row of a capped key: the key", on(spent, 0, 4)),
    ("byte at key generation", "the byte at key generation: the rate of accepts read the key", on(other_ratio, "start", "start")),
    ("one format", "one format in a move: the same", on(other_ratio, "move", "move")),
    ("stored byte", "the byte stored beside the key: a damaged share stayed", [kept] * 2),
    ("first byte", "the first byte of a handed string: the key was lost", on(lost, "handed", "handed")),
    ("byte of a holder", "the byte of a holder that forms the string: the key was lost", on(lost, "forms", "forms")),
    ("format of a key file, numbers", "format and numbers of a key file: the key was lost", on(lost, "numbers", "numbers")),
]
idle = [
    ("key length", "the length of the key", [long_key] * 2),
    ("length of mu", "the length of an external mu, beside the derived secret", on(twice, "long", "long")),
    ("no step 4", "the bar on step 4, beside the kind of test", [second_response] * 2),
    ("centres", "the stored centres, beside the derived secret", on(twice, "centres", "centres")),
    ("version", "the version, beside the label", on(crossed, "version") + on(reloaded, False)),
    ("label", "the label, beside the version", on(crossed, "version") + on(reloaded, False)),
    ("certified", "certifications, beside the mac", [reloaded] * 2),
    ("mac", "the mac, beside certifications", [reloaded] * 2),
    ("high bits", "the unused bits of a set", on(twins, "set", "set")),
    ("range of the sum", "the range of the sum", on(twins, "sum", "sum")),
    ("fit", "the tests of Combine, beside the last Verify", [false_output] * 2),
    ("last verify", "the last Verify, beside the tests of Combine", [false_output] * 2),
]
controls(report, table, idle, honest)
print("failed:", failed or "none")
sys.exit(1 if failed else 0)
