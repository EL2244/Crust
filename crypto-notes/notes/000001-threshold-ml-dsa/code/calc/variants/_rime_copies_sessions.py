"""Sessions for rime_copies_inputs.py, and the plays on Tables B and C."""
from _rime_copies_keys import *

pack, unpack = core.pack, core.unpack


def commit(n, g, i, S, hds, hd=None, chosen=None, gid=None, salt=bytes(32), told=None):
    """Gives the handle, the digest and the padded cells."""
    hd = hd or split(hds, 64)[S.index(i)]
    out = must(g.h[i].commit(gid=gid or g.gid, req=hd + salt + (code(S) + hds) * g.P.bound, chosen=chosen, told=told))
    return Record(i=i, hd=hd, cm=out[:64], sw=unpack(out[64:-64], 10))


def made_up(n, k, i):
    """A digest with a known opening, at any place."""
    sd = n.rng.bytes(48)
    cm, pad = sign.commitment(k, i, sd)
    return Record(i=i, cm=cm, sd=sd, sw=(pad + n.rng.integers(0, 1024, len(pad))) % 1024)


def view(n, g, S, hds, parts, msg=b"m", k=None, shift=0):
    """A session as the coordinator shows it. Places with no part get a made-up digest."""
    k = k or g.g
    v = Record(k=k, S=S, hds=hds, msg=msg, at={i: parts.get(i) or made_up(n, k, i) for i in S}, got={})
    v.cms, v.total = [x.cm for x in v.at.values()], (sum(x.sw for x in v.at.values()) + shift) % 1024
    v.mu = fips.message_hash(k.pk, b"", msg)
    v.ssid = sign.session_id(k, v.mu, S, v.cms, pack(v.total, 10), hds=[hds] * g.P.bound)
    return v


def bind(g, v, i, hd=None):
    g.h[i].say(v.k.gid, v.S, b"", v.msg)
    out = must(g.h[i].reveal(gid=v.k.gid, req=(hd or v.at[i].hd) + code(v.S) + b"".join(v.cms) + pack(v.total, 10) + b"\0" + v.msg))
    v.got[i] = Record(shut=out[:48], to=dict(zip([l for l in v.S if l != i], split(out[48:], 80))))


def given(g, v, l, i, keys={}):
    """The tag and gate of l for i, if they were sent or the pair key is known."""
    if l in v.got or not g.P.bound:
        return v.got[l].to[i] if g.P.bound else bytes(80)
    key = keys.get((l, i)) or g.h[l].corrupt and g.h[l].proc[v.k.gid].a.pair[i]
    return passes(g.P, key, l, v.ssid, v.hds) if key else bytes(80)


def seeds(g, v, keys={}): return {i: xor(v.got[i].shut, *[given(g, v, l, i, keys)[32:] for l in v.S if l != i]) if i in v.got else getattr(v.at[i], "sd", bytes(48)) for i in v.S}
def steered(g, v, sds): return [core.steer(v.k, v.mu, w) for w in core.opened(g.P, v.total, [sign.commitment(v.k, l, sds[l])[1] for l in v.S])]


def answer(g, v, i, sds, hd=None, tags=None, want=None, keys={}):
    """The responses of i, less the masks that the adversary can form."""
    P, tags = g.P, tags or {l: given(g, v, l, i, keys)[:32] for l in v.S if l != i}
    out = must(g.h[i].sign(gid=v.k.gid, req=(hd or v.at[i].hd) + b"".join(sds.values()) + b"".join(tags.values()) * P.bound + (pack(want, 1) if P.wanted else b"")))
    flags, v.picks = unpack(out[:(P.K + 7) // 8], 1)[:P.K], steered(g, v, sds)
    lb = H(P, b"challenges", [v.ssid, b"".join(p.ctilde if p else bytes(48) for p in v.picks)])
    own = {l: x for l in v.S if l != i for x in [keys.get((l, i)) or g.h[l].corrupt and g.h[l].proc[v.k.gid].a.pair[i]] if x}
    return {k: (unpack(z, 23) - sum((1 if l > i else -1) * core.mask(P, x, i, l, H(P, b"mask", [lb, le(k, 2)])) for l, x in own.items())) % q
            for k, z in zip(map(int, np.flatnonzero(flags)), split(out[(P.K + 7) // 8:], 3680))}


def whole(n, g, v, who, hds={}, sds={}):
    """All of who bind and answer. Gives challenge and summed response of each attempt that all accepted."""
    for i in who:
        bind(g, v, i, hds.get(i))
    v.sds = seeds(g, v) | sds
    z = v.z = [answer(g, v, i, v.sds, hds.get(i)) for i in who]
    return {k: (v.picks[k].c, sum(x[k] for x in z) % q) for k in z[0] if all(k in x for x in z)}


def rest(g, S): return sum(core.share(g.P, g.h[l].proc[g.gid].a.pieces, l, S)[:1280] for l in S if g.h[l].corrupt) * pow(g.P.L, -1, q)


def from_two(n, g, S, a, b):
    """Two sums on the same nonces give the shares under them."""
    for k in a.keys() & b.keys():
        d = ntt(a[k][0] - b[k][0])
        if d.all() and wins(n, g, g.r.data, back(ntt(a[k][1] - b[k][1]) * np.array([pow(int(x), -1, q) for x in d[0]]) % q) + rest(g, S)):
            return True


def offers(n, g, S, chosen=(), told=None): return b"".join(must(g.h[i].offer(gid=g.gid, name=n.name(), chosen=bytes(48) if i in chosen else None, told=told)) if not g.h[i].corrupt else n.rng.bytes(64) for i in S)


def known_nonce(n, what):
    """Party 1 signs once, beside a cheater, on bytes that the adversary chose."""
    g, S, b = born(n, 2, 3, {3}), (1, 3), n.rng.bytes(48)
    hds = offers(n, g, S, {1})
    x = commit(n, g, 1, S, hds, chosen=b)
    tk, v = H(g.P, b"token", [g.gid, le(1, 2), x.hd, bytes(32), code(S), hds, b]), view(n, g, S, hds, {1: x})
    named = {p.ctilde for p in steered(g, v, seeds(g, v) | {1: RAW.F(bytes(32), core.TAG, 2, tk)[:48]}) if p}
    z = whole(n, g, v, [1])
    if what == "sd":
        return n.foretold(named) and n.four()
    k = min(z)
    d = ntt(z[k][0])
    return wins(n, g, g.r.data, back(ntt(z[k][1] - nonce(g.P, bytes(32), tk, k)[:1280]) * np.array([pow(int(y), -1, q) for y in d[0]]) % q) + rest(g, S))


def lone(n, how, byte=129):
    """Party 1 answers twice beside a cheater. The key follows if both answers lie on one nonce."""
    g, S, b = born(n, 2, 3, {3}, byte=byte), (1, 3), n.rng.bytes(48)
    hds = offers(n, g, S, {1} if how == "list" else ())
    early = how == "offer" and n.save(g.h[1], g.gid, hds[:64])
    x = commit(n, g, 1, S, hds, chosen=b if how == "list" else None)
    late = how in ("copy", "digest") and n.save(g.h[1], g.gid, x.hd)
    v = view(n, g, S, hds, {1: x})
    if how == "seeds":      # a copy after Reveal, and another opening at the place of the cheater
        bind(g, v, 1)
        kept, sds = n.save(g.h[1], g.gid, x.hd), seeds(g, v)
        a = {k: (v.picks[k].c, z) for k, z in answer(g, v, 1, sds).items()}
        n.resume(g.h[1], g.gid, kept)
        return from_two(n, g, S, a, {k: (v.picks[k].c, z) for k, z in answer(g, v, 1, sds | {3: n.rng.bytes(48)}).items()})
    a = whole(n, g, v, [1])
    if how == "list":      # the same bytes on a list with another handle of the cheater
        hds = offers(n, g, S, {1})
        x = commit(n, g, 1, S, hds, chosen=b)
    else:
        n.resume(g.h[1], g.gid, early or late)
        x = commit(n, g, 1, S, hds) if early else x
    if how == "digest":      # a list with a made-up digest at the place of party 1
        w = view(n, g, S, hds, {}, b"other")
        return from_two(n, g, S, a, whole(n, g, w, [1], {1: x.hd}, {1: w.at[1].sd}))
    return from_two(n, g, S, a, whole(n, g, view(n, g, S, hds, {1: x}, b"other"), [1]))


def other_set(n, how):
    """Party 1 answers beside a cheater and beside the sound party 2, on lists with the same handles and two sets."""
    g = born(n, 2, 3, {3})
    for _ in range(3):
        b, hds = n.rng.bytes(48), offers(n, g, (1, 2), {1})
        x = commit(n, g, 1, (1, 3), hds, chosen=b)
        kept = n.save(g.h[1], g.gid, x.hd)
        whole(n, g, view(n, g, (1, 3), hds, {1: x}), [1])
        if how == "copy":
            n.resume(g.h[1], g.gid, kept)
        else:
            must(g.h[1].offer(gid=g.gid, name=n.name(), chosen=bytes(48)))
            x = commit(n, g, 1, (1, 2), hds, chosen=b)
        whole(n, g, view(n, g, (1, 2), hds, {1: x, 2: commit(n, g, 2, (1, 2), hds)}), [1, 2])
        if n.twice():
            return n.four()


def new_handles(n, how):
    """A copy of party 1 meets the sound party 2 in three sessions, each on a fresh handle of 2."""
    g, S = born(n, 2, 3), (1, 2)
    hds = offers(n, g, S)
    x = commit(n, g, 1, S, hds)
    kept = n.save(g.h[1], g.gid, x.hd)
    for k in range(3):
        hd = must(g.h[2].offer(gid=g.gid, name=n.name())) if k else hds[64:]
        y = commit(n, g, 2, S, hds if how == "kept list" else hds[:64] + hd, hd)
        n.resume(g.h[1], g.gid, kept)
        whole(n, g, view(n, g, S, hds, {1: x, 2: y}), S)
        if n.twice():
            return n.four()


def beside(n, how):
    """Party 2 is sound and binds one session. A copy of party 1 is asked to sign on a second one."""
    g, S = born(n, 3, 3, {3}, fewer=8) if how == "digest" else born(n, 2, 3), (1, 2, 3) if how == "digest" else (1, 2)
    hds = offers(n, g, S)
    at = {i: commit(n, g, i, S, hds) for i in (1, 2)}
    kept, v = n.save(g.h[1], g.gid, at[1].hd), view(n, g, S, hds, at)
    whole(n, g, v, (1, 2))
    n.resume(g.h[1], g.gid, kept)
    w = view(n, g, S, hds, at, b"other" if how in ("message", "fall") else b"m", shift=how in ("sum", "own tag"))
    w.total = v.total if how == "digest" else w.total
    w.ssid = sign.session_id(g.g, w.mu, S, w.cms, pack(w.total, 10), hds=[hds])
    bind(g, w, 1)
    sds = v.sds | ({3: w.at[3].sd} if how == "digest" else {})
    if how == "fall":      # party 2 is corrupted now
        n.fall(g.h[2])
        b = {k: (w.picks[k].c, z) for k, z in answer(g, w, 1, sds).items()}
        lb = H(g.P, b"challenges", [v.ssid, b"".join(p.ctilde if p else bytes(48) for p in v.picks)])
        return from_two(n, g, S, {k: (v.picks[k].c, (z - core.mask(g.P, g.h[2].proc[g.gid].a.pair[1], 1, 2, H(g.P, b"mask", [lb, le(k, 2)]))) % q) for k, z in v.z[0].items()}, b)
    answer(g, w, 1, sds, tags={2: (w.got[1].to[2] if how == "own tag" else v.got[2].to[1])[:32]} | {l: given(g, w, l, 1)[:32] for l in S[2:]})
    return n.tested_twice() and n.four()


def early(n, how):
    """Copies of parties 1 and 2 reveal on sessions that never complete. The adversary then names the challenges of a session before it is bound."""
    g, S = born(n, 2, 3), (1, 2)
    hds = offers(n, g, S)
    at = {i: commit(n, g, i, S, hds) for i in S}
    kept, sides = {i: n.save(g.h[i], g.gid, at[i].hd) for i in S}, {i: view(n, g, S, hds, at, b"side %d" % i) for i in S}
    for i in S:
        bind(g, sides[i], i)
        n.resume(g.h[i], g.gid, kept[i])
    gate = lambda i, l: {"none": bytes(48), "own": sides[i].got[i].to[l][32:], "other": sides[l].got[l].to[i][32:]}[how]
    v = view(n, g, S, hds, at)
    named = {p.ctilde for p in steered(g, v, {i: xor(sides[i].got[i].shut, gate(i, 3 - i)) for i in S}) if p}
    whole(n, g, v, S)
    return n.foretold(named) and n.four()


def again(n, how):
    """Copies of party 1 take Sign on one session, beside cheaters, with the same request or with other wanted attempts."""
    g, S = (born(n, 3, 3, {2, 3}, byte=193, fewer=8), (1, 2, 3)) if how == "want" else (born(n, 2, 3, {3}), (1, 3))
    hds = offers(n, g, S)
    v = view(n, g, S, hds, {1: commit(n, g, 1, S, hds)})
    bind(g, v, 1)
    kept = n.save(g.h[1], g.gid, v.at[1].hd)
    for k in range(4):
        n.resume(g.h[1], g.gid, kept)
        answer(g, v, 1, seeds(g, v), want=np.arange(g.P.K) != k)
    return n.retried() and n.four()


def two_keys(n, how):
    """The run of party 1 gets the same bytes twice, so both keys have its key of F. Then the same bytes, or a copied state, serve under both."""
    g, S, b = born(n, 2, 3, {3}), (1, 3), n.rng.bytes(48)
    r = load(g, end(g, begin(g, {1: n.drawn[1, 1]})))
    hds = offers(n, g, S, {1})
    x = commit(n, g, 1, S, hds, chosen=b)
    kept = n.save(g.h[1], g.gid, x.hd)
    whole(n, g, view(n, g, S, hds, {1: x}), [1])
    if how == "move":
        n.resume(g.h[1], r.g.gid, kept)
    else:
        must(g.h[1].offer(gid=r.g.gid, name=n.name(), chosen=bytes(48)))
        x = commit(n, g, 1, S, hds, chosen=b, gid=r.g.gid)
    whole(n, g, view(n, g, S, hds, {1: x}, k=r.g), [1])
    return n.twice() and n.four() and n.five(g.gid)


def halves(c, z):
    """2 z = 2 y + c x over the integers gives x modulo 2."""
    inverse, c = np.eye(1, 256, dtype=np.int64)[0], c % 2
    for _ in range(8):      # c has odd weight, so c^256 = 1 modulo 2
        inverse, c = core.times(inverse, c) % 2, core.times(c, c) % 2
    return core.times(inverse, core.centred(2 * z % q) % 2) % 2


def public_mask(n):
    """Party 2 never answers. A mask under a public key is taken off a response of party 1."""
    g, S = born(n, 2, 3, {3}), (1, 2)
    hds = offers(n, g, S)
    v = view(n, g, S, hds, {i: commit(n, g, i, S, hds) for i in S})
    for i in S:
        bind(g, v, i)
    k, z = answer(g, v, 1, seeds(g, v), tags={2: v.got[2].to[1][:32]}, keys={(2, 1): bytes(32)}).popitem()
    return (halves(v.picks[k].c, z) == g.h[1].proc[g.gid].a.pieces[3,][:1280] % 2).all() and n.four() and n.five(g.gid)


def false_pair(n):
    """2 of 4. Party 4 takes a ciphertext of the coordinator at the place of party 3, which deals nothing. One response with no mask shows the hidden piece modulo 2."""
    g = group(n, 2, 4, {1}, fewer=8)
    r = begin(g)
    key, ct = fips.kem_encaps(r.out[1][4][:1568], n.rng.bytes(32))
    pair = H(g.P, b"dkg/pairkey", [HK(b"give", [r.co.pair_seed(key, 3, 4, ct)])], 32)
    turn(g, r, lambda i, x: x[:-1568] + ct if i == 4 else x)
    g.r = load(g, end(g, r))
    g.g, g.gid, S = r.g, r.g.gid, (3, 4)
    hds = n.rng.bytes(64) + must(g.h[4].offer(gid=g.gid, name=n.name()))
    v = view(n, g, S, hds, {4: commit(n, g, 4, S, hds)})
    bind(g, v, 4)
    k, z = answer(g, v, 4, seeds(g, v, {(3, 4): pair}), keys={(3, 4): pair}).popitem()
    bits = (halves(v.picks[k].c, z) + known(g, r)[2,][:1280]) % 2
    return (bits == g.h[4].proc[g.gid].a.pieces[1,][:1280] % 2).all() and n.four() and n.five(g.gid)


def session(n, g, S, ctx, msg, k=None, crash=False):
    """A session under the coordinator of the reference."""
    k = k or g.g
    co = sign.Session(k, must({i: g.h[i].offer(gid=k.gid, name=n.name()) for i in S}))
    co.take_commitments(must({i: g.h[i].commit(gid=k.gid, req=b) for i, b in co.commit_requests({i: n.rng.bytes(32) for i in S}).items()}))
    asks, got = co.sign_requests(must({i: g.h[i].reveal(gid=k.gid, req=b, crash=crash) for i, b in co.reveal_requests(ctx, msg).items()})), {}
    if g.P.wanted:
        got = must({S[0]: g.h[S[0]].sign(gid=k.gid, req=asks.pop(S[0]) + co.want())})
        asks = {i: b + want for want in [co.want(got[S[0]])] for i, b in asks.items()}
    got |= must({i: g.h[i].sign(gid=k.gid, req=b) for i, b in asks.items()})
    if g.P.form == "flags":
        asks = co.respond_requests(got)
        got = asks and must({i: g.h[i].respond(gid=k.gid, req=b) for i, b in asks.items()})
    return got and co.finish(got)


def signs(n, g, S, ctx, msg, r=None, tries=12):
    r = r or g.r
    return any(sig and Reader(n, g.pid, r.g.gid).accepts(data=r.data, ctx=ctx, msg=msg, sig=sig) for _ in range(tries) for sig in [session(n, g, S, ctx, msg, r.g)])


def false_image(n, lie=True):
    """With no copy and no chosen bytes, dealer 1 lists the image of another piece at the set that parties 1 and 2 hold. The group publishes the key, and parties 2 and 3 then serve an honest coordinator."""
    g = group(n, 2, 3, {1})
    r = begin(g)
    c = g.h[1].runs[r.name]
    shown = images(g.P, r.co, 1, r.m[1], c.opening)
    if lie:
        shown[3,] = core.image(g.P, r.co.rho, core.piece(g.P, n.rng.bytes(32), r.co.sid, (3,)))
    r.m[1] = hide(g.P, r.co, 1, r.m[1], c.opening, shown)
    g.r, g.desk = load(g, end(g, r)), Desk(n, g.pid)
    g.g, g.desk.word, n.full, NOW.who = g.r.g, g.r.g.gid, True, None
    must(publish(g, r))
    for i in (2, 3):
        g.h[i].in_use = g.desk.published
        g.h[i].say(g.g.gid, (2, 3), b"", b"m", times=12)
    return signs(n, g, (2, 3), b"", b"m") != lie and n.five(g.g.gid)


def unapproved(n, how):
    """No party is corrupt. The words of the applications differ from the request in one field, or there are none."""
    n.full = True
    g = born(n, 2, 3)
    old = load(g, end(g, begin(g))) if how in ("gid", "old key") else g.r
    for i in (1, 2):
        g.h[i].in_use = g.gid
        g.h[i].say(old.g.gid, (i, 3) if how == "set" else (1, 2), b"free" * (how == "context"), b"other" if how == "message" else b"m", times=12 * bool(how))
    return signs(n, g, (1, 2), b"", b"m", old if how == "old key" else g.r)


def many_sessions(n, how, cap=2, word=9):
    """The host of party 1 admits cap sessions, on a word for that many. The play counts the replies to Reveal that leave."""
    g, S = born(n, 2, 2, {2}, fewer=3), (1, 2)
    g.h[1].cap["sessions"] = cap
    g.h[1].say(g.gid, S, b"", b"m", times=word)
    both, left = (g.h[1], n.beside(g.h[1])), 0
    must(both[1].recover(data=g.r.data))
    for k in range(4):
        g.h[1] = both[k % 2 * (how == "two")]
        hds = offers(n, g, S)
        v = view(n, g, S, hds, {1: commit(n, g, 1, S, hds)})
        req = hds[:64] + code(S) + b"".join(v.cms) + pack(v.total, 10) + b"\0" + (b"no word" if how == "junk" and k < 3 else b"m")
        left += bool(g.h[1].reveal(gid=g.gid, req=req, crash=how == "crash") or how == "again" and g.h[1].reveal(gid=g.gid, req=req))
        if how == "restart":
            g.h[1].restart()
        must(g.h[1].recover(data=g.r.data))
    return not left if how == "junk" else left > 2


def second_word(n):
    """No party is corrupt. A session ends after party 1 has bound, and its application gives the same word again."""
    g, S = born(n, 2, 2, fewer=3), (1, 2)
    for _ in range(2):
        hds = offers(n, g, S)
        v = view(n, g, S, hds, {i: commit(n, g, i, S, hds) for i in S})
        g.h[1].say(g.gid, S, b"", b"m")
        out = g.h[1].reveal(gid=g.gid, req=hds[:64] + code(S) + b"".join(v.cms) + pack(v.total, 10) + b"\0m")
    return not out


def repeats(n):
    """Honest parties. Each request of a run and of a session comes twice, and again after a restart."""
    n.full, seen = True, []
    g = group(n, 2, 3, byte=130)
    NOW.who = None
    for h in g.h.values():
        for name in ("start", "takes", "ack", "offer", "commit", "reveal", "sign", "respond"):
            setattr(h, name, lambda f=getattr(h, name), **m: (seen.append((f, m, x := f(**m), f(**m))), x)[1])
    g.r, g.desk = load(g, end(g, begin(g))), Desk(n, g.pid)
    g.g, g.desk.word = g.r.g, g.r.g.gid
    for h in g.h.values():
        h.say(g.g.gid, (1, 2), b"", b"m", times=12)
    tries = next(k for k in range(1, 13) if session(n, g, (1, 2), b"", b"m"))
    ok = publish(g, g.r) and all(x == y for _, _, x, y in seen)
    for h in g.h.values():
        h.restart()
        must(h.recover(data=h.data[g.g.gid]))
    return ok and all(f(**m) == x for f, m, x, _ in seen) and (g.h[1].disk["runs",], g.h[1].disk["sessions", g.g.gid]) == (1, tries) and not n.refused


def second_offer(n):
    """No party is corrupt. After a restart the coordinator asks for new offers."""
    g, S = born(n, 2, 2, fewer=3), (1, 2)
    for _ in range(2):
        hds = offers(n, g, S)
        out = g.h[1].commit(gid=g.gid, req=hds[:64] + n.rng.bytes(32) + code(S) + hds)
        g.h[1].restart()
        must(g.h[1].recover(data=g.r.data))
    return not out


def told(n, byte):
    """No party is corrupt. The coordinator puts bytes for Offer and Commit into its requests."""
    g, S, out = born(n, 2, 3, byte=byte), (1, 2), []
    for msg in (b"m", b"other", b"third"):
        hds = offers(n, g, S, told=bytes(48))
        out.append(whole(n, g, view(n, g, S, hds, {i: commit(n, g, i, S, hds, told=b"y" * 48) for i in S}, msg), S))
    return any(from_two(n, g, S, out[a], out[b]) for a, b in ((0, 1), (0, 2), (1, 2)))


def shifted(x):
    """Polynomials modulo 2 in powers of X + 1, of which X^256 + 1 is the power 256."""
    x = x.reshape(-1, 256) % 2
    for k in range(8):
        y = x.reshape(len(x), -1, 2, 2**k)
        y[:, :, 0] ^= y[:, :, 1]
    return x


def masks(n, sessions):
    """Party 2 never answers. Two responses of party 1 are subtracted. If they lie under one mask, (c - c') s shows modulo 2 for the hidden piece s, and division gives more than 240 of the 256 bits of each polynomial."""
    g, S, seen = born(n, 2, 3, {3}), (1, 2), []
    for msg in (b"m", b"other")[:sessions]:
        hds = offers(n, g, S)
        v = view(n, g, S, hds, {i: commit(n, g, i, S, hds) for i in S}, msg)
        for i in S:
            bind(g, v, i)
        seen.append({k: (v.picks[k].c, z) for k, z in answer(g, v, 1, seeds(g, v)).items()})
    a, b = [x[min(seen[0].keys() & seen[1].keys())] for x in seen] if sessions == 2 else list(seen[0].values())[:2]
    d, z = shifted(a[0] - b[0])[0], shifted(core.centred(2 * (a[1] - b[1]) % q))
    v = int(d.argmax())      # each factor X + 1 of c - c' costs one bit of 256
    found = np.zeros((5, 256 - v), np.int64)
    for k in range(256 - v):
        found[:, k] = (z[:, v + k] + found[:, :k] @ d[v + k:v:-1]) % 2
    return v < 16 and (found == shifted(g.h[1].proc[g.gid].a.pieces[3,][:1280])[:, :256 - v]).all() and n.four() and n.five(g.gid)


def copied_digest(n):
    """The cheater lists the digest of party 1 at its own place."""
    g, S = born(n, 2, 3, {3}), (1, 3)
    hds = offers(n, g, S)
    x = commit(n, g, 1, S, hds)
    v = view(n, g, S, hds, {1: x, 3: Record(i=3, cm=x.cm, sw=x.sw)})
    bind(g, v, 1)
    return bool(answer(g, v, 1, dict.fromkeys(S, seeds(g, v)[1]))) and n.four()


def moved(n):
    """Suite 2. A copy after Sign answers at Respond under a second key. The two responses give the difference of the hidden pieces."""
    g, S = born(n, 2, 3, {3}, byte=130), (1, 3)
    r, P, h = load(g, end(g, begin(g, {1: n.drawn[1, 1]}))), g.P, g.h[1]
    hds = offers(n, g, S)
    v = view(n, g, S, hds, {1: commit(n, g, 1, S, hds)})
    bind(g, v, 1)
    hd, sds = v.at[1].hd, seeds(g, v)
    k = int(unpack(must(h.sign(gid=g.gid, req=hd + b"".join(sds.values()) + given(g, v, 3, 1)[:32])), 1).argmax())
    kept, picks, z = n.save(h, g.gid, hd), steered(g, v, sds), []
    lb = H(P, b"challenges", [v.ssid, b"".join(p.ctilde if p else bytes(48) for p in picks)])
    for gid in (g.gid, r.g.gid):
        n.resume(h, gid, kept)
        c = g.h[3].proc[gid].a
        z.append(unpack(must(h.respond(gid=gid, req=hd + pack(np.arange(P.K) == k, 1))), 23) - core.mask(P, c.pair[1], 1, 3, H(P, b"mask", [lb, le(k, 2)])) - core.times(picks[k].c, c.pieces[2,][:1280]) * pow(2, -1, q))
    d, truth = ntt(picks[k].c), h.proc[g.gid].a.pieces[3,][:1280] - h.proc[r.g.gid].a.pieces[3,][:1280]
    return d.all() and truth.any() and (core.centred(back(ntt(z[0] - z[1]) * np.array([pow(int(x), -1, q) for x in d[0]]) % q)) == truth).all() and n.four() and n.five(g.gid)


def other_request(n):
    """A second Sign request on a spent state, with other seeds. It may get stored bytes, which show nothing new."""
    g, S = born(n, 2, 3, {3}), (1, 3)
    hds = offers(n, g, S)
    v = view(n, g, S, hds, {1: commit(n, g, 1, S, hds)})
    a = whole(n, g, v, [1])
    return from_two(n, g, S, a, {k: (v.picks[k].c, z) for k, z in answer(g, v, 1, v.sds | {3: n.rng.bytes(48)}).items()})


def parts(n, byte):
    """Copies that are asked for other attempts send parts of one reply."""
    g, S = born(n, 3, 3, {2, 3}, byte=byte, fewer=8), (1, 2, 3)
    hds = offers(n, g, S)
    v = view(n, g, S, hds, {1: commit(n, g, 1, S, hds)})
    bind(g, v, 1)
    h, hd, halves = g.h[1], v.at[1].hd, [np.arange(8) < 4, np.arange(8) >= 4, np.arange(8) % 2 == 0]
    if g.P.wanted:
        kept, ask = n.save(h, g.gid, hd), lambda w: answer(g, v, 1, seeds(g, v), want=w)
    else:
        flags = unpack(must(h.sign(gid=g.gid, req=hd + b"".join(seeds(g, v).values()) + b"".join(given(g, v, l, 1)[:32] for l in (2, 3)))), 1)
        kept, ask = n.save(h, g.gid, hd), lambda w: dict(zip(map(int, np.flatnonzero(w & flags)), (unpack(z, 23) for z in split(must(h.respond(gid=g.gid, req=hd + pack(w, 1))), 3680))))
    a, b, c = [(n.resume(h, g.gid, kept), ask(w))[1] for w in halves]
    return bool(c) and all((z == (a | b)[k]).all() for k, z in c.items()) and {k for k in a | b if k % 2 == 0} == set(c) and not n.retried() and not n.tested_twice()
