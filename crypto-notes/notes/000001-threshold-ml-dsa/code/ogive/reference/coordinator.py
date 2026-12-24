"""The coordinator after the pools, for one set of parties: section 12 of specs/ogive.md. net(step, requests) carries one
request to each place and gives the replies."""
from group import P, bits, dec, enc, field, fips, mask, np, unpack20, w2
from core import Record, combine, q, require, split, xor


class Coordinator:
    def __init__(c, g, net): c.g, c.net, c.free = g, net, []

    def forget(c, o): c.free = [x for x in c.free if x.o != o]

    def stock(c, o, K):
        """One block of the pool o."""
        g, a, n, h = c.g, o.next, len(o.places), c.g.P.half
        head, o.next = o.name + w2(a) + bytes([K]), a + K
        r = c.net("commit", [head] * n)
        cms, parts = b"".join(x[:64] for x in r), [[dec(g.P, y) for y in split(x[64:64 + h * K], h)] for x in r]
        total = b"".join(enc(g.P, y) for j in range(K) for y in np.split(g.add([x[j] for x in parts]), 2))
        links = [b"" if g.three else r[p ^ 2][64 + h * K:] for p in range(n)]
        r = c.net("open", [head + cms + total + x for x in links])
        sds = b"".join(xor(r[p][:48], *[split(r[l], 48)[1 + g.partners(l).index(p)] for l in g.partners(p)]) for p in range(n))
        c.free += [Record(o=o, j=a + m, ct=o.content(a, K, cms, total), w=w) for m, w in enumerate(o.opened(a, K, cms, total, sds))]
        o.links = links
        c.net("take", [head + sds] * n)

    def list(c, o, approvers, plan, ctx, msg):
        """One list that names the pool o. It gives the signature, an empty string after a release with none, or None."""
        g, (places, first, later, w) = c.g, plan
        places = min(places, len(c.free), o.K - o.counter if g.three else 64)
        listed, c.free = c.free[:places], c.free[places:]
        names = list(dict.fromkeys([o.name] + [x.o.name for x in listed]))
        ask = o.name + w2(o.S) + w2(approvers) + bytes([w, len(names) - 1]) + b"".join(names[1:]) + bytes([places])
        ask += b"".join(bytes([names.index(x.o.name)]) + w2(x.j) for x in listed) + bytes([len(ctx)]) + ctx + msg
        r, mu = c.net("list", [ask] * len(o.places)), fips.message_hash(g.pk, ctx, msg)
        coin = [xor(r[G][:32], r[(G + 1) % 3][32:]) for G in range(3)] if g.three else [xor(r[2 * G][:32], r[2 * G + 1][:32], r[2 - 2 * G][32:], r[3 - 2 * G][32:]) for G in (0, 1)]
        s = Record(o=o, d1=o.digest(approvers, w, mu, listed), coin=b"".join(coin), w=w, done=0)

        def stage():
            """The picks of the next stage."""
            picks, start, end = [], s.done, min(places, s.done + o.K - o.counter) if g.three else places
            while s.done < end and (w or len(picks) < (later if start else first)):
                picks, s.done = picks + [x for x in [g.pick(mu, listed[s.done].w, s.coin, s.d1, s.done)] if x], s.done + 1
            s.n = s.done - start
            return picks
        if not (out := (c.three if g.three else c.pairs)(s, stage)):
            c.net("close", [s.d1[:16]] * len(o.places))
            return None
        x, parts, asks = out
        z = (g.add(parts) + x.shift + x.offset + P // 2) % P - P // 2
        if asks and (np.abs(z) > P // 4).sum() >= 160:
            c.net("close", [s.d1[:16]] * len(o.places))
            return None
        sig = combine(g, x, z % q)
        c.free = listed[x.k + 1:] + c.free
        c.net("reclaim" if g.three else "free", asks)
        return sig if sig and fips.verify(65, g.pk, ctx, msg, sig) else b""

    def three(c, s, stage):
        """Stages up to the first pass: the called pick, the parts and the Reclaim requests."""
        g, o, pb, tails, name = c.g, s.o, [s.d1] * 3, [s.coin] * 3, s.d1[:16]

        def ask(head):
            pb[:] = [g.H(b"asked", [pb[p], head + tails[p]]) for p in range(3)]
            return [head + x for x in tails]
        while picks := stage():
            m, G, width = len(picks), g.P.G, g.P.bits
            kit, o.counter = o.counter, o.counter + m
            r = c.net("score", ask(name + bytes([s.n]) + w2(kit)))
            v = [[(field(r[p], width * k, width) - field(r[(p + 1) % 3], width * (m + k), width)) % G for k in range(m)] for p in range(3)]
            word, at, tails = 0, 2 * m * width, [bits([(x, width) for x in v[(p + 1) % 3]]) for p in range(3)]
            for k in range(m):
                for p in range(3):
                    word ^= (field(r[p], at + (m - k) * v[(p + 1) % 3][k], m - k) ^ field(r[p], at + (m - k) * G, m - k)) << k
                at += (m - k) * (G + 1)
            if word:
                k = (word & -word).bit_length()
                r = c.net("release", ask(name + bytes([k])))
                seals = [xor(*[split(r[l][1600:], 32)[g.partners(l).index(p)] for l in g.partners(p)]) for p in range(3)]
                parts = [unpack20(r[p][:1600]) - mask(g.H(b"mask", [pb[p], w2(o.places[p]), seals[p]], 6400)) for p in range(3)]
                return picks[k - 1], parts, [name + x for x in seals]

    def pairs(c, s, stage):
        g, o, ch, tail, name, used = c.g, s.o, None, s.coin, s.d1[:16], [0, 0]
        while picks := stage():
            r, m = c.net("flags", [name + bytes([s.done - s.n, s.n]) + tail] * 4), len(picks)
            if ch is None:
                d = g.H(b"opened", [s.d1, s.coin])
                ch = [g.begin(d, o.places[2 * G:2 * G + 2], r[2 * G][:32] + r[2 * G + 1][:32] + r[2 - 2 * G][32:64] + r[3 - 2 * G][32:64]) for G in (0, 1)]
                r, tail = [x[64:] for x in r], b""
            require(all(field(x, m, -m % 8) == 0 for x in r), "an unused bit is set")
            for t, x in enumerate(picks):
                pads, at = [g.body(ch[p // 2], o.places[p], o.links[p]) for p in range(4)], (m + 7) // 8 + 32 * t
                flags, keys = [field(r[p], t, 1) ^ pads[p][0] & 1 for p in range(4)], [xor(r[p][at:at + 32], pads[p][1:]) for p in range(4)]
                far = [keys[2] + keys[3], keys[0] + keys[1]]
                require(flags[0] == flags[1] and flags[2] == flags[3], "the flags of a group differ")
                if all(flags):
                    show = [g.show(ch[G], far[G]) for G in (0, 1)]
                    asks = [name + bytes([x.k]) + show[p // 2] for p in range(4)]
                    if not s.w:
                        return x, [unpack20(y) for y in c.net("call", asks)], []
                    slot = lambda p: split(r[p][(m + 7) // 8 + 32 * m:], 1600)[used[p // 2]]
                    return x, [unpack20(xor(slot(p), g.slot(ch[p // 2], show[p // 2], o.places[p], o.links[p]))) for p in range(4)], asks
                ch, used = [g.chain(ch[G], flags[2 * G], far[G]) for G in (0, 1)], [used[G] + flags[2 * G] for G in (0, 1)]
                if s.w and s.w in used:
                    return None
