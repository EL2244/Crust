"""The roles of Rime on a ramp and with group estimates, at full size, as parties that take messages (proofs/rime-wider.md, Tables A to C).

The KEM, identity signatures and links are ideal, and SHAKE256 serves for H and for F. Pieces and noises come from Sample of specs/rime.md, by the program in code/rime/reference, and nonces and pads are rounded normals.
A rest subtracts the own estimates with the weights of the row, or the mean of the pieces given them. The key check of the ramp, in floats, serves all rows.
Each test that a play drops has a name. Most other tests, of the base and of Table A, refuse under the name "base", and no play drops them.
"""
from _inputs_kit import Net, Party, Refused, flow, rising, step, xor
from _masked_parties import ZETAS, _mldsa, _steer, cell, centred, cut, image, opened, pack, ps, sample, times, unpack, wide
from _rime_wider_rows import *
@cache
def drawn_once(v1, v2, key): return core.sample_from(SIZES, H("stream", key, n=320 * 136), ratio(v1), ratio(v2))


class World(Net):
    """A net that also keeps the estimates of honest parties, which the game hands out, the sums that they subtract, which the proof takes as known, and what judges a play (keys, pieces, set bits that the whole test refuses, and each bit of Rime's own test with its exact chance and the score of the shifted nonce)."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.estimates, n.less, n.pieces, n.wrong, n.rate, n.keys = {}, {}, {}, set(), [], []


class Role(Party):
    def forms(s, rule):
        """True if a value is formed as the text says. Cheaters follow the same form, so that their values fit."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def base(s, ok):
        if not (ok or s.corrupt):
            raise Refused("base")

    def digest(s, r):
        def join(x):
            if isinstance(x, (list, tuple)):
                return le(len(x), 8) * s.forms("counts in the digest") + b"".join(map(join, x))
            if isinstance(x, bytes):
                return x
            x = le(x, max(1, (int(x).bit_length() + 7) // 8))
            return le(len(x), 8) * s.forms("lengths in the digest") + b"\0" + x      # no number of a row is negative
        shape = lambda L: [s.bits(r, G, None) * s.forms("lists in the digest") for G in L]
        whole = lambda v: list(zip(*(float(x).as_integer_ratio() for x in v)))
        form = [r["bare"] and s.forms("commitment in the digest"), r["prf"] and s.forms("F in the digest"), r["named"]]
        return H("row", join([[r["kind"] == "ramp", BITS] + [r[x] for x in ("T", "N", "f", "V", "K")], whole(r["piece"]), [whole(v) for _, v in r["classes"]], r["test"][1:], FOUR * (r["test"][0] != "own"),
                              r["beta"] or (), form, shape(r["sets"] or ())] + [shape(G) for G, _ in r["classes"]]))

    def admits(s, r):
        """The tests of Table A on the own row."""
        T, N, f, U, ramp = r["T"], r["N"], r["f"], r["sets"] or (), r["kind"] == "ramp"
        s.base(2 <= T <= N <= 255 and f < T and (ramp or f == T - 1) and T < 2 * r["K"] + 3 < 2**17)
        s.base(all(0.25 <= v <= 496 * 4**top for var in [r["piece"], (32 * r["V"], r["V"])] + [v for _, v in r["classes"]] for v, top in zip(var, (12, 10))) and r["V"] > V0)
        s.base(all(0 < len(set(G)) == len(G) for G, _, _ in draws(r)))
        s.need(range_of_groups=all(1 <= i <= N for G, _, _ in draws(r) for i in G),
               groups_on_a_ramp=not ramp or all(sorted(G) == list(every(N, len(G[0]))) for G, _ in r["classes"]) and len({len(G[0]) for G, _ in r["classes"]}) == len(r["classes"]))
        s.need(N_above_T=T < N, all_sets_with_groups=ramp or not U, size_of_a_holder_set=all(len(u) == N - T + 1 for u in U),
               distinct_holders=all(len(set(u)) == len(u) for u in U), range_of_holders=all(1 <= i <= N for u in U for i in u))
        if ramp:
            least, pairs, emb = listing(freeze(r), not s.keeps("each holder set once") and set(U) == set(every(N, N - T + 1)))
            s.need(hidden_sum_in_part_1=least[0] >= 1, hidden_sum_in_part_2=least[1] >= 1, hidden_piece_of_each_pair=pairs >= 1 or not U)
            s.base(emb <= 2**-15)
        else:
            s.need(width_in_part_1=lambda: precision(r, 0, s.keeps("repeats count")) <= 1, width_in_part_2=lambda: precision(r, 1, s.keeps("repeats count")) <= 1)
        if r["test"][0] == "matched":
            s.need(count_of_honest_signers=max(4, r["test"][4]) <= T - f, mean_of_the_table=abs(mean_score(r["test"][3]) + r["test"][1] / r["test"][2]) < 2**-45)
            s.base(T <= r["test"][5] and 2 * f < T and len(FOUR) == 20 * r["test"][3] + 2)

    def width(s, r, rule): return 8 * -(-r["N"] // 64) if rule is None or s.forms(rule) else 8
    def bits(s, r, S, rule="width of sets"): return le(sum(1 << j - 1 for j in set(S)) % 256**s.width(r, rule), s.width(r, rule))

    def expand(s, r, label, key, *parts, n):
        """F under a hidden key. With a PRF the key is hashed once more, under a label of its use. Noise keys and keys of signing are hashes already."""
        if not r["prf"]:
            return H(label, key, *parts, n=n)
        use = "" if label == "piece" and not s.forms("label of a piece key") or label == "noise" and not s.forms("labels of a noise key") else label
        again = label != "noise" or s.forms("second hash")
        return H("F", H(use, key, n=32) if again else key, *parts, n=n)

    def key(s, r, G, held, rule):
        label = "own-key" if rule == "place in the own key" else "group-key" if not r["prf"] or rule != "group in the noise key" or s.forms("labels of a noise key") else ""
        return H(label, s.bits(r, G, "width of names") if s.forms(rule) else b"", *(held[m] for m in np.flatnonzero(layout(freeze(r))[0][:, list(G)].all(1))), n=32)

    def piece(s, r, seed, salt, m): return drawn_once(*r["piece"], s.expand(r, "piece", seed, salt, le(m, 8), n=32))

    def noise(s, r, held, salt, j):
        G, var, n = draws(r)[j]
        var = var if s.forms("variance of the class") else next(v for L, v in r["classes"] if len(L[0]) == len(G))
        return drawn_once(*var, s.expand(r, "noise", s.key(r, G, held, "group in the noise key"), salt, le(j if s.forms("one list of places") else n, 8), n=32))

    def mask(s, r, key, lb, k): return wide("mask", s.expand(r, "mask", key, lb, le(k), n=32), b"", 1280)

    def commitment(s, view, j, fresh, val, r):
        """The digest of step 5. The padded form hashes the fresh bytes alone, and val travels under a pad."""
        at = 352 * grid(r)
        if not r["bare"]:
            return H("contribution", s.did, view, le(j), fresh)
        return H("bare", H("description", s.desc), view, le(j) if s.forms("bare: place") else b"", val[:at] if s.forms("bare: fraction") else b"",
                 val[at:] if s.forms("bare: image") else b"", fresh if s.forms("bare: fresh bytes") else b"")

    def identifier(s, desc, first, record):
        """The description stands here for its three places under the signature of step 8: entry, identifier and record."""
        return H("key-identifier", desc if s.forms("description in the identifier") else b"", record[:64] if s.forms("digest in the record") else b"", first, record[128:])


def by_class(r, k): return sum(b * comb(k - 1, a) * comb(r["N"] - r["T"] + 1 - k, 2 - a) for a, b in enumerate(r["beta"]))


def enrol(net, seed):
    out = b""
    for kind in ("sig", "kem"):
        net.sks[flow(32, kind, H(kind, seed, n=32))] = H(kind, seed, n=32)
        out += flow(32, kind, H(kind, seed, n=32))
    return out


@cache
def matrix(rho): return _mldsa.expand_a(ps, rho)
def unit(r): return pow(2, -grid(r), Q)
def pad_of(did, view, j, sd, n): return H("contribution-pad", did, view, le(j), sd, n=n)
@cache
def keygen_mask(stream): return unpack(H("fraction", stream, n=5632), 16), wide("image", stream, b"", 1536)


@cache
def group(record, hidden):
    """A record is the digest of the row, the digest of the description, pk, t0, the salt and the fraction."""
    pk = record[128:2080]
    a, t0 = matrix(pk[:32]), 4096 - unpack(record[2080:4576], 13)
    return dict(gid=H("group", record), pk=pk, a=a, t1=unpack(pk[32:], 10), t0=t0, salt=record[4576:4640], phi=unpack(record[4640:], 10), key=_steer.Key(ps, a, t0, hidden))


class Member(Role):
    """One run of key generation, then the signer that it leaves in memory. cheat holds the values that a corrupt party sends in place of its own."""

    def __init__(s, net, i, seed, r, corrupt=False, only=None):
        super().__init__(net, i, corrupt)
        s.i, s.seed, s.row, s.only, s.at, s.cheat, s.words, s.states, s.g = i, seed, r, only, 0, {}, {}, {}, None

    def signed(s, j, body): return H("entry", s.kid if s.at == 8 else s.named + s.view, le(s.at), le(j), body)

    def send(s, body):
        s.at, s.body = s.at + 1, s.cheat.get(s.at + 1, lambda x: x)(body)
        return dict(body=s.body, sig=s.net.sign(H("sig", s.seed, n=32), s.signed(s.i, s.body)))

    def again(s):
        """A cheater sends its last message anew."""
        s.at -= 1
        return s.send(s.body)

    @step("desc")
    def start(s, desc):
        r, N = s.row, s.row["N"]
        s.admits(r)
        s.ids, s.eks = cut(desc[64:], 32)[::2], cut(desc[64:], 32)[1::2]
        s.own = s.digest(r)
        s.need(digest_of_the_row=desc[:64] == s.own)
        s.base(s.at == 0 and len(desc) == 64 + 64 * N and desc[64 * s.i:64 * s.i + 64] == enrol(s.net, s.seed) and len(set(s.ids)) == len(set(s.eks)) == N)
        s.desc, s.run, (s.has, s.dealer, s.box) = desc, H("run", s.seed, s.fresh()), layout(freeze(r))
        s.view = H("description", desc if s.forms("description in the view") else b"")
        s.named = H("description", desc) if s.forms("description in the entries") else b""      # steps 1 to 7
        s.did = H("description", desc) if s.forms("description in the hashes") else b""      # digests of coins and seeds, pair keys, the salt, padded commitments and their pads
        s.coin, s.held = H("draw", s.run, b"coin", n=32), {m: H("draw", s.run, b"seed", le(m, 8), n=32) for m, d in enumerate(s.dealer) if d == s.i}
        s.held = s.cheat.get("seeds", lambda x: x)(s.held)
        s.others = [j for j in range(1, N + 1) if j != s.i]
        s.enc = {j: s.net.encaps(s.eks[j - 1], H("draw", s.run, b"kem", le(j), n=32)) for j in s.others}
        cts = b"".join(ct for ct, _ in s.enc.values())
        return s.send(H("coin-commitment", s.did, le(s.i), cts, s.coin) + cts)

    def length(s, j):
        r, val = s.row, 352 * grid(s.row) + 4416
        return [0, 32 + 32 * r["N"], 32 * sum(map(len, s.box[j].values())), 64 * s.has[:, j].sum(), 32, 64 + val * (not r["bare"]), 0, 32 + val * r["bare"], 0][s.at]

    @step("entries")
    def take(s, entries):
        s.base(0 < s.at < 9 and len(entries) == s.row["N"] and entries[s.i - 1]["body"] == s.body and (s.corrupt or all(
            len(e["body"]) == s.length(j) and s.net.valid(s.ids[j - 1], e["sig"], s.signed(j, e["body"])) for j, e in enumerate(entries, 1))))
        at, s.before, b = s.at, s.view, {j: e["body"] for j, e in enumerate(entries, 1)}
        s.view = H("view", s.view, *(e["body"] + e["sig"] for e in entries))
        try:
            return s.send([s.two, s.three, s.four, s.five, s.six, s.seven, s.eight][at - 1](b)) if at < 8 else s.nine()
        except Refused:
            s.at = 9      # the run ends
            raise

    def two(s, b):
        s.first, s.opening, s.pair = s.view, b, {}
        for j in s.others:
            got = s.net.decaps(H("kem", s.seed, n=32), cut(b[j][64:], 32)[s.i - 1 - (s.i > j)])
            s.pair[j] = H("pair", s.did, s.first, le(min(s.i, j)), le(max(s.i, j)), *((s.enc[j][1], got) if s.i < j else (got, s.enc[j][1])), n=32)
        return b"".join(xor(s.held[m], H("seal", s.pair[l], le(m, 8), n=32)) for l in s.others for m in s.box[s.i][l])

    def three(s, b):
        for d in s.others:
            at = 32 * sum(len(x) for l, x in s.box[d].items() if l < s.i)
            s.held |= {m: xor(x, H("seal", s.pair[d], le(m, 8), n=32)) for m, x in zip(s.box[d][s.i], cut(b[d][at:at + 32 * len(s.box[d][s.i])], 32))}
        return b"".join(H("seed-digest", s.did, s.first, le(m, 8), s.held[m]) for m in sorted(s.held))

    def four(s, b):
        mine = dict(zip(sorted(s.held), cut(b[s.i], 64)))
        s.base(s.corrupt or all(mine.get(m, x) == x for j in s.others for m, x in zip(np.flatnonzero(s.has[:, j]).tolist(), cut(b[j], 64))))
        return s.coin

    def five(s, b):
        r = s.row
        s.need(coins_open=all(H("coin-commitment", s.did, le(j), s.opening[j][64:], x) == s.opening[j][:64] for j, x in b.items()))
        x = H("salt", s.did, s.first, *b.values(), n=96)
        s.salt, s.rho = x[:64], x[64:]
        s.P = {m: s.piece(r, seed, s.salt, m) for m, seed in s.held.items()}
        s.net.pieces.update(s.P)
        sigma = sum((p for m, p in s.P.items() if s.dealer[m] == s.i), np.zeros(2816, np.int64))
        frac, img = sigma.copy(), image(matrix(s.rho), sigma % Q * unit(r) % Q)
        for j in s.others:
            a, c = keygen_mask(s.expand(r, "keygen-mask", s.pair[j], s.salt, n=32))
            frac, img = (frac + a, img + c) if s.i < j else (frac - a, img - c)
        s.val, s.sd, s.fourth = pack(frac, 10) * (grid(r) > 0) + pack(img % Q, 23), H("draw", s.run, b"sd", s.view, n=32), s.view
        s.val = s.cheat.get("val", lambda x: x)(s.val)
        return s.commitment(s.view, s.i, s.sd, s.val, r) + (b"" if r["bare"] else xor(s.val, pad_of(s.did, s.view, s.i, s.sd, len(s.val))))

    def six(s, b):
        s.bound = b
        return b""

    def seven(s, b): return s.sd + s.val * s.row["bare"]

    def eight(s, b):
        r, at = s.row, 352 * grid(s.row)
        val = {j: x[32:] if r["bare"] else xor(s.bound[j][64:], pad_of(s.did, s.fourth, j, x, len(s.bound[j]) - 64)) for j, x in b.items()}
        fits, short = all(s.commitment(s.fourth, j, x[:32], val[j], r) == s.bound[j][:64] for j, x in b.items()), all(unpack(v[at:], 23).max() < Q for v in val.values())
        s.need(**{"bare: test": fits, "bare: range": short}) if r["bare"] else s.base(fits and short)
        phi, a = sum(unpack(v[:at], 10) for v in val.values()) % 1024 if at else np.zeros(2816, np.int64), matrix(s.rho)
        t1, t0 = _mldsa.power2round((sum(unpack(v[at:], 23) for v in val.values()) - image(a, phi * unit(r) % Q)) % Q)
        s.record = (s.own if s.forms("digest in the record") else s.desc[:64]) + H("description", s.desc) + _mldsa.pk_encode(s.rho, t1) + pack(4096 - t0, 13) + s.salt + pack(phi, 10)
        s.kid = s.identifier(s.desc, s.first, s.record)
        sets = [S for S in s.only or every(r["N"], r["T"]) if s.i in S]
        if not sets:
            return b""
        mine, groups, F, maps = posterior(freeze(r), s.i)
        s.mine, s.X = mine, np.array([s.P[m] for m in mine], float).reshape(-1, 2816)
        h = F @ s.X + np.array([s.noise(r, s.held, s.salt, j) for j in groups]).reshape(-1, 2816)
        s.groups, s.h, s.noises = [draws(r)[j][0] for j in groups], h, h - F @ s.X
        s.Y = np.hstack([maps[0] @ h[:, :1280], maps[1] @ h[:, 1280:]])
        s.corrupt or s.net.estimates.update({(draws(r)[j][:2], x.tobytes()): x for j, x in zip(groups, h)})
        s.keys = {j: s.key(r, (s.i, j), s.held, "pair in the key of masks" if j != s.i else "place in the own key") for j in range(1, r["N"] + 1)}
        s.base(s.corrupt or passes(r, s.share(sets)[1]))
        return b""

    def nine(s):
        s.at, s.g = 9, group(s.record, hid(s.row))
        return True

    def share(s, sets):
        """D times the share and D times the rest, for each set. A number above N counts as a holder of each piece, as in the sum of section 1, but not on a row with weights, which counts as ShareAndRest does."""
        has, N, beta, count = s.has[s.mine], s.row["N"], s.row["beta"], lambda G, S: len(set(G) & set(S))
        W = np.array([scale(s.row) // (has[:, [j for j in S if j <= N]].sum(1) + sum(j > N and not beta for j in S)) for S in sets], float)
        if beta:
            acc = np.array([[beta[count(G, S) - 1] for G in s.groups] for S in sets], float) @ (s.h if s.keeps("draw by draw") else s.noises)
            if not s.keeps("draw by draw"):      # the classes of ShareAndRest
                acc += np.array([[by_class(s.row, k) for k in has[:, list(S)].sum(1)] for S in sets], float) @ s.X
        less = np.floor((scale(s.row) * acc + 2**19) / 2**20) if beta else np.rint(W @ s.Y)
        s.corrupt or s.net.less.update({(s.i, tuple(S)): x for S, x in zip(sets, less)})
        return W @ s.X, W @ s.X - less

    @step("name")
    def commit(s, name):
        r, g = s.row, s.g
        s.base(g and len(name) == 32 and name[:16] == g["gid"][:16])
        tk = s.expand(r, "token", s.keys[s.i], g["gid"], le(s.i), s.fresh(48), n=64)
        sd, y = H("seed", tk, n=48), [sample(32 * r["V"], r["V"], H("nonce", tk, le(k), n=32)) for k in range(r["K"])]
        cm = H("commit", g["gid"], le(s.i), sd)
        s.states[head(2, 0, name[16:]), cm] = dict(tk=tk, sd=sd, cm=cm, y=y)
        return dict(head=head(1, s.i, name[16:]), cm=cm, sw=b"".join(pack(cell(image(g["a"], v)) + pad(g["gid"], s.i, sd, k), BITS) for k, v in enumerate(y)))

    def pick(s, at, fits=lambda st: True):
        """A request that picks no state changes nothing, and one that picks a state uses it up."""
        mine = [k for k, st in s.states.items() if k[0] == at and fits(st)]
        if not mine:
            raise Refused("head")
        return s.states.pop(mine[-1])

    @step("head", "S", "cms", "total")
    def reveal(s, head, S, cms, total):
        r, g, T = s.row, s.g, members(S)
        word = s.words.get(g["gid"])
        s.base(word)
        s.need(approval_holds_a_set=word[1] or not r["named"], set_of_the_approval=word[1] in (None, tuple(T)))
        st = s.pick(head, lambda st: s.i in T and len(cms) >= 64 * r["T"] and cut(cms, 64)[T.index(s.i):T.index(s.i) + 1] == [st["cm"]])
        s.base(len(S) == s.width(r, "width of sets") and len(T) == r["T"] and len(cms) == 64 * len(T) and len(total) == 192 * BITS * r["K"])
        s.need(range_of_S=T[-1] <= r["N"])
        mu = _mldsa.message_hash(g["pk"], b"", word[0])
        ssid = H("session", g["gid"], mu, S, cms, total)
        s.states[ask(3, ssid), st["cm"]] = st | dict(T=T, mu=mu, ssid=ssid, cms=cms, total=total)
        return dict(head=ask(2, ssid, s.i), sd=st["sd"])

    @step("head", "seeds")
    def flag(s, head, seeds):
        st, r = s.pick(head), s.row
        s.base(len(seeds) == 48 * len(st["T"]) and all(H("commit", s.g["gid"], le(j), x) == c for j, x, c in zip(st["T"], cut(seeds, 48), cut(st["cms"], 64))))
        picks = picks_of(s.record, r, st["T"], st["mu"], st["total"], seeds)
        lb, (x, rest) = label(st["ssid"], picks), (v[0].astype(np.int64) for v in s.share([st["T"]]))
        bits = [0 if p is None else 1 if s.corrupt else s.accept(st, lb, k, times(p[3], rest)) for k, p in enumerate(picks)]
        s.states[ask(4, st["ssid"]), st["cm"]] = st | dict(picks=picks, lb=lb, x=x, bits=bits)
        return dict(head=ask(3, st["ssid"], s.i), bits=pack(bits + [0] * (-len(bits) % 8), 1))

    def accept(s, st, lb, k, v):
        r = s.row
        if r["test"][0] == "matched":
            pd = sample(2**31, 1, H("score-pad", st["tk"], lb, le(0), n=32))
            return matched(r, st["y"][k], v, sum(int(pd[4 * k + u]) << 14 * u for u in range(4)), int.from_bytes(H("coin", st["tk"], lb, n=8 * k + 8)[-8:], "little"))
        n, D = count_of_coins(r), scale(r) << grid(r)
        e = exponent(r, st["y"][k], v, D if s.keeps("D in e") else scale(r))
        step_, P = n if s.forms("places of coins") else 64, thresholds(denominator(r), n, spare(r))
        coins = [int.from_bytes(x, "little") for x in cut(H("coin", st["tk"], lb, n=8 * (step_ * k + n))[-8 * n:], 8)]
        passed = lambda count: e <= 0 or all(coins[m] < P[m] for m in range(count) if e >> m & 1)
        bit = int(passed(n if s.keeps("a coin for each bit") else 64) and (not s.keeps("top of e") or e < 2**n))
        if bit and not (passed(n) and e < 2**n):
            s.net.wrong.add((st["ssid"], k))
        s.net.rate.append((bit, min(1, np.exp(-exponent(r, st["y"][k], v, D) / denominator(r))), (wt(st["y"][k], v) + wt(v, v) / D) / sqrt(32 * r["V"] * wt(v, v))))
        return bit

    @step("head", "ks")
    def respond(s, head, ks):
        st, r = s.pick(head), s.row
        s.base(1 <= len(ks) <= 2 and rising(ks) and 0 <= ks[0] and ks[-1] < r["K"] and all(st["bits"][k] for k in ks))
        one = lambda k: st["y"][k][:1280] + times(st["picks"][k][3], st["x"][:1280] % Q) % Q * pow(scale(r) << grid(r), -1, Q) + sum(
            (1 if j > s.i else -1) * s.mask(r, s.keys[j], st["lb"], k) for j in st["T"] if j != s.i and j in s.keys)
        return dict(head=ask(4, st["ssid"], s.i), z=b"".join(pack(one(k) % Q, 23) for k in ks))


def head(at, j, x): return le(at, 1) + le(j) + x
def ask(at, x, j=0): return head(at, j, x)
def members(S): return [j + 1 for j in range(8 * len(S)) if int.from_bytes(S, "little") >> j & 1]
def label(ssid, picks): return H("label", ssid, *(b"\1" + p[2] if p else bytes(49) for p in picks))
@cache
def pad(gid, j, sd, k): return unpack(H("commit-pad", gid, le(j), sd, le(k), n=192 * BITS), BITS)
@cache
def steer(record, hidden, mu, w): return _steer.steer(group(record, hidden)["key"], mu, np.frombuffer(w, np.int64))


def picks_of(record, r, S, mu, total, seeds):
    gid, n = group(record, hid(r))["gid"], 192 * BITS
    return [steer(record, hid(r), mu, opened(unpack(total[n * k:n * k + n], BITS) - sum(pad(gid, j, x, k) for j, x in zip(S, cut(seeds, 48))), len(S)).tobytes()) for k in range(r["K"])]


class Verifier(Role):
    """It holds the row, the description and the public key in use, and gives the public key of a record with a certificate."""

    def __init__(s, net, r, desc, pk): super().__init__(net, "verifier"); s.row, s.desc, s.pk = r, desc, pk

    @step("record", "first", "sigs")
    def check(s, record, first, sigs):
        s.admits(s.row)
        s.need(digest_of_the_row=s.desc[:64] == s.digest(s.row))
        kid = s.identifier(s.desc, first, record)
        keys = cut(s.desc[64:], 32)
        s.base(len(s.desc) == 64 + 64 * s.row["N"] and len(set(keys[::2])) == len(set(keys[1::2])) == s.row["N"])
        s.base(len(record) == 8160 and record[:128] == s.desc[:64] + H("description", s.desc) and len(sigs) == s.row["N"])
        s.need(key_in_use=record[128:2080] == s.pk, all_certify=all(s.net.valid(vk, x, H("entry", kid, le(8), le(j), b"")) for j, (vk, x) in enumerate(zip(cut(s.desc[64:], 32)[::2], sigs), 1)))
        return record[128:2080]


class Coordinator(Role):
    """It holds no secret. Each method takes replies as (link, message), and gives the next request."""

    def __init__(s, net, r, record): super().__init__(net, "coordinator"); s.row, s.record, s.g, s.blamed = r, record, group(record, hid(r)), None

    def start(s, S, msg):
        s.S, s.nm, s.mu = list(S), s.net.rng.bytes(16), _mldsa.message_hash(s.g["pk"], b"", msg)
        return dict(name=s.g["gid"][:16] + s.nm)

    def heard(s, replies, at, x):
        fits = lambda j, l, m: m and (l == j or not s.keeps("links of replies")) and (m["head"] == head(at, j, x) or not s.keeps("heads of replies"))
        got = [next((m for l, m in replies if fits(j, l, m)), None) for j in s.S]
        if None in got:
            raise Refused("silence")
        return got

    def blame(s, bad):
        if bad := [j for j, x in zip(s.S, bad) if x]:
            s.blamed = bad[0]
            raise Refused("blame")

    @step("replies")
    def committed(s, replies):
        replies = s.heard(replies, 1, s.nm)
        s.blame([(len(m["cm"]), len(m["sw"])) != (64, 192 * BITS * s.row["K"]) for m in replies])
        s.set, s.cms, s.total = s.bits(s.row, s.S), b"".join(m["cm"] for m in replies), pack(sum(unpack(m["sw"], BITS) for m in replies), BITS)
        s.ssid = H("session", s.g["gid"], s.mu, s.set, s.cms, s.total)
        return dict(head=ask(2, s.nm), S=s.set, cms=s.cms, total=s.total)

    @step("replies")
    def revealed(s, replies):
        replies = s.heard(replies, 2, s.ssid)
        s.blame([H("commit", s.g["gid"], le(j), m["sd"]) != cm for j, m, cm in zip(s.S, replies, cut(s.cms, 64))])
        s.seeds = b"".join(m["sd"] for m in replies)
        s.picks = picks_of(s.record, s.row, s.S, s.mu, s.total, s.seeds)
        return dict(head=ask(3, s.ssid), seeds=s.seeds)

    @step("replies")
    def flagged(s, replies):
        replies = s.heard(replies, 3, s.ssid)
        s.flags = [unpack(m["bits"], 1) for m in replies]
        s.blame([len(b) != -(-s.row["K"] // 8) * 8 or b[s.row["K"]:].any() for b in s.flags])
        s.ks = [k for k, p in enumerate(s.picks) if p and all(b[k] for b in s.flags)][:2]
        return dict(head=ask(4, s.ssid), ks=s.ks)

    def combine(s, k, z):
        u, w1, ct, c = s.picks[k]
        return _steer.combine(ps, s.g["a"], s.g["t1"], w1, ct, c, (z + u - times(c, s.g["phi"][:1280]) * unit(s.row)) % Q)

    @step("replies")
    def responded(s, replies):
        replies = s.heard(replies, 4, s.ssid)
        s.blame([len(m["z"]) != 3680 * len(s.ks) or unpack(m["z"], 23).max() >= Q for m in replies])
        for n, k in enumerate(s.ks):
            if sig := s.combine(k, sum(unpack(m["z"], 23)[1280 * n:1280 * n + 1280] for m in replies)):
                s.last = k
                return sig
