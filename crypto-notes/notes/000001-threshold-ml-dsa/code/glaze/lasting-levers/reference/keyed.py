"""The keys of the tests."""
from pools import *
import glaze_groups as G

RHO, RAW = b"\1" * 32, open(J.HERE + "/glaze-centred-reduced.bin", "rb").read()


def group(r, s, threshold, per_block):
    """The public part. The tests change the threshold and the size of a block after the name of the steering is formed."""
    A = J.matrix(r, RHO)
    t = (np.array(J.times(A, s[:r.l])) + s[r.l:]) % J.q
    pk, sn = RHO + pack((t + 4095) >> 13, 10), bytes([r.number]) + J.D("steer-name", r.record, J.G("basis", RHO, RAW).read(64), bytes(64))
    r.chain, r.comb, r.T, r.Kb = J.TABLE[r.number][15], J.TABLE[r.number][17], threshold, per_block
    r.record = r.record[:32] + le(threshold, 8) + r.record[40:136] + le(per_block, 8) + r.record[144:]
    return Named(row=r, rho=RHO, pk=pk, A=A, t0=(t + 4095) % 8192 - 4095, u0=None, g=J.G("pool-group", pk).read(64), raw=RAW, F=J.File(RAW, A), sn=sn)


def five(threshold, per_block=4):
    r = J.Row(207)
    pieces, _, keys, kappa = J.deal(r, bytes(32))
    g = group(r, np.array(pieces).sum(0), threshold, per_block)
    return g, [Named(i=i, set=range(5), row=r, g=g.g, share=np.array(x), rest=np.array(x), scale=1, kappa=kappa[i], pairs=[keys[min(i, j), max(i, j)] for j in range(5)]) for i, x in enumerate(pieces)]


def on_groups(members, fresh):
    c = G.Class([148], sorted([G.mask(range(7)), G.mask(members)]))
    record, stores, shares, s = G.deal(c, b"\5" * 64, fresh, members, under=RHO)
    kid, r, out = G.H("id", record).read(64), c.rows[0], []
    _, sid, salt = G.read(record, kid, b"\5" * 64)
    g = group(r, s, 7, 2)
    for i in members:
        by, held = J.cut(stores[i][:32 * (c.N - 1)], 32), J.cut(stores[i][32 * (c.N - 1):-112 - 640 * r.l], 32)
        rest, share = G.Party(c, i, sid, salt, held[0], held[1:]).rest(members), G.centred(c.D * G.lagrange(i, members) % G.PP * shares[i]).reshape(-1, N)
        by.insert(i, G.H("own", kid, le(i, 2), b"".join(by)).read(32))
        out.append(Named(i=i, set=members, row=r, g=g.g, share=share, rest=rest, scale=c.D, kappa=G.check(r, rest, c.D), pairs=by))
    r.level, r.window = 0, P
    return g, out


def listed(byte):
    """Row 211 on the first deal for N > T that passes."""
    import keys
    r = J.Row(211)
    for first in range(4):
        seed = J.D("deal-list", bytes([first]) + byte * 31, r.record, le(127, 4))
        s, held, D = keys.big(r, seed, range(7))
        kappa = [J.key_check(r, rest, D) for _, rest in held]
        if None not in kappa:
            break
    g, pair = group(r, s, 7, 2), lambda i, j: J.H("test-pairs", seed, le(min(i, j), 8), le(max(i, j), 8)).read(32)
    r.level, r.window = 0, P
    return g, [Named(i=i, set=range(7), row=r, g=g.g, share=keys.centred(share), rest=rest, scale=D, kappa=kappa[i], pairs=[pair(i, j) for j in range(10)]) for i, (share, rest) in enumerate(held)]
