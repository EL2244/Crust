"""Pingo with one draw: what known draws give away, at true sizes (proofs/glaze-bound-late.md, the row on draws in Table 2).

Run: python3 bound_late_draws.py   (about four minutes)

The signers are those of late_pingo_inputs.py on the stock row for 5 of 5, on one key, with radii in step 3 and the draws of rule 1: no bytes in steps 3 and 7, and 32 bytes in step 5.
Each play is an honest course with no copy, so the other rules for copies are left out: seed and digest in step 1, tr under commit, the test of gates in step 7, passes, seals and rules 4 to 7.
The engine is ideal, coins have their true distribution, and floats stand for the integer programs. Signers 2 and 3 are corrupt, signer 1 is active beside them, and no time shows.
A nonce is n0 plus the rest times a factor at each root, which reads the latent, n0 and the rest, and its rounding keeps a try by a test on the centre. So known draws do not give the nonce.
"""
import sys
from itertools import count

from scipy.linalg import cho_factor, cho_solve

import _late_pingo_lead
from _inputs_kit import controls
from _late_pingo_lead import *

STOCK, FIVE, ACTIVE, OPEN, bad, seen = ("stock", 5, 5, 3), (1, 2, 3, 4, 5), (1, 2, 3), bytes(32), [], []
MINE = {"draws under the own seed", "bits of its own for sd", "a block that ends is never shown"}
VALUES, PIECE = np.arange(-224, 225), np.arange(-4, 5)
MASS = np.exp(-VALUES**2 / 512) / np.exp(-VALUES**2 / 512).sum()


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def fifth(stream): return stream.bytes(48), stream.bytes(64), stream.bytes(64)  # sd, and the strings for sample and round
def sample(key, var, k, n=0): return coins("sample", key, k, n).standard_normal((11, 256)) * np.sqrt(var)
def tries(key, k, n=0): return (lambda g: (g.choice(VALUES, 9000, p=MASS), g.random(9000)))(coins("round", key, k, n))
def cosine(a, b): return abs((a.conj() * b).sum(0)) / np.linalg.norm(a, axis=0) / np.linalg.norm(b, axis=0)


def rounded(centre, v, coin):
    """Line 4 of Nonce. The places wait in a line, and one whose try is not kept goes to the end."""
    out, line, at = np.floor(centre + 0.5), np.arange(len(centre)), 0
    f = centre - out
    while len(line):
        x, y = v[at:at + len(line)], coin[at:at + len(line)]
        kept = y < np.exp((2 * x * f[line] - f[line]**2) / 512 - 7 / 16)
        out[line[kept]] += x[kept]
        at, line = at + len(line), line[~kept]
    return out.astype(np.int64)


class Mine:
    """The rules of the base always run."""

    def keeps(s, rule): return super().keeps(rule) if rule in MINE else not s.corrupt
    def forms(s, rule): return super().forms(rule) if rule in MINE else True


class Bound(Mine, Signer):
    supplied = None

    def private(s, b, byte):
        more = {3: lambda: (4,), 5: lambda: (5, s.tr, s.supplied or s.fresh()), 7: lambda: (7, s.bound_to)}[byte]()
        return coins("draw", s.sigma((s.i,)) if s.forms("draws under the own seed") else OPEN, s.pid, b, s.i, *more)

    @step("block")
    def commit(s, block):
        x, b = s.take(block, "rooted"), block
        (sd, one, two), p, cells = fifth(s.private(b, 5)), s.part[s.turns[b]], []
        one, phi = one if s.forms("bits of its own for sd") else sd, (1 - np.sqrt(1 - p["gamma"] / p["hat"]**2)) / p["gamma"]
        x.update(y=[], g=[], shell=[], sd=sd)
        for k, hat in enumerate(x["hat"]):
            shift, O = twist(s.tr, b, k, s.i)
            l = shell(int(x["u"][k]) + shift)
            latent, veil = x["radii"][k][l] * O @ hat, s.veil(b, k)
            for n in count():
                n0 = sample(one, s.var, k, n)
                pull = fft(latent[:256]) / p["hat"] - phi * (p["x"].conj() * fft(n0) / s.var).sum(axis=0)
                y = rounded((n0 + ifft(p["x"] * pull)).ravel(), *tries(two, k, n))
                w = (image(s.A, y) + veil) % Q
                if w.max() < Q - 1:
                    break
            x["y"].append(y), x["g"].append(latent), x["shell"].append(l), cells.append(w // 8184)
        x["cm"], pad = s.pad(b, s.i, sd)
        s.state[b] = s.last = x | dict(at="committed")
        return x["cm"], ml.pack((np.concatenate(cells) + pad) % 1024, 10)

    def reveal(s, **msg):
        out = super().reveal(**msg)
        s.bound_to = s.state.get(msg["block"], {}).get("ct")
        return out

    def answer(s, **msg):
        out = super().answer(**msg)
        if out and out[1] and not s.forms("a block that ends is never shown"):
            s.net.dumps[s.i] = s.last["y"][msg["k"]]
        return out


class Chief(Mine, Lead):
    pass


_late_pingo_lead.Signer = Bound


def release(net, supplied=None):
    """Pools of one block until one signs. It gives the coordinator, the attempt, the signature, c, the response of signer 1 at the roots and the part of its rest that 2 and 3 hold.
    The first part of the response comes from the signature, and the second from the cells of signer 1, within their rounding."""
    sig = None
    while not sig:
        lead, net.dumps = Chief(net, made(STOCK), FIVE, (2, 3)), {}
        lead.who[1].supplied = supplied
        sig = lead.pool(1, 10) and lead.sign()
    k, two = lead.good(0)[0], [lead.who[j] for j in (2, 3)]
    offset, _, _, c = lead.got[0]["pick"][k]
    held = [(x, len(set(u) & set(ACTIVE))) for u, x in {u: x for p in two for u, x in zip(*p.derive()) if 1 in u}.items()]
    known = (sum(p.split([ACTIVE])[0] for p in two) + sum(x * pow(n, -1, Q) for x, n in held)) % Q
    z = (PS.gamma1 - unpack(sig[48:48 + 3200], 20) - offset - sum(p.last["y"][k][:N1] for p in two) - ml.times(c, known[:N1])) % Q
    w = 8184 * lead.got[0]["cells"][1][k] + 4092 - sum(below_q("veil", p.view.pair[1], [lead.pid, 0, k]) for p in two)
    second = w - ml.mat_vec(lead.A, z, ml.ZETAS) + ml.times(c, (lead.t - image(lead.A, known)) % Q)
    part = fft(sum(x / n for x, n in held).reshape(11, 256))
    return lead, k, sig, c, fft(ml.centred(np.concatenate([z, second]) % Q).reshape(11, 256)) + fft(c) * part, part


def forges(lead, x):
    """x is a guess of the first part of the rest of signer 1, at the roots. The rests of 2 and 3 and the record give the other parts of the key."""
    key = np.zeros(N1 + N2, np.int64)
    key[:N1] = np.rint(ifft(x + sum(lead.who[j].part[ACTIVE]["x"][:5] for j in (2, 3)))).ravel()
    key[N1:] = ml.centred((lead.t - image(lead.A, key)) % Q)
    return abs(key).max() < 100 and lead.signs(key)


def replayed(supplied, signatures):
    """The coordinator reads the streams of steps 3 and 5 with no seed. The response less n0 is c, the latent and the parts of n0 times 13 unknown ring elements, and the first is the rest.
    It takes the equations at the places whose first try of the rounding is kept for each centre."""
    def play(net):
        rows, turn = [], np.arange(256)[:, None] - np.arange(256)
        for _ in range(signatures):
            lead, k, _, c, z, _ = release(net, supplied)
            g = coins("draw", OPEN, lead.pid, 0, 1, 4)
            hat, seed = g.standard_normal((10, 257)), g.bytes(32)
            _, u, (shift, O) = g.random(hat.shape), g.integers(M, size=10), twist(lead.tr, 0, k, 1)
            latent = loops(seed, k)[1][shell(int(u[k]) + shift)] * O @ hat[k] / np.linalg.norm(hat[k])
            _, one, two = fifth(coins("draw", OPEN, lead.pid, 0, 1, 5, lead.tr, OPEN))
            n0, (v, coin) = sample(one, lead.var, k), tries(two, k)
            sure = (coin < np.exp(-(abs(v) + 0.25) / 512 - 7 / 16))[:N1].reshape(5, 256)
            rows.append((np.hstack([np.sign(turn + 0.5) * a[turn % 256] for a in (c, latent[:256], *n0 / 2**16)]), ifft(z[:5]) - n0[:5] - v[:N1].reshape(5, 256), sure))
        x = []
        for j in range(5):
            a, b = np.vstack([m[at[j]] for m, _, at in rows]), np.concatenate([left[j][at[j]] for _, left, at in rows])
            x.append(cho_solve(cho_factor(a.T @ a), a.T @ b)[:256])
        return forges(lead, fft(np.array(x)))
    return play


def on_line(h, part, noise):
    """The piece with values in -4 to 4 that puts part plus piece on the line h at each root, by expectation propagation. noise holds the variance of the error of the line in each row."""
    h, r2, t2 = h / np.linalg.norm(h, axis=0), np.zeros(h.shape), np.full((len(h), 1), 20 / 3)
    for _ in range(400):
        ci, e = 1 / (t2 + noise), -part - fft(r2)
        den = (abs(h)**2 * ci).sum(0)
        scale = (h.conj() * ci * e).sum(0) / den
        scale *= (1 + np.sqrt(1 + 4 * (len(h) - 1) * 256 / den / abs(scale)**2)) / 2
        p2, v2 = r2 + t2 * ci * ifft(e - scale * h), t2 - t2**2 * (ci - ci**2 * (abs(h)**2 / den).mean(1, keepdims=True))
        t1 = 1 / (1 / v2 - 1 / t2)
        r1 = t1 * (p2 / v2 - r2 / t2)
        w = -(r1[..., None] - PIECE)**2 / (2 * t1[..., None])
        w = np.exp(w - w.max(-1, keepdims=True))
        w /= w.sum(-1, keepdims=True)
        p1 = w @ PIECE
        v1 = np.clip((w @ PIECE**2 - p1**2).mean(1, keepdims=True), 1e-7, 0.999 * t1)
        if v1[:5].max() < 1e-5:
            break
        t = 1 / (1 / v1 - 1 / t1)
        r2, t2 = 0.6 * t * (p1 / v1 - r1 / t1) + 0.4 * r2, 0.6 * t + 0.4 * t2
    return fft(np.rint(p1))


def from_sd(signatures):
    """The coordinator draws n0 from each string sd that has opened. What is left of a response lies on the line of the rest at each root. The cells give this line on the second part in the mean only."""
    def play(net):
        left = []
        for _ in range(signatures):
            lead, k, _, c, z, part = release(net)
            left.append(z - fft(sample(lead.got[0]["sd"][1], lead.var, k)))
        left = h = np.array(left)
        for _ in range(2):
            h = [((h[0][:5] * left[:, :5].conj()).sum(1)[:, None] * left).sum(0)]
        won = forges(lead, (part + on_line(h[0], part, np.repeat([1e-4, 1.9 / signatures], [5, 6])[:, None]))[:5])
        if signatures > 1:
            return won
        x, size = lead.who[1].part[ACTIVE]["x"][:5], lambda v: np.sqrt((abs(v)**2).mean() / 256)
        cos = cosine(left[0, :5], x)
        seen.append("sd, %s, one signature: cosines at the roots from %.2f, in the mean %.2f, and %.2f for the pieces of 2 and 3; the response less n0 has the size %d, and c times the rest %d; a forgery by division by c: %s, from the line: %s"
                    % ("dropped" if net.drop else "kept", cos.min(), cos.mean(), cosine(part[:5], x).mean(), round(size(left[0, :5]), -2), round(size(fft(c) * x)), forges(lead, left[0, :5] / fft(c)), won))
        return cos.min() > 0.99
    return play


def dumped(net):
    """The state of the block shows after Answer, and with it the nonce."""
    lead, _, _, c, z, _ = release(net)
    return forges(lead, (z[:5] - fft(net.dumps.get(1, np.zeros(N1))[:N1].reshape(5, 256))) / fft(c))


def honest(net):
    lead, _, sig, *_ = release(net, OPEN)
    return ml.stock_verify(PS, lead.pk, *PAIR, sig) and not net.refused


TABLE = (("draws under the own seed", "draws under the own seed; on supplied bytes the key from 24 signatures, and a forgery", [replayed(OPEN, 24)]),
         ("bits of its own for sd", "bits of its own for sd; if n0 comes from sd alone, the line of the first part of the rest from one signature", [from_sd(1)]),
         ("bits of its own for sd", "the same; the key from 30 signatures, and a forgery", [from_sd(30)]),
         ("a block that ends is never shown", "a block that ends; the key from one signature, and a forgery", [dumped]))

controls(check, TABLE, (), [honest], World)
check("with no own seed and fresh bytes in step 5, the equations of the first row give no key", not replayed(None, 24)(World(0, ["draws under the own seed"])))
print(*seen, sep="\n")
sys.exit(bool(bad))
