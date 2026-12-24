"""Robust Serac (proofs/serac-robust.md, sections 3 and 6): four moves, each with its rule dropped and under all rules.

Run:  python3 attacks-serac-robust.py   (about four minutes)

The parties are those of variants/names_serac_inputs.py, at full size: four holders, of which holder 3 is corrupt beside a lying coordinator.
Set-up, key generation, the gates of batches, folds and signatures are ideal there. Parts 3 and 4 play one step on these parties, and count on
values how often it must run. Part 4 scales the noise down, and checks the rule that carries the count to full noise on two scales. Part 5
counts in the same way for the base, where two releases on one nonce have new noise (security/randomness-seeds.md). Both counts have their
control in variants/moulin_cores_toy.py, where a response on a nonce that serves once leans along no shift.
"""
import importlib
import sys
from math import exp
from pathlib import Path

import cryptography  # noqa: F401 (the modules of ../variants need these)
import numba  # noqa: F401

import _mldsa65 as M

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "variants"))
globals().update({k: v for k, v in vars(importlib.import_module("names_serac_inputs")).items() if not k.startswith("_")})

good, rng = [], np.random.default_rng(1)
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(bool(ok))

def both(move, rule, refusal, runs=1):
    """Plays that work with the rule dropped and under it, and whether the named test refuses each of the latter."""
    nets = [[World(i, drop) for i in range(runs)] for drop in ([rule], [])]; won = [sum(bool(move(n)) for n in x) for x in nets]
    return won, won == [runs, 0] and all(refusal in {x[2] for x in n.refused} for n in nets[1])


# 1. With the rule dropped, a prover forms the claim that an account names from what it holds.
plain = Holder.account.__wrapped__
@step("kind", "name", "what?", "rows?")
def account(s, kind, name, what=None, rows=None):
    if kind == "claims" and not s.keeps("sent values"):
        t = held(s.tal, name)
        for w in what: e = cut(t["atts"][w[1]], w[3]); t.setdefault("sent", {}).setdefault(w, (e, s.at(t["kid"])(e)))
    return plain(s, kind, name, what, rows)
Holder.account, cut = account, lambda a, p: ("at", p, p + 1, rows(a)["q"])


def unsent(net, S, blocks, count):
    """Two honest signers get different tops. A block that one opens with the cheater shows its values under this challenge. The signature
    on an account of one row tests guesses at the point of the other, which the small gap between both values fixes."""
    c, out = net.lead, {}
    for _ in range(9):
        a = atts(c, S)[0]; top(c, a); kit = c.kit(S); tops = {j: made_up(c, a, j) for j in S if j != 3}; j, l = tops
        if M.ntt(tops[j][1] - tops[l][1]).all(): break
    told, D, name, shown = {0: np.full(768, q // 2), 1: np.zeros(768, np.int64)}, FP.zero(1), ("refusals", (a,)), {}
    view = {j: c.att[a] | dict(c=x, Wt=W, psi=told, D=D, kit=c.stock[kit]) for j, (W, x) in tops.items()}
    for j, (W, x) in tops.items():
        d = H(c.att[a]["d"][0], W)
        for t in (0, 1):
            m = must(c.H[j].stage(al=a, **({"kit": kit} if t else {}))); d = H(d, kit) if t else d
            for b, (lo, hi), O in c.p.blocks(S, t):
                if b in blocks and set(O) == {j, 3}:
                    pad = stream(point(c, pairkey(c.kid, j, 3)), "q", hi - lo, spot(net, "low", d, t, b), j, 3, (c.kid, c.su))
                    own = (m[t, b] - (pad if j < 3 else -pad)) * Fq.inv(lag(Fq, 0, j, O)) % q; shown[lo] = j, join(c, ("at", lo, hi, low(view[j])), {j: own})
            c.H[j].take_stage(al=a, x=told[t], **({"D": D} if t else {})); d = H(d, told[t], None)
        must(c.H[j].refusals(als=(a,)))
    c.stock[kit]["st"] = ("spent",)
    for lo, (j, value) in shown.items():
        l, gaps = sum(tops) - j, []; L0, L3 = (int(lag(Fq, l, x, (0, 3))) for x in (0, 3)); three = point(c, rows(view[l])["q"])
        for p in range(lo, lo + 256):
            what = (("rows", 0, "q", p, p + 1),); sig = must(c.H[l].account(kind="claims", name=name, what=what)); e = cut(view[l], p); count["accounts"] += 1
            for g in sorted(range(-392, 393), key=abs):
                v = np.array([(L0 * (int(value[p - lo]) + 16 * g - int(told[p // 768][0])) + L3 * int(three[p])) % q]); count["guesses"] += 1
                if signed_by(c, l, sig, ("claims", name, what), {"q": ("cat", add(e, neg(("c", "q", v))))}): gaps.append(g); break
        out[lo // 256] = M.divide(np.array(gaps), tops[j][1] - tops[l][1])
    count["attempts"] += 1
    return out


def accounts_of_rows(drop):
    net, count = World(1, drop), Counter(); c = net.lead = liar(net)
    try: s2 = unsent(net, (1, 2, 3), (1, 2), count) | unsent(net, (1, 3, 4), (0,), count)
    except Event: return False, count, sorted({x for _, _, x in net.refused})
    A, rest = M.expand_a(c.rho), M.ntt(c.H[3].keys[c.kid]["t"].reshape(6, 256) - np.array([s2[i] for i in range(6)]))
    s1 = M.centre(M.intt(np.array([M.solve(A[:, :, x], rest[:, x])[0] for x in range(256)]).T))
    return M.forges(pk_of(c.rho, c.t1), s1, rng), count, []


shown, count, _ = accounts_of_rows(["sent values"]); kept, _, why = accounts_of_rows([])
check("1. accounts of values that were not sent: %d attempts, %d accounts and %d guesses give s2, and the key signs: %s; under the rule %s, refused by %s" % (
    count["attempts"], count["accounts"], count["guesses"], shown, kept, why), shown and not kept and why == ["sent values"])

# 2. The signed opening of one audit beside the signed points of another. The rule thins the signature on the opening alone.
sign_part = sys.modules["_names_serac_parties_sign"]; fields, seal_step, tested = audit_fields, Holder.seal.__wrapped__, Judge.ok
def thin(net, al, i, S, slot): return (al if on(net, "attempt in openings") else al[0], i if on(net, "index in openings") else 0, S, slot)
@step("al", "what")
def sealed(s, al, what):
    sign_part.audit_fields = thin if what == "opened" else fields
    try: return seal_step(s, al, what)
    finally: sign_part.audit_fields = fields
Holder.seal, Judge.ok = sealed, lambda s, keys, j, sig, tag, *x: tested(s, keys, j, sig, tag, *((thin(s.net, *x[0]),) + x[1:] if tag == "opened" else x))
names = ["attempt in openings", "index in openings"]; nets = [World(2, drop) for drop in (names, names[:1], names[1:], [])]; crossed = [bool(play(on_audit, "both")(n)) for n in nets]
check("2. two audits cross, and a judge names an honest holder: with neither attempt nor index in the signed opening %s, with the index %s, with the attempt %s, with both %s" % tuple(crossed),
      crossed == [True, False, False, False] and all("signed claim" in {x[2] for x in n.refused} for n in nets[1:]))


# 3. The mask of D as a summand of its row, beside an audit of the freed nonce.
def parts(number):
    """<c, u> and the squared length of c s1, from T(c) modulo P. Few pieces add small roundings, so both parts are fixed."""
    unit = GAIN << 17; v = min(((number << 17) % P + k * P for k in range(13)), key=lambda v: abs((v + unit // 2) % unit - unit // 2)); length = (v + unit // 2) // unit
    return ((((number - GAIN * length) % P << 17) + P // 2) // P + 2**16) % R17 - 2**16, length
def summand(net):
    c = liar(net)
    while True:
        a = atts(c)[0]
        if c.told(a, top(c, a)) and c.reply(a, 0, *c.stage(a, 0)): break
    x, D = c.stage(a, 1, c.kit(S3)); c.reply(a, 1, 0 * x, D); name = echoed(c, a); n = c.att[a]["items"][0]
    mask = join(c, c.att[a]["kit"]["r"], {1: must(c.H[1].claim(name=name, what=("summand", 0, "r")))})
    ka = sum(v["a"] for v in c.opening(atts(c, plan=[(n, None, None)])[0], 0).values()) % R17; x = {K * v % R17: v for v in range(-31, 32)}
    x, ch = np.array([x[v] for v in ka]), c.att[a]["c"]; nu = times(ch, c.key.s1)
    return parts(int(D[0] - mask[0]) % P) == (x @ nu, nu @ nu)
key = M.Key(rng); gam = sum(M.zmul(v, M.conjugate(v)) for v in key.s1)
def masked_value(pieces, hide):
    """A row on s1, half of c times its conjugate, T(c) less the known parts, and these parts of <c, u>. pieces counts the roundings that stay."""
    x, ch = rng.choice(63, (5, 256), p=MASS / MASS.sum()) - 31, M.sample_in_ball(rng.bytes(48)); known = rng.integers(0, R17, 256) * (pieces == 1)
    u = (sum(M.zmul(v, M.conjugate(s)) for v, s in zip(x, key.s1)) - known) % R17; square = M.zmul(ch, M.conjugate(ch))
    up = 330 * q * u + (u >> 16 if pieces == 1 else np.rint(u / R17 + rng.normal(0, (pieces / 12)**.5, 256)).astype(np.int64))
    return M.zmul(M.conjugate(ch), x).ravel(), square[:128], (int(ch @ up) + GAIN * int(square @ gam) + hide * int(rng.integers(P))) % P, int(ch @ known)
def exact(n, hide):
    m, _, T, known = zip(*(masked_value(1, hide) for _ in range(n))); y = (np.array([parts(v)[0] for v in T]) + known + 2**16) % R17 - 2**16
    return M.forges(key.pk, M.centre(M.solve(np.array(m), y)[0]).reshape(5, 256), rng)
def blurred(n, hide):      # many roundings blur the two parts, so Gamma joins the unknowns
    m, square, T, _ = map(np.array, zip(*(masked_value(1081575, hide) for _ in range(n)))); y = ((T + P // 2) % P - P // 2) / (330 * q)
    return M.forges(key.pk, np.rint(np.linalg.lstsq(np.c_[m, square], y, rcond=None)[0][:1280]).astype(np.int64).reshape(5, 256), rng)
(won, ok), found = both(play(summand), "whole rows", "whole rows", 4), [exact(1280, 0), blurred(1408, 0), exact(1290, 1), blurred(1448, 1)]
check("3. a row that is cut into its summands shows <c, u> and the length of c s1 on a nonce that an audit then shows: %d of 4 plays, and %d under the rule" % tuple(won), ok)
check("   on values: the key from 1,280 such attempts beside f cheaters %s, and from 1,408 with no cheater among 25 holders %s; with the mask hidden, from 1,290 %s and from 1,448 %s" % tuple(found), found == [True, True, False, False])


# 4 and 5. Releases on a nonce that a dead batch has shown, and pairs of releases on one nonce under new noise.
won, ok = both(play(dead_claims, "x"), "no claim on a nonce", "no claim on a nonce")
check("4. a claim of a dead batch shows a nonce, which then releases: %d of 1, and %d under the rule" % tuple(won), ok)
TW, hidden = np.exp(1j * np.pi * np.arange(256) / 256), (1.7 * STEP**2 + 32 * 1183**2)**.5
def ball(n):
    c = np.zeros((n, 256)); np.put_along_axis(c, np.argpartition(rng.random((n, 256)), 49)[:, :49], 1. - 2 * rng.integers(0, 2, (n, 49)), 1); return np.fft.fft(c * TW)
def least(dev, pairs):
    """Releases, in steps of 2^(1/4), after which least squares gives all of s1. A response less the centre of its nonce is c s1 plus noise."""
    s, above, below, n = np.fft.fft(key.s1 * TW), 0, 0, 0
    for e in range(8, 34):
        more = int(2**(e / 4) * 16) - n; C = ball(more) - (ball(more) if pairs else 0); n += more
        above = above + (C.conj()[:, None] * (C[:, None] * s + np.fft.fft(rng.normal(0, dev, (more, 5, 256)) * TW))).sum(0); below = below + (abs(C)**2).sum(0)
        got = np.rint((np.fft.ifft(above / below) * TW.conj()).real).astype(np.int64)
        if (got == key.s1).all(): return n if M.forges(key.pk, got, rng) else None
def counted(text, dev, pairs, near):
    a, b = (np.median([least(dev * (1 + pairs)**.5 / 2**e, pairs) for _ in range(5)]) for e in (11, 10)); full = np.log2(b * 2.**20)
    check("%s (deviation %.0f), scaled by 2^-11 and 2^-10: the key after %d and %d in the median, so after 2^%.1f at full noise by the square of the scale" % (text, dev, a, b, full), 2.8 < b / a < 5.7 and abs(full - near) < .6)
    return full
full = counted("   responses on known nonces, under the noise of f + 1 honest signers", hidden, 0, 30.6)
p = exp(-LEVEL / 2**41 * CIRCLE) * -np.expm1(-CIRCLE / 64) / (CIRCLE / 64); more = 1 + hidden**2 / (9 * STEP**2) / (1 - p)      # a known nonce leans -1 shift on a pass and p / (1 - p) on a refusal
check("   with the verdicts at a pass rate of %.2f a release tells %.1f times as much, which gives 2^%.1f (computed)" % (p, more, full - np.log2(more)), 3 < more < 3.6)
counted("5. pairs of releases on one nonce, under new noise of three honest signers with f = 1", hidden * 1.5**.5, 1, 31.2)
print("all checks hold:", all(good))
sys.exit(0 if all(good) else 1)
