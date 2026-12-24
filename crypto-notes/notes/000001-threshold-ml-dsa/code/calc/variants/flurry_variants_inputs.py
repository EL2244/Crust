"""Forms of Flurry, among them the counted budget of proofs/flurry.md (Section 7): processes that take messages and follow the rules of each form, and plays against those rules.

Run:  python3 flurry_variants_inputs.py   (about four minutes)

Five places, T = 3, on specs/reference/flurry.py. Pieces, shares, nonces, masks and signatures have their real sizes, and the ML-DSA-65 verifier of a library judges each signature on a message.
The budget is 4,000 in place of the row's (5,800 on the narrower rows, 33 sessions if it is counted). G is SHAKE256, pair keys are drawn, and the proof system is ideal. Hosts have no caches, caps, rates or clocks, and the coordinator does not decode copies.
In most plays the coordinator lies, or a party lies to an honest one. Others use lost, repeated or changed messages, restarts, moves, other texts or forms, a second requester, a known or repeating source of random bytes, or no fault at all. A play reads messages, ledgers (which are public), a known source, the witnesses that the ideal proofs show, and what corrupt parties hold. A party that falls shows its history, with the nonces that it has erased.
It copies or patches honest processes, the network and the honest coordinator to play such events, returns, other builds, retries, a fixed coin and a failed session, and reads their hidden values only to judge. A forgery is a signature on a message that no honest party approved.
"""
import math
import sys

from _flurry_variants_names import *


def runs(text, f, gated=0):
    def run(net):
        w = World(net, f, counted=True); lead = Lead(w); k = lead.key(gated=gated)
        twice = lambda S: lead.sign(k, S) or lead.sign(k, S)
        ok = [len(k.D) == N, certified(net, f, k, k.D), twice((1, 2, 3)), twice(ALL)]
        if w.f.cancel: ok += [all(lead.cancel(lead.begin(k, (2, 3, 4))) for _ in range(4)), twice((2, 3, 4))]
        if gated: z = lead.begin(k, (1, 2, 3, 4)); ok += [lead.slow(z), lead.end(z)]
        lead.refill(k, 1, ALL, int(min(lead.copy[x].min() for _, x in k.site.values())) // 2)
        ok.append(twice((1, 2, 3, 4)))
        if w.f.names:
            z = lead.begin(k, (2, 3, 4)); w.answer(z)
            ok.append(all(((sum(F.below_q(w.ask(z, i, "copies", l=l)) for i in z.S) - SCALE[l] * sum(z.z.values())) % Q == 0).all() for l in (1, 2, 3)))
            z = lead.begin(k, (2, 3, 4)); w.combine = lambda z: False; ok.append(lead.end(z) is False)  # all signers are asked for proofs
        print("%s: %d of %d steps pass; names: %s; refusals: %s" % (text, sum(map(bool, ok)), len(ok), lead.named or "none", sorted({r for _, _, r in net.refused}) or "none"), flush=True)
        return all(ok) and not net.refused and not lead.named
    return run


def named(how):  # an honest coordinator names party 5, or a pair that holds it
    net = Net(7); w = World(net, LN if how in ("response", "nonce") else LS, (5,)); lead = Lead(w)
    if how in ("every", "late", "keys"): w.P[5].lie = cheat(w, how, {})
    k = lead.key()
    if how == "response": w.P[5].lie = dict(z=lambda z: bytes(3680)); lead.sign(k, (1, 2, 5))
    if how == "nonce": w.P[5].lie = dict(nonce=lambda *x: nonce(k.row, k.kid, 5, bytes(64))); all(lead.token(k, 5) for _ in range(20))
    return lead.named
def escapes(how, tries):  # one false offer of four
    w = World(Net(8), LS, (5,)); lead = Lead(w); w.P[5].lie = cheat(w, how, {})
    return sum(bool(lead.vet(5)) for _ in range(tries)), len(lead.named)
def silent():  # gated: one signer among exactly T, or among T + 1, never drops
    out = []
    for S in ((1, 2, 5), (1, 2, 3, 5)):
        w = World(Net(9), LX, (5,)); lead = Lead(w); out.append(lead.cancel(lead.begin(lead.key(gated=1), S), lost=(5,)))
    return out
def averaged(masked, sessions):
    """17 of 25 with 16 corrupt places, on floats and one polynomial: least squares on the nine honest responses, with their masks or without. Gives the coefficients found."""
    rng, tw = np.random.default_rng(5), np.exp(1j * np.pi * np.arange(256) / 256)
    up, down = lambda a: np.fft.fft(a * tw), lambda a: np.real(np.fft.ifft(a) / tw)
    lam = np.array([(-1) ** (i - 1) * math.comb(9, i) for i in range(1, 10)])
    s, num, den = np.rint(rng.normal(0, 12.8 * math.sqrt(50) * 3, 256)), 0, 0
    for _ in range(sessions):
        c = np.zeros(256); c[rng.choice(256, 49, replace=False)] = rng.choice([-1, 1], 49)
        r = rng.normal(0, 12.8 * math.hypot(1, 7, 49, 346, 1682), (9, 256)) + lam[:, None] * np.rint(down(up(c) * up(s)))
        seen = r.sum(0) if masked else (lam[:, None] * r).sum(0) / (lam ** 2).sum()
        num, den = num + np.conj(up(c)) * up(seen), den + np.abs(up(c)) ** 2
    return int((np.rint(down(num / den)) == s).sum())


good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
if __name__ == "__main__":
    TABLE, IDLE = TABLE_A + TABLE_B + TABLE_C, IDLE_A + IDLE_B + IDLE_C
    controls(check, TABLE, IDLE, [runs("built form", b""), runs("counted", LC), runs("cancelling", LX), runs("cancelling and options, gated", form("cancel", "mu", "givers", "c"), 1),
                                  runs("spot checks and options", form("mu", "givers", "c", kappa=4)), runs("narrower rows", form(rows=1)), runs("identifiable abort", LN)])
    for f, text in ((b"", "built form"), (LC, "counted"), (LX, "cancelling")):
        w, k = lone(Net(1), f); drain(w, k)
        check("control, %s: one honest signer serves %d sessions and spends %.2f of B" % (text, k.n - 1, k.leak.max() / B), 0.5 < k.leak.max() / B <= 1)
    got = [named(h) for h in ("every", "late", "keys", "response", "nonce")]
    check("control: names for false offers, a false kept offer, a false subkey, a false response and a false nonce: %s" % got, got == [[5], [5], [(5, 2)], [5], [5]])
    w, k = lone(Net(2), LN, ALL); got = [certified(w.net, LN, k, v) for v in (ALL, LONE, (1,) * N)]
    check("control: with identifiable abort a verifier takes the vouches of all makers; of T; one vouch five times: %s" % got, got == [True, False, False])
    (a, x), (c, y) = escapes("first", 80), escapes("mute", 80)
    check("limit, under all rules: one false offer of four is kept in %d of 80 batches and named in %d; with silence after other picks, kept in %d and named in %d" % (a, x, c, y), 8 < a < 32 and a + x == 80 and 8 < c < 32 and y == 0)
    check("limit, under all rules: refunds beside one silent signer among T; among T + 1: %s" % silent(), silent() == [False, True])
    a, c = averaged(False, 12000), averaged(True, 12000)
    check("what an unmasked response costs: after 12,000 sessions at 17 of 25, %d of 256 coefficients show, and %d with masks" % (a, c), a == 256 and c < 20)
    print("%d plays in %d rows that work, on %d rules, and %d idle rows" % (sum(len(r[2]) for r in TABLE), len(TABLE), len({x for r in TABLE for x in r[0].split(", ")}), len(IDLE)))
    sys.exit(0 if all(good) else 1)
