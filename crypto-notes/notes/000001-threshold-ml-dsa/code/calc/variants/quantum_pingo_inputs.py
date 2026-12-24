"""Pingo's forms on paper against quantum queries, as parties that take messages and make the tests of Table A (proofs/pingo-quantum-database.md).

Run: python3 quantum_pingo_inputs.py   (about a minute)

Keys, points, nonces, masks, the relation and locks have their true sizes. The KEM, the identity keys and the engine are ideal, SHAKE256 stands for all hashes, floats
for the integer programs and a counter for time. The plain version keeps the relation of the late-binding form. Tests of the bases always run, and each named rule is
dropped in turn. All queries are classical.
"""
import re
import sys
from math import log

from _inputs_kit import controls
from _quantum_pingo import *
from _shared_lack import high, low, totals

RAMP5, RAMP7, STOCK, FOUR, FANO = ("ramp", 5, 5, 3), ("ramp", 5, 7, 5), ("stock", 5, 5, 3), ("four sets", 5, 5, 3), ("Fano plane", 5, 7, 3)
FIVE, bad, signed = (1, 2, 3, 4, 5), [], []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def play(line, C=(), move=lambda *a: None, won=lambda z: True, code="padded", ask={}, extra={}, **change):
    def run(net):
        z = Scene(net, line, C, code, **change)
        return z.make(move, ask, extra) and won(z)
    return run


def at(name, change, shown=False): return lambda z, now, sent, views: change(z, views if shown else sent) if now == name and (views is not None) == shown else None
def whole(z): return sum({u: p for r in z.good for u, p in zip(*r.drawn)}.values())
def true_key(z): return bool((image(z.taker.A, (whole(z) - z.taker.phi) // (1024 if z.taker.ramp else 1)) == z.taker.t).all())
def spoiled(z): return not (image(z.taker.A, whole(z) // (1024 if z.taker.ramp else 1)) == z.taker.t).all()


def honest(line, S, count, code="padded", **change):
    """Key generation, a load from the string, and whole sessions. A stock verifier takes each signature, and refuses it on another message."""
    def run(net):
        z, done = Scene(net, line, (), code, **change), 0
        if not z.make() or not true_key(z):
            return False
        for _ in range(count):
            lead = Chief(net, z.key, S)
            sig = lead.pool(16, 6) and lead.sign()
            done += bool(sig and z.taker.verify(signature=sig, pair=PAIR) and not z.taker.verify(signature=sig, pair=OTHER))
        signed.append(done)
        return done == count and {x[2] for x in net.refused} <= {"base V5"}
    return run


# Table A: pairs
@lru_cache(None)
def sums(line): return totals(line[3], ROWS[line][3], ROWS[line][7] / 10**4, margin(ROWS[line][7] / 10**4))
def lack(line, level, chain): return max(high(u, level / 100) + low(v, level / 100, chain) for u, v in sums(line))
def paired(line, level, chain): return play(line, (1, 3), won=lambda z: lack(line, level, chain) > 2.0**-65, level=level, chain=chain)


def room(level, word_of=None):
    """The word of the last case, whether its rounding meets a tie, and its distance from the window in nats."""
    (v0, v1), mid = window(dict(level=level)), (sum(window(dict(level=word_of or level))) / 2 + 4096 - 128) / 256
    word = 256 * round(mid)
    return word, mid % 1 == 0.5, min(word - (v1 - 1), v0 + 8192 - (word + 255)) * STEP


def premises(line, level, chain):
    (v0, v1), (word, tie, gap) = window(dict(level=level)), room(level)
    return (chain <= 21 and word < 8192 and not tie and gap > 7.3 and chain * log(2) + 7.3 < (8192 + v0) * STEP and 8192 * STEP - 7.3 > v1 * STEP
            and 2.0**72 * (1 + 1e-5) * (1 + 2.0**-42) * lack(line, level, chain) <= 0.262)


def stalls(where, version):
    """All parties are honest, on a listed pair. The play wins if no key is made, taken or loaded."""
    def run(net):
        z = Scene(net, RAMP5, version=version, level=148, chain=13)
        return not (z.make() and Chief(net, z.key, FIVE).up) and {x[1] for x in net.refused} == {where}
    return run


def under(net):
    """All signers are honest. The coordinator scores blocks until a total lies under the window of the pair, by less than 200 units, and calls this attempt."""
    z = Scene(net, STOCK, level=238, chain=16)
    z.make()
    lead, (v0, _) = Chief(net, z.key, FIVE), window(z.d)
    lead.pool(16, 6)
    b, k = next((b, k) for b in range(16) if lead.scored(b) for k, pick in enumerate(lead.got[b]["pick"]) if pick and v0 - 200 < (lead.coins[b, k] + sum(lead.got[b]["scores"][k])) % 2**13 < v0)
    return lead.call(b, k)[0]


# Table A: the hour
def held(how=lambda z, sent: None, line=RAMP5, **more):
    """The coordinator holds round 5 back. The play wins if a verifier takes the key and two hours lie between the last opening and the first request that a run takes."""
    def hold(z, sent):
        z.start = z.net.now
        how(z, sent)
        z.net.now = z.start + 2 * HOUR
    return play(line, (1,), at("closes", hold), lambda z: z.net.now - z.start >= 2 * HOUR, "hour", **more)


def strays(z, sent):
    for _ in range(3):
        z.net.now += 2300
        [r.hand("opens", digests=z.wire["opens"]) for r in z.good]


def late_word(z, sent):
    z.net.now += 2 * HOUR - 60
    [r.delivered() for r in z.good]


def refused_first(change):
    def move(z, sent): z.first = [r.hand("closes", **change(sent)) for r in z.good]
    return play(RAMP5, (1,), at("closes", move), lambda z: z.first == [None] * 4, "hour")


def in_time(net):
    """Openings leave over half an hour, and round 5 comes 55 minutes after the first one."""
    z = Scene(net, FOUR, (), "hour")
    z.gap = 450
    return z.make(at("closes", lambda z, sent: setattr(z.net, "now", z.good[0].opened + 3300))) and true_key(z) and z.good[4].opened - z.good[0].opened == 1800


def first_or_last(i):
    """Openings leave over 40 minutes, only the clock of party i is true, and round 5 comes 61 minutes after the last opening. True if no key is taken."""
    def run(net):
        z = Scene(net, FOUR, (), "hour")
        z.gap = 600
        return not z.make(at("closes", lambda z, sent: (net.back.update({j: 2 * HOUR for j in FIVE if j != i}), setattr(net, "now", net.now + 3660))[1])) and net.refused[-1] == (i, "closes", "hour")
    return run


def mixed(net):
    """Party 2 has the one true clock. The premise gives it the build with the hour."""
    z = Scene(net, RAMP5, (1,), "hour")
    net.met.add("hour at the true clock")
    z.codes[2] = "bare" if "hour at the true clock" in net.drop else "hour"
    return z.make(at("closes", lambda z, sent: (net.set_back([2, 3, 4, 5], 2 * HOUR), setattr(net, "now", net.now + 2 * HOUR))[1]))


# Padded rounds
def no_key_needed(z):
    """A signature whose response is the nonce alone."""
    v, pair = z.taker, (b"", b"not approved")
    for _ in range(20):
        y = z.net.rng.integers(-400000, 400000, N1)
        w1 = ml.decompose(PS, ml.mat_vec(v.A, y % Q, ml.ZETAS))[0]
        ctilde = hashlib.shake_256(ml.message_hash(v.pk, *pair) + ml.w1_encode(PS, w1)).digest(48)
        sig = st.combine(PS, v.A, v.t1, w1, ctilde, ml.sample_in_ball(PS, ctilde), y % Q)
        if sig:
            return ml.stock_verify(PS, v.pk, *pair, sig)
    return False


def shift(z, sent):
    """The cheater adds a vector to its image, behind a new commitment in the padded rounds."""
    r = z.runs[0]
    r.op = r.op[:3520] + ml.pack((unpack(r.op[3520:], 23) + 3000000) % Q, 23)
    sent[0] = r.sent = sent[0][0], xor(r.op, r.cover(1, r.sd, len(r.op))[1])


TABLE = (("own line", "a pair of the own line; that of another gives a lack above 2^-65", [paired(STOCK, 96, 12), paired(FANO, 121, 13)]),
         ("one pair", "level and chain as one pair; a raised level on the printed chain gives the same", [paired(STOCK, 238, 14), paired(RAMP5, 148, 12), paired(FANO, 209, 13)]),
         ("own line, one pair", "the list; a higher level with a longer chain gives the same", [paired(STOCK, 500, 15), paired(RAMP5, 400, 14)]),
         ("list in round 1", "the list in round 1; honest parties make no key", [stalls("one", PLAIN), stalls("one", LATE)]),
         ("list at a start", "the list at a start; no party loads the key", [stalls("load", PLAIN), stalls("load", LATE)]),
         ("list at a verifier", "the list at a verifier; it refuses the key", [stalls("take", PLAIN), stalls("take", LATE)]),
         ("window from the pair", "the window from the pair; the locks open on a total under it", [under]),
         ("form from the code", "no form in a request; a key is taken after two hours", [held(ask=dict(form="bare"))]),
         ("hour", "the hour; the same", [held(), held(line=FOUR)]),
         ("own clock", "no time in a request; the same", [held(extra=dict(closes=dict(now=600)))]),
         ("true clock", "one true clock, a premise; the same, with all clocks set back", [held(lambda z, sent: z.net.set_back([r.i for r in z.good], 2 * HOUR))]),
         ("hour at the true clock", "the hour at the party with this clock, a premise; the same", [mixed]),
         ("time before the opening", "the time is read at the opening; the same, on a late word of the coordinator", [held(late_word)]),
         ("set once", "it is set once; the same, on repeats of round 4", [held(strays)]),
         ("whole request", "the time is read on the whole request; the same, on early first bytes", [held(lambda z, sent: [r.head(first=sent[0][:64]) for r in z.good])]),
         ("refusal ends", "a refusal ends the run; a key is taken after a refused request", [refused_first(lambda x: dict(strings=[bytes(len(x[0]))] + x[1:])), refused_first(lambda x: dict(strings=x, more=1))]))
IDLE = (("one pair", "one pair, against the printed level on a longer chain", [paired(STOCK, 173, 16), paired(RAMP5, 107, 13)]),)
HONEST = (honest(RAMP5, FIVE, 2, level=148, chain=13), honest(RAMP5, FIVE, 2, level=171, chain=14), honest(STOCK, FIVE, 2, level=238, chain=16), honest(FANO, (1, 2, 4, 6, 7), 2, level=209, chain=15),
          honest(RAMP7, (1, 2, 4, 5, 7), 2, version=LATE, level=96), honest(FOUR, FIVE, 2, version=LATE, level=184, chain=14), honest(("ramp", 7, 10, 4), (1, 3, 4, 6, 7, 8, 10), 1, version=LATE, level=221, chain=15),
          honest(("covering", 7, 10, 7), (1, 2, 4, 5, 7, 9, 10), 1, level=224), honest(RAMP5, FIVE, 2, "hour"), honest(FOUR, FIVE, 2, "bare"), in_time)
UNDER_ALL = (("one true clock, at the first or at the last party to open, refuses round 5 after 61 minutes", [first_or_last(1), first_or_last(5)]),
             ("in padded rounds on masked sums one cheater spoils a key", [play(RAMP5, (1,), at("four", shift), spoiled)]))

if __name__ == "__main__":
    controls(check, TABLE, IDLE, HONEST, Clocked)
    for text, plays in UNDER_ALL:
        seen = [bool(p(Clocked(i))) for i, p in enumerate(plays)]
        check("under all rules, %s: %d of %d" % (text, sum(seen), len(seen)), all(seen))
    pairs = [(x, *y) for x in LISTS for y in sorted(LISTS[x])]
    cut = [(round(100 * float(a)), int(b)) for a, b in re.findall(r"\| (\d\.\d\d), (\d+), [^|]*$", (Path(__file__).absolute().parent / "pingo_quantum_cut.out").read_text(), re.M)]
    check("the lists hold the pairs for one bit that pingo_quantum_cut.py prints, static and under falls", cut[:16] == list(ONE_BIT) and len(cut) == 32 and all(y in LISTS[x] for x, y in zip(ROWS, cut[16:])))
    check("all %d listed pairs meet the premises, with no tie and w at most 0.262; controls 4.45, 22 and 1.85, 14 fail" % len(pairs),
          all(premises(*x) for x in pairs) and not premises(("covering", 9, 13, 9), 445, 22) and not premises(("ramp", 5, 9, 3), 185, 14))
    short = [room(level, PAIRS[x][0])[2] for x, level, _ in pairs if level != PAIRS[x][0]]
    print("with the last case of the printed pair the room is under 7.3 nats at %d of %d raised pairs, and %.2f at the least" % (sum(x <= 7.3 for x in short), len(short), min(short)))
    print("raised pairs that keep the printed chain: %d" % sum(level != PAIRS[x][0] and chain == PAIRS[x][1] for x, level, chain in pairs))
    print("log2 of the lack in the plays on pairs:", [round(float(np.log2(lack(*x))), 1) for x in ((STOCK, 96, 12), (FANO, 121, 13), (STOCK, 238, 14), (RAMP5, 148, 12), (FANO, 209, 13), (STOCK, 500, 15), (RAMP5, 400, 14))])
    print("log2 of the lack at the printed pairs: %.1f to %.1f" % (lambda x: (min(x), max(x)))([np.log2(lack(x, *PAIRS[x])) for x in ROWS]))
    print("signatures that a stock verifier accepted: %d" % sum(signed))
    sys.exit(1 if bad else 0)
