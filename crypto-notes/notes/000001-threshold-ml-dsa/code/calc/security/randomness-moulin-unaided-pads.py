"""Unaided Moulin: the bytes under the pads of the engine in a batch of 32 attempts, and the PRF stream behind them.

Run: python3 randomness-moulin-unaided-pads.py   (about eight minutes and 6 GB; needs a C compiler)
It serves the price of Claim 2 in security/randomness-moulin-unaided-graupel.md.
Part 1 counts by the specifications. The pad labelled prep covers the key step (section 4.2 of moulin-unaided-engine.md) and the
openings of rounds 4 to 11 (its Table 6, as moulin/counts.py sums it). A party reads one stream for each other signer, by the rule
of section 2 of moulin-unaided.md: whole bytes for each try, and a try at or above the modulus is dropped. The pads labelled
nonce-pad and check, which the proofs under copies and for adaptive corruption both read, are counted beside it.
Part 2 runs honest batches on the second program (code/moulin/unaided/reference) and counts the bytes that party 1 sends under prep
and reads from the streams of these labels. The lattice engine runs among 3 signers. Among 9 the plain engine stands in, which has
the same openings and no key step. The figures for 17 and 67 signers are the count of part 1.
Control: a stream that is only as long as the padded fields must miss the runs.
"""
import runpy
from collections import Counter
from math import sqrt
from pathlib import Path

from _mldsa65 import report
from _moulin_unaided_plays import WHOLE, Group, P, each as each_run

ATTEMPTS, DEGREE, KEY_BITS = 32, WHOLE.plain.N, 77
PRIMES = [int(p) for p in WHOLE.ring.PRIMES[:3]]
openings = runpy.run_path(str(Path(__file__).resolve().parents[1] / "moulin" / "counts.py"), run_name="counts")["batch_openings"]


def stream(count, m):
    """The mean and the variance of the bytes read for count values modulo m."""
    bits = (m - 1).bit_length()
    size, keep = (bits + 7) // 8, m / 2**bits
    return count * size / keep, count * size**2 * (1 - keep) / keep**2


def counted(live):
    """By label: the padded bytes that leave, and the mean and variance of the stream for one peer."""
    n = round(openings(ATTEMPTS, live / ATTEMPTS))
    return {"key step": (DEGREE * KEY_BITS / 8, *map(sum, zip(*(stream(DEGREE, p) for p in PRIMES)))),
            "openings": (n * P.bit_length() / 8, *stream(n, P)),
            "nonce-pad": (0, *stream(2816 * live, P)), "check": (0, *stream(3, P))}


print("1. by the specifications, with no void attempt")
C = counted(ATTEMPTS)
padded, each = (C["key step"][k] + C["openings"][k] for k in (0, 1))
print(f"   a value modulo P takes {stream(1, P)[0]:.2f} bytes of stream, and a coefficient of the key step {C['key step'][1] / DEGREE:.2f}")
print(f"   under the pad prep: key step {C['key step'][0]:,.0f} B, {openings(ATTEMPTS):,.0f} openings {C['openings'][0]:,.0f} B, together {padded / 1e6:.2f} MB")
print(f"   stream for one peer: key step {C['key step'][1] / 1e6:.2f} MB, openings {C['openings'][1] / 1e6:.2f} MB, together {each / 1e6:.2f} MB")
for T in (3, 17, 67):
    more = C["nonce-pad"][1] + C["check"][1]
    print(f"   {T} signers: {(T - 1) * each / 1e6:.0f} MB of stream under prep, {(T - 1) * more / 1e6:.1f} MB more under nonce-pad and check")

READ, plain_prf, plain_uniform = Counter(), WHOLE.encoding.PRF, WHOLE.encoding.Stream.uniform


def prf(key, purpose, *parts):
    s = plain_prf(key, purpose, *parts)
    if purpose in ("prep", "nonce-pad", "check") and parts[0] == 1:  # zero-shares name the pair first, and coins use other labels
        s.tag = ("key step" if parts[2] == 2 else "openings") if purpose == "prep" else purpose
    return s


def uniform(s, n, m):
    before = s.pos
    out = plain_uniform(s, n, m)
    READ[getattr(s, "tag", None)] += s.pos - before
    return out


WHOLE.channel.PRF = WHOLE.lattice.PRF = prf
WHOLE.encoding.Stream.uniform = uniform


def batch(T, lattice):
    group = Group(WHOLE, "pads %d" % T, T, T)
    while group.name is None:
        s = group.open_keygen().run()
        group.name = s.out[0] if s.passed() else None
    READ.clear()
    s, sent = group.open_batch(list(range(1, T + 1)), ATTEMPTS, lattice), Counter()
    while (r := s.round()) is not None:
        for field, kind in (("Ko", "key step"), ("open", "openings")):
            sent[kind] += len(s.sent[r][1].get(field, b""))
        s.step()
        del s.sent[r], s.got[r]  # the messages of a round that has ended
    assert s.passed(), s.aborts
    return len(group.coord.batches[s.out[0]].att), sent, {k: v / 2 for k, v in READ.items() if k}  # both ends of a pair read its stream


print("2. runs of the second program, at party 1")
RUNS = ((3, True), (9, False))
for (T, lattice), (live, sent, read) in zip(RUNS, each_run([lambda r=r: batch(*r) for r in RUNS], 1)):
    C = counted(live)
    print(f"   {T} signers, {'lattice' if lattice else 'plain'} engine, {live} attempts not void")
    for k in read:
        mean, dev = (T - 1) * C[k][1], sqrt((T - 1) * C[k][2])
        print(f"      {k}: read {read[k]:,.0f} B, count {mean:,.0f} +- {dev:,.0f}" + (f"; sent {sent[k]:,} B, count {C[k][0]:,.0f}" if sent[k] else ""))
        assert 0 <= sent[k] - C[k][0] < 8 and abs(read[k] - mean) <= 4 * dev + 1e-6 * mean  # each of 8 rounds fills its last byte
    total, short = sum(read[k] for k in sent if k in read), (T - 1) * sum(sent.values())
    report("control", f"a stream as long as the padded fields, {short / 1e6:.1f} MB, against {total / 1e6:.1f} MB read", abs(short / total - 1) < 0.01,
           ("meets the run", "misses the run"))
