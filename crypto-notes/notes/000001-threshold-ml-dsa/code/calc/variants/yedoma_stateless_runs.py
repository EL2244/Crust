"""Yedoma with no state on its tables of inputs: runs with no rule dropped, under an honest coordinator unless said (Lemma 3 of proofs/exact-stateless.md).

Run: python3 yedoma_stateless_runs.py        (about four minutes)
The parties are those of yedoma_stateless_inputs.py: four holders on real seeds and points, with one leader and one slot. Holder 1 is corrupt. The dealer, its links and the signatures on reports are ideal.
The network answers at once or never, and the coordinator runs one session at a time. Runs at full size sign for OpenSSL's ML-DSA-65 verifier. The others run at the small size, for the verifier of the toy.
A run ends well if it gives the signature of the standard's signer on the first fixed nonce that passes, names no honest party and stops once at most.
"""
from cryptography.hazmat.primitives.asymmetric import mldsa

from yedoma_stateless_inputs import *

fine = lambda play: lambda n: not play(n)
def full(msgs, k, **more):
    def run(n):
        w = World(n, size="full", cheat=more.get("cheat")); w.silent = more.get("silent", w.silent); ms = [formatted(m, c) for m, c in msgs]; [w.approve(m) for m in ms]
        for j in more.get("lost", ()): ask = w.h[j].ask; w.h[j].ask = lambda ask=ask, h=w.h[j], **r: (w.count % 97 < 4 and h.forget(), ask(**r))[1]
        o = Chief(w, me=2, calm=more.get("calm", False), order=more.get("order")); sig = o.sign(ms, k); key = mldsa.MLDSA65PublicKey.from_public_bytes(w.pub.pk)
        for (m, c), M in zip(msgs, ms): key.verify(sig[M], m, c or None)
        good = all(sig[M] == w.stock(M) for M in ms) and o.named | o.owes == set(more.get("out", ())) and o.calm == more.get("calm", False) and o.stops == len(more.get("out", ())); Node.all.clear(); WIRES.clear(); RECORDS.clear(); return good
    return run
def roles(M, version="one"):
    def run(n):
        out = set()
        for me, order, k, calm in ((2, (1, 2, 3, 4), 1, True), (3, (4, 3, 2, 1), 2, False), (4, (2, 3, 4), 3, False)): w = World(n).approve(M, version=version); o = Chief(w, me=me, order=order, calm=calm, version=version, seed=k); out.add((o.sign([M], k).get(M), o.seen["low"].tobytes(), not o.named))
        return len(out) == 1 and next(iter(out))[::2] == (w.stock(M, version), True)
    return run
def together(n): w = world(n, TWO, LOW, SHORT); s = Chief(w, me=2).sign([TWO, LOW, SHORT]); return all(s.get(M) == w.stock(M) for M in (TWO, LOW, SHORT))
def lapsed(n):      # approvals lapse while accounts run
    w = World(n, cheat=lie("fetch", "w")).approve(TWO); keep = {j: w.h[j].approved for j in w.all}; w.silent = lambda j, b: setattr(w.h[j], "approved", {} if b["step"] in ("prove", "hold", "tags") else keep[j])
    o = Chief(w, me=2); return o.sign([TWO]).get(TWO) == w.stock(TWO) and o.named == {1} and not o.owes - {1}
def lying(cheat, silent=lambda: None, **more):
    """A run beside this lie. It counts only if the lie has changed a message."""
    def run(n):
        hits = []
        def watched(name, x): y = cheat(name, x); hits.append(flat(x) != flat(y)); return y
        return not chief(watched, silent(), **more)(n) and any(hits)
    return run
HONEST = (("three coordinators with other leaders, senders, checks and numbers of attempts open one low part and give one signature, on messages with refusals, short lines, a count, Band and short pages", [roles(M) for M in (TWO, LOW, ZED, SHORT, OUT, BAND)] + [roles(TWO, "pages")]),
          ("three messages in a session; a holder with no memory; a silent holder; a coordinator whose own application does not approve", [together, fine(chief(lazy=(3,))), fine(chief(silent=lambda j, b: j == 1)), fine(chief(approve=(1, 3, 4)))]),
          ("approvals that lapse during accounts or come late", [lapsed, late_release] + [fine(chief(approve=(2, 3), late=(4,), soon=x, order=(4, 1, 2, 3), tries=9)) for x in (True, False)]),
          ("under a corrupt coordinator nobody passes on a changed message of an honest leader, lists of another size or with a stranger are refused, and the digest of a chain gives the same entries", [changed_list, odd_lists, by_digest]),
          ("the key is taken on four true reports", [lambda n: taken(lambda w, t: (w.pub.pk, rep(w, w.kid, t.question)))(n)]),
          ("false points, dealings, values of checks and tests, proofs and points of accounts", [lying(x, calm=i == 18, order=(3, 2, 1, 4) if i == 27 else (1, 2, 3, 4)) for i, x in enumerate(LIES)] + [lying(lie("band"), M=BAND)]),
          ("messages of another form, a lie after silence, and a report beside a false point name the cheater", [lying(lie(*x, how=lambda x, k=k: x[:k]), M=M, out=(1,)) for x, k, M in ((("z",), 1, TWO), (FETCH, 1, TWO), (("band",), 0, BAND))]
           + [lying(lie("fetch", "w"), once_silent, out=(1,)), lying(join(lie("fetch", "w"), both_ways), late_hold, order=(3, 2, 1, 4), out=(1,))]),
          ("cookies on facts that the cheater keeps back", [lying(strip(lambda k: type(k) is tuple and k[0] == "count"), more=((OUT, (1, 2, 3)),)), lying(strip(lambda k: type(k) is tuple), more=((OTHER, (1, 2, 3)),), tries=4, limit=9000)]))
FULL_RUNS = [full([(b"one", b"")], 2, calm=True), full([(b"one", b""), (b"1", b"seed")], 2, silent=lambda j, b: j == 1, order=(4, 3, 2, 1)), full([(b"two", b"")], 2, cheat=lie("fetch", "w"), lost=(3,), out=(1,))]
if __name__ == "__main__":
    check("full size: %d runs (calm; two messages beside a silent party; a liar and lost memory) give the standard's signatures, which OpenSSL accepts" % len(FULL_RUNS), all(run(net_of(i, ())) for i, run in enumerate(FULL_RUNS)))
    for text, runs in HONEST: good = sum(bool(run(net_of(i, ()))) for i, run in enumerate(runs)); check("small size, %d of %d runs end well: %s" % (good, len(runs), text), good == len(runs))
    check("each rule that these runs meet stands in a row of yedoma_stateless_inputs.py", MET <= {r for x in TABLE + IDLE for r in x[0].split(", ")})
    print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
