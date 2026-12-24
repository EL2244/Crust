"""The stateless signer on the Gyre circuit, on messages (proofs/stateless.md, Tables A to E).

Run:  python3 stateless_gyre_inputs.py   (about ten minutes)

The code that stateless_gyre_full.py runs at full size runs here on two coefficients and a field of degree 2 (in one play and its control, 1), among four, six or seven parties (in one play, three). Two lines near the end are at full size.
Part 1 holds honest runs (those beside cheaters are in stateless_gyre_robust.py). Part 2 plays moves of a lying coordinator, of cheaters and of the network. The output counts the plays
of each row that work with its rules dropped and under all rules. Part 3 lists drops under which the same moves gain nothing, two of them under another reading of labels.

Real: the circuit modulo q, sharings from seeds, sumchecks, tags, cookies and the honest coordinator, all on messages. Labels that read a view take kd and the version through it, as in section 2 and Table B.
Ideal: the dealer and identity signatures. SHAKE256 stands for F, G and the MACs. A challenge has two small coefficients, and a signature counts if the steps of Verify accept it on two coefficients.
At this size a plain search finds the key or a forgery from the public key. No play uses one, and a row shows only that its move works.
"The key" is computed from messages and the records of corrupt parties, and compared with the true one. "No signature comes" is read after a fixed number of ticks of the network. Under all rules
the same run signs within them, or the record is refused. Cheaters time some moves by the requests that the honest coordinator has open, which the network sees.
Six rows and one idle row are beside the tables. They play a scalar form, which _stateless_gyre_scalar.py describes, on its last openings alone; the step in the tag of an opening is played there.
"""
import sys

from _stateless_gyre_scalar import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def told(n):
    """Attempts run from the last to the first, and transcripts or states stand for the cookies."""
    n.born(yes=MANY)
    m, (sig, a, _) = next((m, x) for m in MANY for x in [sign(n, m)] if x[1] >= 2)
    [x.restart() for x in n.P.values()]
    runs = {b: Run(n, m, b) for b in range(a + 2, -1, -1)}
    [r.to(14) for r in runs.values()]
    runs[a].rej = {j: {b: dict(start=None, rounds=runs[b].back[j], cookie=None) if j % 2 else dict(start=runs[b].known[j], rounds=runs[b].back[j][runs[b].known[j][0]:], cookie=None) for b in range(a)} for j in n.all}
    return runs[a].end() == sig and not n.refused


def void(n, how):
    """A first attempt that the circuit voids on true values: four zero squares, four zero cubes, or too few slots."""
    n.spare = 0 if how == "slots" else None
    n.born(*(7, 2) if how == "cubes" else (4, 1))
    n.plant = 1 - np.isin(np.arange(n.p.inputs), dict(squares=np.arange(4), cubes=n.p.bits + np.arange(4), slots=[n.p.inputs - 1])[how])
    sig, _, runs = sign(n)
    return len(runs[0]["T"]) == (2 if how == "squares" else 5) and n.signed(M, sig)


def both(n): out = Lead(n.born()).run(M, M2); return all(n.signed(m, out[m][0]) for m in (M, M2))
def bits(n): n.size = cache(lambda k: Size(False, 200)); return n.signed(M, sign(n.born())[0])      # both masks from bits and trits, as at N = 13


def narrower(n): n.code = TWO; return n.signed(M, sign(n.born())[0])      # the second version of the plays signs for the same verifier


def in_blocks(n):
    """The last openings of the scalar form give the block, attempt and response that the seeds and the key give in the clear."""
    blocks(n)
    def clear(m):
        c, seeds = n.P[1].setting(n.key["kd"], b"", m, {}), n.key["seeds"]
        for block, k in ((b, k) for b in range(9) for k in range(4)):
            label = (c["ver"], c["kd"], c["mu"], block)
            y, ch = nonce(n, c, label, k)
            z = (y + n.p.turn(ch, n.key["s1"])) % Q
            if G("ideal bit", seeds, label, k)[0] % 2 and passes(z):
                return block, k, z
    return all(plain(scalar_sign(n, m)) == plain(clear(m)) for m in MANY[:20]) and not n.refused


def beacon(n):
    n.code = GATED
    n.born(yes=())
    [(x.approve(n.key["kd"], b"beacon", b"round 7"), x.release(n.key["kd"], b"round 7")) for x in n.P.values()]
    return n.signed(b"round 7", sign(n, b"round 7", b"beacon")[0], b"beacon")


def foreign(*more):
    """The second record of the play on records, under all rules, at full size. An attempt passes, and the answer tells if a valid signature comes of it.
    With a secret of the stranger's own the hints pass their bound. On two coefficients they cannot, and Verify accepts such a triple by chance."""
    n = World(0, full=True)
    true_ = n.born(yes=()).key
    n.key = n.deal(b"stranger", like=true_, keep=("rho", "t", *more))
    [x.approve(n.key["kd"], b"", M) for x in n.P.values()]
    sig, a, _ = sign(n)
    return None if a is None else n.signed(M, sig)


def windowed(count):
    """The last step of the plays on R at full size, with no protocol: the wrong coefficients of s2 by least squares, from c s2 in windows of 16 values."""
    rng = np.random.default_rng(count)
    s2, A, y = rng.integers(-4, 5, (256, 6)), np.zeros((256, 256)), np.zeros((256, 6))
    for k in range(count):
        C = centre(by(sample_in_ball(rng.bytes(48)), np.eye(256, dtype=np.int64).ravel())).reshape(256, 256).T
        A, y = A + C.T @ C, y + C.T @ (C @ s2 - rng.integers(0, 16, s2.shape) + 7.5)
    return int((np.rint(np.linalg.solve(A, y)) != s2).sum())


def two(f, *a): return [lambda n: f(n, *a)] * 2


K, S2, NO, NAMED = "the key", "a second signature", "no signature comes", "an honest party is named"
TABLE = [("dealer", "the link of the dealer, under one word of the caller: " + NO, two(stalls, "once")), ("dealer, form kd", "the link of the dealer, with a kd that it forms: " + NO, two(stalls, "stranger")), ("form kd", "it forms kd: " + NO, two(stalls, "first")),
         ("form kd, new kd", "with the refusal of a held kd: " + NO, two(stalls, "late")), ("kd hashes", "kd covers the hashes of seeds: " + NAMED, two(stalls, "anew")),
         ("enough", "enough parties: " + NO, two(stalls, "enough")), ("digest", "the digest of the store, after one flipped bit in a seed: " + K, two(flipped)), ("distinct keys", "distinct identity keys: honest parties take a record whose key the cheater holds", two(seeds, "keys")),
         ("caller parties", "the list from the caller: honest parties take a record whose key the cheater holds", two(seeds, "copy")), ("caller f", "f from the caller: " + K, two(falsely, "f")),
         ("cookie kd, cookie key", "cookies name kd, under a key of the record: " + S2, two(again, "record"))]
TABLE += [(r, "%s: a forgery" % r, two(forged, h)) for r, h in (("approved", "none"), ("approval kd", "kd"), ("context", "context"), ("mu", "mu"))]
TABLE += [(r, "%s: the value of a round opens early" % r, two(early, h)) for r, h in (("gate", "none"), ("gate message", "other"))]
TABLE += [(r, "%s (%s): %s" % (r, h, S2), two(again, h)) for r, h in (("version", "say"), ("attempt low", "low"), ("asked, void cookie", "word"), ("memory names", "memory"), ("memory names", "state"))]
TABLE += [(r, "%s: %s" % (r, K), two(behind, h)) for r, h in (("keep tested", "kept"), ("step", "step"), ("pass view", "memory"), ("cookie view", "view"), ("cookie mac", "mac"), ("cookie step", "end"), ("cookie names step", "later"), ("cookie names view", "moved"), ("entry fields", "fields"),
                                                             ("view values", "values"), ("check A", "A"), ("check B", "B"))]
TABLE += [(r + " " + k, "%s %s: %s" % (r, k, K), two(twice, h) + two(crossed, h) * (r == "view" and h in ("code", "kd"))) for r, k, h in (("label", "mu", "msg"), ("label", "version", "code"), ("view", "mu", "msg"), ("view", "version", "code"), ("view", "kd", "kd"), ("view", "attempt", "a"))]
TABLE += [("label kd", "label kd, on a second deal with one new seed: " + K, two(redealt)), ("label attempt", "label attempt: " + NO, two(stalls, "label")), ("label place", "label place: " + K, two(same))]
TABLE += [(r, "%s: %s" % (r, K), two(bare, h)) for r, h in (("zero", "none"), ("zero place", "place"), ("zero terms", "terms"), ("zero number", "number"))]
TABLE += [("mask place", "mask place: differences of hidden products", two(bare, "mask")), ("label kind, zero number", "the kind in a label, with the number of the term of a zero, at four parties: hidden bits of R", two(bare, "kind")),
          ("pass first", "earlier passes come before a report of tags: the top 15 bits of R, and from four attempts the key", two(reported)),
          ("asked", "the answer asked for: the top 15 bits of R, and from four attempts the key", two(reported, "asked"))]
TABLE += [(r, "%s: %s" % (r, K), two(unsound, h)) for r, h in (("range", "range"), ("check C", "skip"), ("cover", "cover"), ("window", "window"), ("distinct", "distinct"), ("plain window", "plain"), ("gamma view", "gamma"),
                                                              ("numbers", "numbers"), ("chain values", "chain"), ("provers", "provers"), ("ends tags", "tags"), ("ends count", "count"), ("ends own", "own"),
                                                              ("ends fit", "fit"), ("product", "product"), ("sum", "none"))]
TABLE += [("chain sum", "nu in the chain, at seven parties with K of degree 1: " + K, two(matched))]
TABLE += [(r, "%s: %s" % (r, K), two(published, h)) for r, h in (("proof masks", "none"), ("mask whole", "whole"), ("mask view", "view"), ("mask lists", "lists"), ("mask prover", "prover"), ("mask number", "number"))]
TABLE += [(r, "%s: %s" % (r, K), two(shown, h)) for r, h in (("blinds", "blinds"), ("own proof", "own"), ("proof tags", "tags"), ("proof tag view", "tag view"), ("tag lists", "tag lists"), ("signature", "signature"),
                                                            ("signed view", "signed view"), ("signed lists", "signed lists"), ("vanish", "vanish"), ("vanish proof", "vanish proof"), ("vanish end", "vanish end"),
                                                            ("vanish whole", "vanish whole"))]
TABLE += [("ends proofs", "proofs in the tag on ends: " + K, two(guessed))]
TABLE += [(r, "%s: %s" % (r, K), two(falsely, h)) for r, h in (("others", "others"), ("open tags", "tags"), ("open count", "count"), ("open tag view", "view"), ("tag ends", "ends"))]
TABLE += [("copy equal", "the copy of an opening is equal: " + K, two(copied))]
TABLE += [(r, "%s: the mask of a failed attempt opens" % r, two(failed_mask, h)) for r, h in (("open tags", "tags"), ("verdict", "say"))]
TABLE += [(r, "%s: %s" % (r, S2), two(again, h)) for r, h in (("open tags", "psi"), ("void checked", "void"), ("check A", "A"), ("check B", "B"), ("rejections", "none"), ("rejection mac", "mac"),
                                                             ("rejection read", "transcript"), ("cookie fact, cookie names step, cookie names view", "fact"), ("cookie attempt", "attempt"), ("cookie mu", "mu"), ("cookie version", "version"))]
TABLE += [("offset", "offset of m: " + NO, two(stalls, "offset"))]
TABLE += [(r, "%s: %s" % (r, NAMED), two(led, h)) for r, h in (("own answers", "own"), ("answer tag", "wire"), ("answer request", "replay"), ("same view", "view"), ("name on fit", "ends"),
                                                                ("first proof, ends filed", "aided"), ("first proof, second proof, ends filed", "swap"))]
TABLE += [(r, "%s: %s" % (r, NO), two(led, h)) for r, h in (("lead signature", "junk"), ("lacks once", "lacks"), ("ask again", "approval"), ("open scope", "scope"), ("side by side", "serial"), ("assemble fit", "end"),
                                                             ("cookie absent", "cookie"), ("go whole", "lower"), ("ask all", "quiet"), ("go back", "mute"), ("stay open", "mute"), ("keep list", "late"), ("void check", "void"), ("back is no draw", "swing"), ("false tag", "bad"), ("proof length", "long"), ("hand on", "order"), ("after a pass", "split"),
                                                             ("complaint list", "outside"), ("complaint signed", "nagging"), ("first proof, second proof", "parted"))]
TABLE += [("assemble fit, verify", "with the last test: a triple that Verify refuses leaves, at a size where the bound on hints cannot bind", two(led, "false"))]
TABLE += [("bit", "scalar form, b = 1: a rejected response opens", two(scalar, "bit")), ("place names attempt", "scalar form, the place names the attempt: " + K, two(scalar, "place"))]
TABLE += [(r, "scalar form, %s: %s" % (r, S2), two(scalar, h)) for r, h in (("earlier", "skip"), ("open step", "step"), ("block low", "low"), ("lower blocks", "lower"))]
TABLE += [(r, "six parties, %s: %s" % (r, K), two(seeds, h)) for r, h in (("key degree", "degree"), ("blocks cover", "cover"))]
TABLE += [("dealer", "six parties, the link of the dealer: " + NO, two(stalls, "link")), ("blocks size", "six parties, blocks size: " + NO, two(stalls, "size")), ("plain window", "six parties, f + 1 parties for D: " + K, two(unsound, "plain", True))]
IDLE = [("new kd", "the refusal of a held kd alone", two(stalls, "late")), ("seed hash", "the test of a seed on its hash", two(stalls, "hashes")),
        ("caller blocks, caller d", "blocks and d from the caller", two(seeds, "list") + two(seeds, "d")),
        ("cookie kd", "kd in a cookie alone", two(again, "record")), ("cookie key", "a cookie key for each record alone", two(again, "record")),
        ("asked", "the answer asked for alone, at the check on a void", two(again, "word")),
        ("attempt high", "the cap on attempts", two(again, "high")), ("block high", "the cap on blocks", two(scalar, "high")), ("label kind", "the kind in a label alone", two(bare, "kind")),
        ("cookie fact", "the fact in a cookie alone", two(again, "fact")),
        ("view kd, names through view", "kd in the view, if each label holds kd and the version itself", two(twice, "kd") + two(crossed, "kd")),
        ("view version, names through view", "the version in the view, if each label holds kd and the version itself", two(twice, "code") + two(crossed, "code")),
        ("gamma lists", "the list in gamma", two(unsound, "none") + two(published, "lists")), ("ends tag view", "the view in the tag on ends", two(unsound, "view")), ("tag kind", "the kind in a tag", two(falsely, "kind")),
        ("verify", "the last test alone", two(led, "false")),
        ("cookie absent", "a cookie that fails is absent, with the cookie key kept", two(led, "cookie", False)), ("go whole", "a request goes whole, with the cookie key kept", two(led, "lower", False)),
        ("first proof", "the first proof stands, alone", two(led, "swap") + two(led, "second") + two(led, "aided") + two(led, "parted")),
        ("second proof", "the name for another proof alone", two(led, "swap") + two(led, "second") + two(led, "parted")), ("ends filed", "the filing of ends under their proofs alone", two(led, "swap") + two(led, "aided"))]
HONEST = [told, both, bits, beacon, in_blocks] + [lambda n, h=h: void(n, h) for h in ("squares", "cubes", "slots")] + [narrower]

controls(check, TABLE, IDLE, HONEST, World)
check("control: at full size the record of a stranger under the same public key gives no valid signature, and one with the true secret does", foreign() is False and foreign("s1", "s2"))
wrong = [windowed(k) for k in (5, 10, 40)]
check("at full size, the top 15 bits of R leave %d, %d and %d of the 1536 coefficients of s2 wrong after 5, 10 and 40 attempts" % tuple(wrong), wrong[0] > 0 and wrong[-1] == 0)
tries = [searched(World(k)) for k in range(2)]
check("control: with K of degree 1 one cheater gets the key under all rules by a search, after %s and %s tries" % tuple(tries), all(tries))
print("rows %d, plays %d, idle rows %d" % (len(TABLE), sum(len(x[2]) for x in TABLE), len(IDLE)))
sys.exit(bool(bad))
