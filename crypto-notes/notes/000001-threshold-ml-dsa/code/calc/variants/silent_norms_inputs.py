"""Silent norms with parties that take messages and make their tests. The rows marked "record" test the rules of Table A of proofs/silent-norms.md and back its Table 1, and the row "the mask is free" backs item 1 of section 4. The rows on opening, batch and the rest of signing test further rules of the toy, and step numbers in their labels count the toy's own steps.

Run:  python3 silent_norms_inputs.py          (under four minutes)

Three models. The join and the last steps of a hidden opening run on a small code. Batches run among three parties on small fields, over an ideal set-up and ideal openings.
The signer runs at full size over a batch whose adders and proofs are ideal, and honest releases go to the ML-DSA-65 verifier of the package cryptography.
Each play is a move of a lying coordinator with corrupt parties. It must fail under all rules and work with the rules of its row dropped.
A false release is one that the tests on the low part and on the response refuse on the true values, or that FIPS 204's loop refuses on the true nonce. Nothing here measures the hardness of the noise.
"""
import sys
from functools import partial

import _silent_norms_opening as A
import _silent_norms_plays as C
import _silent_norms_runs as B
from _inputs_kit import controls

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


class All(C.Ideal, B.Parts):
    pass


def on(f, *hows, n=2): return [partial(f, how=h) for h in hows for _ in range(n)]
def plain(net): return C.false(C.start(net))


value, table = partial(on, A.false_value), partial(on, A.table_shows)
norm, helper, shows, sums, copies = (partial(on, f) for f in (B.norm_share, B.helper, B.shows, B.false_sum, B.copies))
share, ask, again, reply, made, twice = (partial(on, f) for f in (C.share, C.approval, C.reread, C.reply, C.batch, C.reruns))
splits = [partial(B.split_sum, key=k) for k in (("low", 0), ("top", 1), ("out",))]
ROWS = (
    ("relation", "opening, tags on the relations: a false value passes", value("plain")), ("claims before join", "opening, claims before the weights of the join: the same", value("join first")),
    ("weights in L", "opening, these weights lie in L: the same", value("plain", n=4)), ("values before beta", "opening, both values before beta': the same", value("beta first")),
    ("beta formed", "opening, the verifier forms beta': the same", value("beta one")), ("beta formed", "opening, the owner forms beta': a row of the table shows", table("beta zero")),
    ("degree", "opening, a row has the degree of the code: a false value passes", value("long")), ("rows before columns", "opening, rows before the coin for columns: the same", value("columns first")), ("rows once", "opening, a row comes once: the same", value("again")),
    ("columns formed", "opening, the verifier forms the columns: the same", value("named")), ("row fits", "opening, the row fits each column: the same", value("row")),
    ("paths", "opening, paths: the same", value("forged")), ("root from memory", "opening, the root from memory: the same", value("root")),
    ("three openings", "opening, three openings at most: the table shows", table("more")), ("one set, columns formed", "opening, one set of columns, on the owner's coin: the same", table("sets")),
    ("test row once", "opening, one test row: a sum of rows of the table shows", table("test")),
    ("layout", "batch, the layout from the profile: a false output passes", norm("layout")), ("layout, marks", "batch, the layout and the marks: input bits show", shows("lane")),
    ("marks", "batch, a helper serves once: the noise at two points shows", shows("helper")), ("join marks", "batch, the join marks it: the same", shows("overlap")),
    ("helpers passed", "batch, helpers of a batch that has passed: a false output passes", helper("stalled")),
    ("coin formed", "batch, each party forms a coin: the same", norm("named")), ("all commitments", "batch, all commitments before a piece: the same, after a search", norm("late", n=1)),
    ("commitments once", "batch, commitments come once: the same, after a search", norm("again", n=1)), ("coin opens", "batch, a piece opens its commitment: the same, after a search", norm("other", n=1)),
    ("c from a coin", "batch, c_k from a coin: input bits show", shows("c", n=4)),
    ("lanes before weights", "batch, roots on lanes before the weights: a false output passes", on(B.cancel, "early")), ("Q before r", "batch, roots on Q before r: the same", norm("Q")),
    ("lanes before r", "batch, roots on lanes and the weights before r, at a party with no ring in the pass: the same", [B.early_point] * 2),
    ("weights for each pass", "batch, weights for each pass of steps 2 to 4: the same", on(B.cancel, "kept")), ("r for each pass", "batch, a point r for each pass: the same", norm("kept")),
    ("passes", "batch, the passes and their rings are formed: the same", [B.other_pass, B.two_roots] * 2), ("passes, marks", "batch, the passes follow from the kind of helpers, and the marks: the noise at two points shows", shows("pass")),
    ("openings at r", "batch, openings of step 3: a false output passes", norm("bound")), ("outsiders test", "batch, outsiders of a node test them too: the same", norm("outsider")),
    ("adds bound values", "batch, it adds the bound values of steps 3 and 7: the same", norm("bound sum") + sums("parts")),
    ("tags on f", "batch, tags on f, at a node with no honest member: the same", norm("f tags")), ("adds f", "batch, it adds the shares of f: the same", norm("f sum")),
    ("tags on W", "batch, tags on W: the same", norm("W tags")), ("adds W", "batch, it adds the shares of W: the same", norm("W sum")), ("own share", "batch, its own share of W from memory: the same", norm("W own")),
    ("W is zero", "batch, W = 0: the same", norm("plain")), ("rings first, lanes before chi", "batch, no lane before all rings have passed, and roots on lanes before chi: the same", [B.early_weights] * 2),
    ("step once", "batch, a step runs once, where a sum is held: the same", [B.held_again] * 2), ("step once, marks", "batch, a layer runs once, and the marks: input bits show", shows("layer")),
    ("sums before weights", "batch, all sums before the coin of step 7: a false output passes", sums("early")), ("last openings", "batch, openings of step 7: the same", sums("bound")),
    ("tags on W2", "batch, tags on W': the same", sums("tags")), ("adds W2", "batch, it adds the shares of W': the same", sums("sum")), ("W2 is zero", "batch, W' = 0: the same", sums("plain")),
    ("refusal undone", "batch, a refusal at step 7 changes nothing: the same", sums("no tag", "no shares", n=1)),
    ("parities", "batch, parities: two copies of the bits differ", copies("plain")), ("one parity", "batch, both sides read one bit: the same", copies("two")), ("bits of h", "batch, the bits of h' are formed: the same", copies("wrap")),
    ("copies before subsets", "batch, both copies before the subsets: the same", copies("early")), ("refusal undone", "batch, a refusal at step 8 changes nothing: the same", copies("none shown")),
    ("mask bits", "batch, mask bits: parities of input bits show", shows("parity")),
    ("helpers checked", "batch, helpers from transfers are checked before they serve: a false output passes", helper("plain", "skip")), ("norms before point", "batch, bound norms before the point: the same", helper("point")),
    ("tags on helper openings", "batch, tags on both openings: the same", helper("tags")), ("adds helper openings", "batch, it adds both openings: the same", helper("sum")), ("early test", "batch, step 7 of the early run: the same", helper("early")),
    ("one digest, echo", "batch, both hashes of the digest: two honest parties pass on different outputs", [B.two_inputs] * 2),
    ("failure ends", "batch, a failed check ends the session: the key of tags, then a false release", [C.digits] * 2),
    ("last test", "batch, step 7 under the signer: a false release", made("top")), ("tie", "batch, step 8 under the signer: the same", made("index")), ("ranges", "batch, the ranges of dithers: the same", made("u", "u2")), ("adds indices", "batch, it adds shown indices: the same", made("sums")),
    ("form kid", "record, it forms kid: a forgery", on(C.liar, "kid")), ("dealer key, one record", "record, the dealer's key from the caller, and one record: the same", on(C.liar, "named")),
    ("one record, pinned", "record, one record, which the session keeps: a false release", on(C.liar, "macs")),
    ("dealers", "record, T distinct dealers: the key is known", [partial(C.dealers, who=w) for w in ((3,), (3, 3))]), ("salt names link", "record, the salt names the link of a deal: the same", [C.redeal] * 2), ("memory only", "record, nothing but the record returns: the key", on(C.twice, "restart")),
    ("size", "record, S has T parties: c s1 shows modulo 5", on(C.sets, "short")), ("distinct", "record, they are distinct: the same", on(C.sets, "repeat")), ("points", "record, points from the list: c s1 shows modulo 3", on(C.sets, "points")),
    ("link keys, first hash, second hash", "record, keys of links from the record, and both hashes of the key test: the same", [C.impostor] * 2),
    ("row", "record, the row from the record: psi shows whole in a refused attempt", on(C.wide, "row")), ("row, caps", "record, its widths from the record, and the caps: the same", on(C.wide, "width")),
    ("row", "record, its widths, made narrower: a false release", on(C.wide, "narrow")), ("tree", "record, the tree from the profile: the same", made("tree")),
    ("t0", "record, t0 from the record: a false release in 150 attempts", on(C.hinted, "t0", n=1)),
    ("run batch", "signing, a run on a batch that has passed: the share", on(C.spoiled, "run")), ("one run", "signing, one run for a batch: a sum on the share", twice("batch")),
    ("fresh nu", "signing, a fresh nu: the same", twice("nu")), ("pad for each partner", "signing, a second pad for each partner: the same", twice("pad")), ("weights hashed", "signing, the prover hashes the weights: the same", twice("named")),
    ("first hash", "signing, the first hash: the same, after a search", [C.false_difference]),
    ("fresh bits", "signing, fresh bits: the lasting key of the verifier, then a false release", [C.kept_bits] * 2),
    ("bound before coins", "signing, bindings before the coins: a false release", share("late")), ("nu before chi", "signing, corrections before chi: the same", share("early")),
    ("matrix combos", "signing, combinations by the matrix: the same", share("matrix")), ("combo tags", "signing, combinations by tags: the same", share("tags")), ("matrix chi", "signing, the value under chi by the matrix: the same", share("y")),
    ("second hash", "signing, the second hash: the same", share("plain")), ("two labels", "signing, two labels: the same", share("echo")), ("run passed", "signing, the named run has passed: the same", share("rerun")),
    ("refusal undone", "signing, a refusal of the openings changes nothing: the same", [C.untested] * 2),
    ("approved", "signing, an approval stands: a forgery", ask("none")), ("approval kid", "signing, it names kid: the same", ask("kid")), ("approval set", "signing, it names S: a signature on an approval for another set", ask("set")),
    ("approval context", "signing, it names the context: a forgery", ask("context")), ("mu formed", "signing, it forms mu: the same", ask("mu")), ("c formed", "signing, it forms c: the same", ask("c")),
    ("batch passed", "signing, items of a batch that has passed: the key", on(C.spoiled, "attempt")), ("taken once", "signing, an attempt is taken once: the same", on(C.twice, "again")),
    ("order, tags", "signing, steps in order, and the hashes of tags: the same", reply("repeat")),
    ("mask free", "signing, the mask is free: psi of a refused attempt shows within 8", again("again")), ("own session", "signing, it is a mask of this session: the same", again("session")), ("spent is final", "signing, spent is final: the same", again("spent")),
    ("close frees its own, lock", "signing, a close frees its own mask, and the lock: the same", again("other", n=1)), ("closed, lock", "signing, a close is final, and the lock: the same", again("closed", n=1)),
    ("tags", "signing, hashes of tags: a false release", reply("tags")), ("all partners", "signing, a share from each partner: the same", reply("partners")), ("adds shares", "signing, it adds the shares: the same", reply("sum")),
    ("own share", "signing, its own share from memory: the same", reply("own")), ("low range", "signing, the range at step 4: the same", [plain] * 2),
    ("hints", "signing, the count of hints: a false release in 150 attempts", on(C.hinted, "hints", n=1)), ("range", "signing, the range at step 6: a false release", [plain] * 2))
IDLE = (
    ("test row fits", "opening, the test of the test row", value("far")), ("one set", "opening, one set of columns alone", table("sets")),
    ("sender named", "batch, the sender in the commitment of a coin", norm("copied")), ("tie to noise", "batch, the tie to tagged noise", [B.other_noise] * 2), ("rings first", "batch, no lane before all rings have passed, alone", norm("W late", "skip", n=1) + [B.early_weights]), ("lanes before chi", "batch, roots on lanes before chi, alone", [B.early_weights] * 2),
    ("one digest", "batch, the hash of step 7 alone", splits + [B.two_inputs]), ("echo", "batch, the hash of step 9 alone", splits + [B.two_inputs, C.unechoed]), ("drop is final", "batch, a drop is final", [B.dropped] * 2), ("vole check", "batch, the check of a VOLE", [C.digits] * 2),
    ("dealer key", "record, the dealer's key from the caller, alone", on(C.liar, "named", "first named")), ("one record", "record, one record, alone", on(C.liar, "same key", "named", "macs")), ("pinned", "record, the session keeps its record, alone", on(C.liar, "macs")),
    ("kid in name", "record, kid in the name of a session", on(C.liar, "first")), ("own value", "record, its own fresh value", [C.renamed] * 2), ("link keys", "record, keys of links from the record, alone", [C.impostor] * 2),
    ("transfer check", "signing, the check of each transfer", share("corr")), ("order", "signing, steps in order, alone", reply("skip", "repeat", n=1)),
    ("lock", "signing, the lock alone", again("again", "other", "closed", n=1)), ("close frees its own", "signing, a close frees its own mask, alone", again("other", n=1)), ("closed", "signing, a close is final, alone", again("closed", n=1)),
    ("wait for hashes", "signing, hashes tested before each step, if they are tested before step 6", reply("late")), ("hash mu", "signing, mu in the hash", on(C.split, "mu")), ("hash digest", "signing, the digest in the hash", on(C.split, "mask")),
    ("caps", "signing, the caps alone", on(C.wide, "width")), ("verify", "signing, Verify at the coordinator", on(C.output, 8, 1, n=1)))
HONEST = [A.honest_openings] * 3 + [B.honest_batches] * 3 + [C.honest(3, 2, (1, 3), 12), C.honest(3, 2, (2, 3), 8), C.honest(5, 3, (1, 2, 5), 12), C.honest(5, 3, (2, 3, 4), 8)]
print("Honest runs: three times three openings, three chains of three batches, and 40 signatures at 2 of 3 and 3 of 5, equal to those of FIPS 204's loop and accepted by the verifier")
controls(check, ROWS, IDLE, HONEST, All)
nets = [All(i, ["verify"]) for i in (0, 1)]
check("without Verify the coordinator holds a triple with no encoding in both of these plays", all(not C.output(n, how) and n.refused[-1][1:] == ("output", "encoding") for n, how in zip(nets, (8, 1))))
sys.exit(1 if bad else 0)
