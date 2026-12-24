"""Silent squares: parties that take messages and make their tests, with a row for each rule.

Run: python3 silent_squares_inputs.py

The field has the real q. A set has 48 rows, 4 columns and two noise polynomials, and the check fields have degree 2 (4 for the set-up).
Trees for tags, the subfield VOLE with its check, encoded products with their ties, row checks, helpers, both point tests, the hash form, the key test and tags are real.
Base transfers, correlated OT, the trees on digits and the trees for products (with their adder) are ideal. A small circuit with all three gadgets stands for the Gyre circuit.
At this size the noise hides nothing, so each play names the value that it must compute from the view, the false value that must pass, or the message that must not leave.
A batch is one routine, so the order of steps is fixed. A play on order asks a party to leave it, and the rule refuses.
Each play runs under all rules, where it must fail, and with the rule of its row dropped, where it must work.
"""
from functools import partial

from _inputs_kit import controls
from _squares_plays_key import *

failed = []


def check(what, ok):
    print(("pass  " if ok else "FAIL  ") + what, flush=True)
    if not ok:
        failed.append(what)


def honest(n, S, plan, how=""):
    """Batches and requests with no lie. Released values must meet the relation of the small circuit."""
    n.setup(4, len(S), ())
    ok = n.batch(S, plan) == set(S) and not untrue(n, n.p[1], S)
    stock = sorted(n.p[1].stock)
    if how == "stored":
        ok &= n.batch(S, plan, dict(zip(("final0", "seed") if plan == "L" else ("final0",), stock))) == set(S)
    if how == "overlap":
        n.batch(S, plan, dict(final0=stock[0]), until="r2@0")
        first = n.state
        ok &= n.batch(S, plan, dict(seed=stock[1])) == set(S) and n.run(first) == set(S)
    if how == "restart":
        n.p[2].start()
        ok &= n.batch(S, plan) == set(S) and len(n.p[1].attempts) == 2
    if how == "sets":
        ok &= n.batch((1, 3), plan) == {1, 3} and n.batch(S, plan, dict(final0=stock[0])) == set(S)
    for k, a in sorted(n.p[1].attempts.items()):
        [n.p[j].approve(b"m", a["b"].S) for j in a["b"].S]
        out = n.sign(a["b"].S, k, b"m")
        if out:
            m, v, c = (sum(x["m"] for x in out.values()) + out[1]["c"]) % q, out[1]["psi"], out[1]["challenge"]
            ok &= set(m) <= {0, 1} and set((v[2:] + c * n.public["t"] - mm(matrix(n.public["rho"]), v[:2] - m)) % q) <= {0, 1}
            released.append(k)
    return ok and not n.refused


released = []
runs = [partial(honest, S=S, plan=p, how=h) for S, p, h in (((1, 2), "L", ""), ((1, 2, 3), "L", "stored"), ((1, 2), "L2", ""), ((1, 2), "LB", ""), ((1, 2), "P", "stored"), ((1, 2, 4), "P2", ""),
                                                            ((1, 2), "L", "overlap"), ((1, 2, 3), "L", "restart"), ((1, 2), "L", "sets"))]
def P(f, *a, times=2): return [lambda n: f(n, *a)] * times


table = (
    ("store hash", "the hash of the store: a false key is taken", P(false_key, "store")),
    ("plan stored", "a stored plan: false squares pass on one weight for two columns", P(square, "shared")),
    ("set size", "T parties: weights modulo a second prime give another multiple of the share", P(weights_apart, "short", times=1)),
    ("listed", "places from the stored list: the same", P(weights_apart, "places")),
    ("matrix stored", "the matrix from the store: the key shows", P(matrix_asked)),
    ("own count", "the own count: the key of tags shows", P(offset, "count")), ("own entry", "the own entry stands: the same", P(offset, "entry")),
    ("new link ends", "a new link ends old tags: a sum of helpers shows", P(second_key, "restart") + P(second_key, "between") + P(second_key, "race")),
    ("link first", "a link is stored before it serves: the same", P(second_key, "late")), ("choices once", "choices on the key of tags once for the link: the same", P(second_key, "choices")),
    ("call number", "both counts in the number of a call: the places of a batch that passed show", P(same_call)),
    ("late message", "a late message changes nothing: honest parties lose their ready attempts", P(ends, "late")),
    ("range", "all: values below p: a release on a rejected attempt", P(request, "range", times=4)),
    ("helper passed", "stored helpers of a part that has passed: a false column passes", P(helper, "stored")),
    ("helper unspent", "unspent helpers: values of the noise that are no lanes show", P(spent)),
    ("end keys", "a failed check ends the keys: the key of tags shows", P(guess_digits)),
    ("all commitments", "all commitments before a piece: false squares pass", P(square, "grind")), ("piece opens", "a piece opens its commitment: the same", P(square, "reopen")),
    ("own piece", "the own piece from memory: the same", P(square, "piece")), ("sender named", "a commitment names sender and receiver: a leaf of the noise shows", P(leaf_error, "P", "copy")),
    ("digest", "the digest beside the tags: two honest signers send shares of W on different weights, and the tags on W refuse them", P(split, "lists")), ("own in digest", "the own entry in it from memory: the same", P(split, "own")),
    ("coin r0", "r0 after the products: a leaf shows", P(leaf_error, "L", "early")), ("coin chi0", "chi after the bound values: the same", P(leaf_error, "L", "weights")),
    ("coin zero", "weights of W0 after the openings d: a value of the noise shows", P(shows_noise, "early")), ("coin tie", "weights of a tie after the corrections: the same", P(untied, "early")),
    ("coin weights", "weights of columns after step 5: false squares pass", P(square, "early weights")), ("coin r1", "r1 after Q is fixed: the same", P(square, "early r1") + P(square, "early r1", "LB")),
    ("coin b", "b after the named values: the same", P(square, "early b")), ("coin columns", "columns after both rows: the same", P(square, "early columns")),
    ("coin outside", "r' after the bound squares: a false column passes", P(helper, "early")), ("coin key", "weights of the key test after the load: a false key is taken", P(false_key, "early")),
    ("tree number", "the number of the tree in the tweak: the key of tags shows", P(offset, "trees")), ("whole levels", "whole levels: the same", P(offset, "cut")),
    ("padding in fix", "padding in the last correction: the same", P(offset, "fix")),
    ("call part", "the part in the tweaks of a call of the VOLE: differences of payloads and masks show", P(two_calls)),
    ("pad", "the pad in the check of the VOLE and in a tie: a sum of the sender's values shows", P(padless, "vole") + P(padless, "tie")),
    ("encoding length", "the length of an encoding: the payloads lie in a list of 16", P(short)),
    ("tie digits", "the tie on digits: a value of the noise shows", P(untied, "digits")), ("tie tags", "the tie on tags: the same", P(untied, "tags")),
    ("verifier bound", "tags only after the verifier's commitment: a place shows", P(false_tree, "late")), ("prover compares", "the prover compares: the same", P(false_tree, "none")),
    ("first tags", "the verifier tests the tags: a leaf shows", P(leaf_error, "L", "share")), ("trees checked", "trees are checked before a tie reads their tags: a place shows", P(false_tree, "skip")),
    ("side bound", "a side opens only on the other's commitment: a leaf shows", P(leaf_error, "P", "late")), ("sides equal", "sides are equal: the same", P(leaf_error, "P", "none")),
    ("rows first", "row checks before a lane serves: the same", P(leaf_error, "P", "skip")), ("seed first", "the seed check before a lane serves: the same", P(leaf_error, "L", "skip")),
    ("helper square", "the check of helpers from transfers: a false column passes", P(helper, "none")), ("tags helpers", "its tags: the same", P(helper, "tags")), ("own helpers", "its own share: the same", P(helper, "own")),
    ("zero W0", "W0 is zero: a value of the noise shows", P(shows_noise, "none")), ("tags W0", "tags on W0: the same", P(shows_noise, "tags")), ("own W0", "the own share of W0: the same", P(shows_noise, "own")),
    ("W0 first", "W only after W0: the same", P(shows_noise, "skip")),
    ("zero W", "W is zero: false squares pass, and a leaf shows", P(square, "none") + P(leaf_error, "L", "none")), ("tags W", "tags on W: false squares pass", P(square, "tags W")), ("own W", "the own share of W: the same", P(square, "own W")),
    ("own named", "each party adds the named values: the same", P(square, "own named")), ("row length", "rows of degree below k: the same", P(square, "long")), ("row value", "the value of the second row: the same", P(square, "value")),
    ("column place", "places of columns from the coin: the same", P(square, "place")), ("column path", "paths to the root: the same", P(square, "path")), ("point row", "the second row on the columns: the same", P(square, "moved")),
    ("columns wait", "the verdict waits for the columns: the same", P(square, "skip")),
    ("final first", "the load after the final check: a value of the key shows", P(load_first)), ("load once", "one load: the key shows", P(equations, "again")),
    ("key helpers", "helpers of the own part: the same", P(equations, "helpers")), ("multiplier", "the hidden multiplier: the same", P(equations, "multiplier")),
    ("zero product", "the product is zero: a false key is taken", P(false_key, "none")), ("tags key product", "its tags: the same", P(false_key, "tags")), ("own key product", "its own share: the same", P(false_key, "own")),
    ("approved", "approval: a release on another message", P(request, "unapproved")), ("mu formed", "mu is formed: the same", P(request, "mu")),
    ("ready", "a ready attempt: a share of psi leaves under a false key", P(request, "ready")), ("unspent", "an unspent attempt: the key shows", P(request, "twice")),
    ("request digest", "a digest for each request: honest parties lose their ready attempts", P(ends, "order")),
    ("tags E", "tags on E: a share of psi leaves under a false challenge", P(request, "tags E")), ("own E", "the own share of E: the same", P(request, "own E")),
    ("message in tags", "the message in the hash of tags and the digest: two honest signers send shares of psi under different challenges, and the tags on psi refuse them", P(split, "message")),
    ("tags psi", "tags on psi: a release on a rejected attempt", P(request, "tags psi")), ("own psi", "the own share of psi: the same", P(request, "own psi")),
    ("t stored", "t from the store: the same", P(request, "t", times=4)), ("public test", "the public test: the same", P(request, "none")),
    ("release apart", "a release for each attempt apart: the same", P(listed)), ("no refusal", "a rejected attempt is no refusal: honest parties lose their ready attempts", P(ends, "rejected")))
idle = (
    ("key named", "the key at a join", P(split, "key")), ("life named", "the life in the name of a batch (no play is written)", []),
    ("vole tie", "the check of the VOLE", P(other, "vole")), ("coin vole", "its order", P(other, "early vole")),
    ("coin chi", "the order of the row checks' coin", P(other, "early chi")), ("good point", "the test of the point (a play of another row)", P(leaf_error, "P", "none")),
    ("square form", "the refusal of a non-square", P(other, "bit") + P(other, "spare")), ("test row", "the test row (a play of another row)", P(square, "moved")), ("zero shares", "zero-shares on the load (no play is written)", []),
    ("tags key d", "tags on the masked openings of the key test", P(false_key, "tags d")), ("own key d", "their own share", P(false_key, "own d")))
controls(check, table, idle, runs, World)
check("honest runs released %d attempts" % len(released), len(released) >= 5)
print("\n%d rows with %d plays, %d idle rows with %d plays" % (len(table), sum(len(r[2]) for r in table), len(idle), sum(len(r[2]) for r in idle)))
print("all checks pass" if not failed else "%d checks FAIL" % len(failed))
raise SystemExit(bool(failed))
