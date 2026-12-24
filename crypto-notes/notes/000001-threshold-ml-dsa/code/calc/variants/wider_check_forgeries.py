"""The moves on approvals and on active sets in Table 2 of proofs/pingo-wider-check.md, at true sizes.

Run: python3 wider_check_forgeries.py   (about two minutes on two cores)

wider_check_inputs.py plays these moves on a small attempt, whose key hides nothing. Here the same parties sign with ML-DSA-65 beside a lying coordinator and at most two cheaters.
A move on approvals works if the stock verifier accepts the signature, and the hosts of honest holders gave the stated count of approvals on the signed pair of context and message.
Each move must work with the tests of its line dropped and fail under all rules, and each line prints how this control ended.
On seeds the keys come from the key generation of helped_keys_inputs.py, with its stand-ins for ML-KEM, signatures and Sample: the ramp 3 of 5 and the Gaussian triangle of proofs/glaze-helpers-whole.md,
and small rows with one piece for each of five holders, with four teams among seven, and with a ramp among seven that stands for a key of the base with T < N.
On dealt masks the key is dealt, at the wider scales of section 3.4. The coin is ideal, and floats stand for exact reals.
"""
import wider_check_inputs as WI
from _helped_toy_rows import x as small_row
from helped_keys_inputs import *

KEYS["ramp of seven"] = ((7, 5, 2, 3, "ramp", "seeds"), None, small_row("0.37", (115000, 20250), 658, 1.07, 12, forms="base"))
OTHER, LONG, JOINED, S7 = (b"", b"other"), WI.LONG, WI.JOINED, (1, 2, 3, 5, 7)


class Byte(Seeded):
    def mu(s, pk, ctx, msg):
        """The length of the context takes one byte, as in FIPS 204."""
        return super().mu(pk, (ctx + msg)[:len(ctx) % 256], (ctx + msg)[len(ctx) % 256:])


def forged(r, V, given, text=TEXT, keys=None):
    """The judge."""
    sig = r.sign(V, text, keys)
    r.net.answers = len(r.got.get("answer", ()))
    return bool(sig) and bool(r.L.verify(r.K[1].store["pk"], *text, sig)) and given == sum(word[-1] == text for y in r.K.values() if not y.corrupt for word in y.approved)


def seeded(name, C, V, S=ALL(5), given=0, text=TEXT, first=lambda r: None, edit=None, request={}, **change):
    """A key, a pool on S, and blocks in turn with the approvers V. first(r) runs before the blocks and may give approval keys. edit(r, stage, receiver, message) changes what the coordinator sends."""
    def play(drop):
        L = Byte(KEYS[name][0][3], KEYS[name][2])
        net, box = Here(0, drop, L, L.window), []
        K, _, kid = born(net, name, C, **change)
        for y in K.values() if kid and "T0" not in K[1].desc else ():
            y.desc["T0"] = len(S)  # the base has T0 = T
        if kid and (r := pool(K, S, edit=lambda *a: edit(box[0], *a) if box and edit else a[-1], **request)):
            box.append(r)
            return forged(r, V, given, text, first(r)), net
        return False, net
    return play


def dealt(V, edit=None, **change):
    def play(drop):
        L = Full()
        net, box = World(0, drop, L, L.window), []
        if r := WI.start(net, "dealt", (4, 5), (8,) * 5, lambda *a: edit(box[0], *a) if box and edit else a[-1], **change):
            box.append(r)
            return forged(r, V, 0), net
        return False, net
    return play


def part(name, C, S, A, within):
    """The request names the active set A, which approves. It works if A releases on a part of the key that lacks a hidden piece, on the triangle with shares that no worker set has,
    and the release less the nonces and pieces of the cheaters shows c times the other pieces modulo 1,024 steps, with an error of a deviation under 'within'."""
    def play(drop):
        L, seen = Byte(KEYS[name][0][3], KEYS[name][2]), []
        net, L.combine = Here(0, drop, L, L.window), lambda pk, pick, z: seen.append((pick[0], np.array(ints(z)))) or True
        K = born(net, name, C)[0]
        r = Run(K, S, [8, 8, 8], active=A)
        if r.pool():
            agree(r, A), r.sign(A, TEXT)
        net.answers = len(r.got.get("answer", ()))
        for ct, z in seen if seen and r.A == A else ():
            c, met = M.sample_in_ball(PS, ct), lambda who: sum({G: v[:1280] for i in who for _, G, v in K[i].key_["pieces"] if i in C or not set(G) & set(C)}.values())
            t = [next(t for t in r.o(i)["blocks"].values() if t.get("c") == ct) for i in C]
            z = (z - sum(t["tries"][t["k"]]["y"][:1280] for t in t) - M.times(c, met(C) % Q * inv(Q, 1024) % Q)) % Q
            err = (np.rint(z * 1024 / Q).astype(np.int64) + M.times(c, met(set(A) - set(C))) + 512) % 1024 - 512
            new = name != "triangle" or not any((K[i].share(A) == K[i].share(W)).all() for i in set(A) - set(C) for W in K[i].active() if len(set(W) & {1, 2}) == 1)
            return err.std() < within and new and any(not set(G) & set(A) for G in holders(K[1].desc)), net
        return False, net
    return play


def helper(r, stage, i, m): return {**m, "role": False, "mu": r.mu} if stage == "reveal" and i == 1 else m
def told(r, stage, i, m): return {**{a: v for a, v in m.items() if a != "text"}, "V": (i % 3 + 1, 4, 5), "mu": r.mu} if stage == "reveal" and i < 4 else m
def teams(V, **more): return seeded("teams", (3, 5), V, S7, **more)


def outside_word(r, j, to, text):
    """The host of j approves once, with the word outside, and j sends its approval keys for these receivers."""
    r.K[j].approved.add((r.kid, "outside", text))
    return r.K[j].approve(kid=r.kid, to=to, text=text) or {}


def mirrored(r):
    """The keeper 1 helps in the pool. Its keys for the holders 4 and 6 outside S are handed in as their keys for 1."""
    return {j: {1: key} for j, key in outside_word(r, 1, (4, 6), TEXT).items()}


def strangers(r):
    """Approval keys of the numbers 7, 8 and 9, which no holder has. No listed group holds such a number, so the root of the pair reads no seed."""
    sid, mu, pair = r.K[1].disk[r.kid]["record"]["sid"], r.L.mu(r.K[1].store["pk"], *TEXT), lambda G: H("sigma", r.kid, G, H("root", sid, G, []))
    return {j: {i: H(pair((i, j)), "approval", r.kid, mu, (j, i)) for i in r.S} for j in (7, 8, 9)}


MOVES = (
    ("approvers above f", "A, more than f approvers, on seeds and on dealt masks: nobody approved", [seeded("ramp", (2, 3), (2, 3), T0=2), dealt((4, 5), T0=2)]),
    ("row from the store", "A, the row from the store: nobody approved", [seeded("ramp", (2, 3), (2, 3), request=dict(row=dict(T0=2)))]),
    ("no step of another protocol", "A, no step of another protocol: five signers approve, three of them honest, where the row asks for seven holders",
     [teams(S7, given=3, first=lambda r: agree(r, (1, 2, 7)), request=dict(rules="base"), T0=7)]),
    ("protocol", "B, a key under this protocol: under a key of the base the honest signers 4 and 5 serve and have not approved",
     [seeded("ramp of seven", (6, 7), (1, 2, 3, 6, 7), given=3, first=lambda r: agree(r, (1, 2, 3)), version="base", kind=Online, form="seeds")]),
    ("count of approvers", "D, the count of approvers, on seeds and on dealt masks: nobody approved", [seeded("ramp", (2, 3), (2, 3)), dealt((4, 5))]),
    ("distinct approvers", "D, distinct approvers: the same", [seeded("ramp", (2, 3), (2, 3, 3)), dealt((4, 5, 5))]),
    ("role from the approvers", "D, the role from V: the same", [seeded("ones", (4, 5), (1, 4, 5), edit=helper), dealt((1, 4, 5), helper)]),
    ("approvers in the content", "D, V in the content: the same", [seeded("ones", (4, 5), (1, 4, 5), edit=told), dealt((1, 4, 5), told)]),
    ("covers for approvers outside", "D, a cover for each approver outside S: nobody approved", [teams((3, 5, 6))]),
    ("approvers are holders, covers for approvers outside", "D, approvers are holders and these covers, with no holder outside S: the same", [seeded("ramp", (2, 3), (2, 3, 9))]),
    ("approvers are holders", "D, approvers are holders, alone, on keys whose roots hash the seeds of the groups that hold a pair: nobody is corrupt and nobody approved", [seeded("ramp", (), (7, 8, 9), first=strangers)]),
    ("message in the approval key", "D, the message in an approval key: the holder 6 approved another message", [teams((3, 5, 6), first=lambda r: {6: outside_word(r, 6, (1, 3, 5), OTHER)})]),
    ("short context", "D, the length of a context, inside and outside S: an approval on 256 bytes of context signs the empty context and a longer message",
     [teams((1, 3, 5), text=JOINED, first=lambda r: agree(r, (1,), LONG), edit=lambda r, stage, i, m: {**m, "text": LONG} if stage == "reveal" and i == 1 else m),
      teams((3, 5, 6), text=JOINED, first=lambda r: {6: outside_word(r, 6, (1, 3, 5), LONG)})]),
    ("ends in the approval key", "D, both ends in an approval key: one honest approval signs where the row asks for two", [teams((3, 4, 5, 6), given=1, first=mirrored, T0=4)]))
PARTS = (
    ("one in each team", "B, one active signer in each team: a release on one hidden piece of two shows c times this piece modulo 1,024 steps", [part("teams", (3, 5), S7, (1, 3, 5), 8)]),
    ("workers from the rule", "B, worker sets from the rule: the three corners, one of them a cheater, release on shares that no key check read, and c times one side shows in the same way", [part("triangle", (3,), ALL(5), (3, 4, 5), 16)]))
STOPS = (("workers from the rule", "worker sets from the rule, for a pair and one honest corner, whose rest is longer", [part("triangle", (1, 2), ALL(5), (1, 2, 3), 16)]),)
ALONE = (("covers for approvers outside", "the covers for approvers outside S alone, with no holder outside S", [seeded("ramp", (2, 3), (2, 3, 9))]),)
RIGHT = (("ramp, three approve", seeded("ramp", (2, 3), (1, 2, 3), given=1, first=lambda r: agree(r, (1,)))),
         ("one piece each, three approve", seeded("ones", (4, 5), (1, 4, 5), given=1, first=lambda r: agree(r, (1,)))),
         ("teams, the holder 6 approves from outside", teams((3, 5, 6), given=1, first=lambda r: agree(r, (6,)))),
         ("teams, the holders 4 and 6 approve from outside", teams((3, 4, 5, 6), given=2, first=lambda r: agree(r, (4, 6)), T0=4)))
RULES.clear()
RULES.update(rule for rules, _, _ in MOVES + PARTS for rule in rules.split(", "))
JOBS = [(play, drop) for rules, _, plays in MOVES + ALONE + PARTS + STOPS for play in plays for drop in ((), rules.split(", "))] + [(play, ()) for _, play in RIGHT]


def job(n):
    """Gives the verdict, and the first refusal of an honest holder (but for a holder outside S that has no approval to give) or the count of answers to the last call."""
    worked, net = JOBS[n][0](JOBS[n][1])
    first = next(((at_, rule) for i, at_, rule in net.refused if i not in net.C and (at_, rule) != ("approve", "base")), None)
    return worked, "%d answer and nobody refuses" % net.answers if not first else "refused at %s (%s)" % (first[0], first[1].replace("base", "a test of the base"))


if __name__ == "__main__":
    check.bad = 0
    with Workers(2) as workers:
        got = iter(workers.map(job, range(len(JOBS)), 1))
    for rows, wanted, verb in ((MOVES, True, "sign"), (ALONE, False, "sign"), (PARTS, True, "work"), (STOPS, False, "work")):
        for _, text, plays in rows:
            kept, gone = zip(*[(next(got), next(got)) for _ in plays])
            n, under, ends = sum(y[0] for y in gone), sum(y[0] for y in kept), "; ".join(dict.fromkeys(y[1] for y in (kept if wanted else gone)))
            check(("%s: %d of %d %s, and %d under all rules: %s" if wanted else "control, without %s: %d of %d %s, and %d under all rules; without it: %s") % (text, n, len(plays), verb, under, ends), under == 0 and n == wanted * len(plays))
    for text, _ in RIGHT:
        check("control, with the approvals that the row asks for the same pool signs under all rules: " + text, next(got)[0])
    raise SystemExit(check.bad > 0)
