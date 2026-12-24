"""Options of Gyre with a coordinator that no code has (proofs/gyre.md, section 10): parties that take messages, one play for each tested row of Tables A to C, and moves that work under all rules.

Run:  python3 gyre_options_inputs.py   (under one minute)

Models: callers, hosts, members, newcomers, a holder and a verifier over the field of 2^31 - 1, with real dealings, pads, tags, echoes, votes, one round of products, one fold of the check, robust openings and gifts,
and an ideal KEM and ideal signatures. s1 and s2 have three values each. A nonce is uniform, its masked square opens, and a response is the nonce plus a scalar challenge times the key. Half of all responses pass.
As a rule a record has N = 4, T = 3 and f = 1, and party 4 is corrupt. A play reads messages, seen draws, corrupt hosts and the disks that its row names.
It writes to an honest host only to set a fault, a torn or lost store, a kept master seed or the erasure on a purpose that is given up.
A fault adds 1 to the challenge or the identity matrix to A, and the adversary knows this. security/attacks-gyre-options.py has faults and the sum of zeros at the sizes of ML-DSA-65.
"""
import math
import sys
from functools import partial as F

from _gyre_options_limits import *
from _inputs_kit import controls

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def honest(form, size, imported=False, silent=None, to=None):
    """A key is made or imported, signs, moves with erasure, and signs again."""
    def run(n):
        g = Game(n, form, size, ())
        if imported:
            h = Holder(n, "holder", beside=g.H[1])
            s = h.disk["stock"]["s"][:n1]
            t = g.importing(h)
            size[0] < size[1] + size[2] and h.few(label=1)
            ok = bool(whole(g, h, t)) and not h.disk["stock"] and same(g.truth(), s)
        else:
            k = g.make()
            ok = Verifier(n, k["rec"]).trust(t=g.runs[-1].t, pk=public(*k["key"]), name=k["name"], certs={j: x[3] for j, x in g.runs[-1].certs.items()})
        key, P = g.truth(), [j for j in range(1, min(size[0], size[1] + size[2]) + 1) if j != silent]
        signs = lambda k, **more: {x[0] for x in g.signing(k, B=12, W=2, **more).sign(b"m").values()} == {"mask"}
        ok = ok and signs(g.k, P=P)
        new = g.move(g.k, range(8, 8 + size[0]), form=to).k
        ok = ok and same(g.truth(new), key) and signs(new) and not any(g.H[j].disk["at"][1]["master"] for j in range(1, size[0] + 1))
        print("     %d of %d, f = %d, %s, %s%s: %s, %d refusals" % (size[1], size[0], size[2], "imported" if imported else "made", " ".join(form) or "no option", ", one dealer left out" * bool(silent) + ("" if to is None else ", moved to " + (" ".join(to) or "no option")), ok, len(n.refused)))
        return ok and not n.refused and not any(b.named for b in g.runs)
    return run


ALL = ("c", "matrix", "zero", "hedge", "counter", "setting", "gift")
HONEST = [honest((), (4, 3, 1)), honest(ALL, (4, 3, 1), silent=2), honest(ALL, (7, 5, 2), silent=3), honest(ALL, (4, 3, 1), True), honest(ALL, (5, 5, 2), True), honest(("seeds",), (4, 3, 1)),
          honest(ALL + ("seeds",), (7, 5, 2), silent=1), honest(("seeds",), (5, 3, 1), True), honest((), (4, 3, 1), to=("c", "zero", "setting", "seeds")), honest(("gift", "seeds"), (4, 3, 1), to=())]
A = [
    ("form noted, form in strings", "A: the noted form and its name in strings: the key, after a fault", [F(wrong_c, told=())]),
    ("c waits", "A: step 2 waits for the echo on c: the same", [wrong_c]),
    ("c as expanded", "A: the digest reads the coefficients: the same", [wrong_c]),
    ("all attempts", "A: all attempts of the set: the same", [F(wrong_c, fault="last c", W=2)]),
    ("same c", "A: the bytes that were hashed: the same", [F(wrong_c, fault="late c")]),
    ("matrix waits", "A: step 4 waits for the echo on the matrix: the same", [wrong_matrix]),
    ("entries hashed", "A: the digest reads the entries: the same", [wrong_matrix]),
    ("same entries", "A: the entries that were hashed: the same", [F(wrong_matrix, fault="late A")]),
    ("zero added", "A: the zero is added: the key, after faults in two batches", [adding]),
    ("zero in both", "A: in both vectors: the same", [F(adding, how="other")]),
    ("mask for zeros", "A: the mask of its sum, with one row: the same", [F(adding, how="sums")]),
    ("a zero for each", "A: a zero for each coefficient: the differences of the coefficients", [F(adding, how="steps")]),
    ("label of zeros", "A: a label for the stream of zeros: masks of the check", [zero_streams]),
    ("own stream under items", "A: this stream under items: the same", [zero_items]),
    ("test at 0", "A: 0 at 0: a mask opens on a response that fails", [shifted]),
    ("sum of zeros tested", "A: the test on the sum: the same", [shifted]),
    ("sum never stored", "A: the sum is never stored: a later batch stalls", [stored_sum]),
    ("rows for zeros", "A: rows by T - f: a batch stalls with one dealer left out", [fewer_dealers]),
    ("f streams for zeros", "A: f points from streams: honest members complain", [plain_zero]),
    ("secret in master", "A: the secret in a master seed: the key, if draws are seen", [open_source]),
    ("secret checked", "A: no default for a torn secret: the same", [F(open_source, torn=True)]),
    ("hedge binds the host", "A: the hedge binds the host under a form with no option: the same", [hedge_left]),
    ("secret replaced", "A: the secret is replaced: the key, late, if draws are seen", [late_secret]),
    ("bytes wiped, secret replaced", "A: this and wiped bytes: an erased identity key, late", [late_bytes]),
    ("bytes wiped", "A: wiped bytes alone: the same, with a first read before the draw", [two_reads]),
    ("label in master, secret replaced", "A: this and the label: one identity key under two labels, if the source is stuck", [stuck]),
    ("counter in v", "A: the counter in v: the key, if draws repeat", [twice]),
    ("raised first", "A: the counter is raised first: the same", [twice]),
    ("counter checked", "A: no default for a torn counter: the same", [F(twice, torn=True)]),
    ("counter binds the host", "A: the counter binds the host under a form with no option: the same", [F(twice, moved=True)]),
    ("setting in task", "A: the setting of the task: a true share under another setting", [F(signed_again, form="setting", how="task")]),
    ("setting noted, setting hashed", "A: the noted setting and its hash: the same", [F(signed_again, form="setting", how="records")]),
    ("setting hashed", "A: the hash alone, in a move to no option: the same", [F(signed_again, form="setting", how="old")]),
    ("task in gift", "A: the task in a gift: a true share beside a false t", [F(signed_again, form="gift", how="task")]),
    ("task formed", "A: its digest is formed: the same", [F(signed_again, form="gift", how="told")]),
]
B = [
    ("gift after the lock", "B: no key bit before the lock: the key from a disclosure", [early]),
    ("own master seed, key at no point", "B: an identity key for the import, at no point: the key from one batch", [F(flipped, beside=4)]),
    ("d signed", "B: the signature on d: the same", [flipped]),
    ("sid in d, V in d", "B: the batch under this signature: the key from replays", [replayed]),
    ("task approved", "B: the holder's approved task: the key", [strangers]),
    ("2f + 1 at the holder", "B: 2f + 1 gifts: the key from the holder's verdicts", [verdicts]),
    ("entries under V", "B: the entries under V: the key", [other_matrix]),
    ("matrix in V", "B: the matrix in V: the key, after a fault", [faulty]),
    ("stock key tested", "B: the test of the stock key: the same", [hole]),
    ("one setting", "B: one setting for a key: the key is stored under two settings", [F(settings, how="setting")]),
    ("setting of an import", "B: the noted setting: the same", [F(settings, how="told")]),
    ("one writing", "B: one writing: parities of coefficients", [writings]),
    ("own link seed, no link key", "B: a seed for the import, and no link key: the key from one member, late", [F(late, how="member")]),
    ("bits go", "B: the holder's bits go: the key, late", [F(late, how="holder")]),
    ("seeds go", "B: the holder's seed goes: the same", [F(late, how="holder")]),
    ("other imports go", "B: the seeds of an import that was left open: the same", [F(late, how="left open")]),
    ("stop erases, other imports go", "B: this and the erasure at a stop: the same", [F(late, how="stopped")]),
    ("stop erases", "B: the erasure at a stop: the key, after a stop", [F(late, how="stop"), F(late_identity, how="stop")]),
    ("master seed goes", "B: the holder's master seed goes: the key, late", [F(late_identity, how="erase"), F(late_identity, how="stop")]),
    ("points wiped", "B: members wipe their points: the key, late, after a move", [F(late, how="points")]),
    ("t gives t1", "B: t gives t1: members store another key", [F(planted, how="t")]),
    ("rho of key, t gives t1", "B: this and rho: the same, under another matrix", [F(planted, how="rho")]),
    ("d bits", "B: d holds bits: the same, out of range", [F(planted, how="wide")]),
    ("equal to t", "B: the vector is t: the same", [F(planted, how="small")]),
    ("d in V", "B: d in V: one name on two polynomials, at 4 of 5", [two_writings]),
    ("holder caller", "B: the noted caller of the holder: the label is used up", [used_up]),
    ("holders counted", "B: T + f signatures: the key is lost", [F(lost, how="few")]),
    ("distinct points", "B: distinct points: the same", [F(lost, how="again")]),
    ("keys of the record", "B: keys of the record: the same", [F(lost, how="keys")]),
    ("one name", "B: one name: the same", [F(lost, how="names")]),
    ("word on N", "B: the word on N: the same at 5 of 5", [F(lost, how="all")]),
    ("group signed", "B: the signature of the group: the same, after two members lose their stores", [unsigned]),
    ("fresh bytes", "B: fresh bytes in its message: the same, on a signature from an earlier import", [F(unsigned, old=True)]),
    ("bytes from the holder, context of its own", "B: the source of the 32 bytes and the context: a mask opens on a message that nobody approved", [chosen]),
    ("verifier kind, verifier purpose", "B: kind and purpose at a verifier: it trusts a key that the holder knows", [believed]),
]
C = [
    ("U in seed", "C: the set in a seed: the key", [F(guessed, how="sibling")]),
    ("link seed in seed", "C: the link seed in it: the same", [F(guessed, how="public")]),
    ("U in mask, hash in mask", "C: set and hash in a mask: the same", [F(guessed, how="masks")]),
    ("receivers outside U", "C: receivers outside the set: the same", [F(guessed, how="receiver")]),
    ("word to hand, records at a handing, record in seed", "C: the word, the tests on the record and the record in a seed: the same", [F(guessed, how="record")]),
    ("maker signed", "C: the maker's signature: the same", [F(false_first, signed=False)]),
    ("maker formed", "C: the maker is formed: the same", [F(false_first, signed=True)]),
    ("list tested", "C: the test of the list: the key from two groups", [F(unequal, how="list")]),
    ("list in V", "C: the list in V: the same", [F(unequal, how="lists")]),
    ("hash at take, hash formed", "C: the hash is tested at a take and formed in a batch: the same, in an import", [squares]),
    ("all whole, list tested", "C: all seeds are whole, and the test of the list: the same, after a seed is torn", [F(unequal, how="torn")]),
    ("sid in key, sid in stream", "C: the batch in a key and its stream: the key from two batches", [F(same_tape, B=1)]),
    ("sid in key", "C: the batch in a key: the key from a disclosure", [shown_keys]),
    ("own place", "C: a place for each value: the key from two attempts", [F(same_tape, B=2)]),
    ("all sets", "C: all sets: the key", [named_sets]),
    ("seeds never shown", "C: no seed is shown: the key from a disclosure", [disclosed]),
    ("shared seeds go", "C: seeds go with the link seed: the key, late", [late_seeds]),
    ("least maker", "C: the least maker: the honest parties make no key", [second_maker]),
    ("first stands", "C: the first seed stands: honest holders run no batch", [later_seed]),
    ("list stored", "C: the stored list: the same, after an import", [lost_list]),
    ("seeds before a store", "C: seeds before a store: the same, after the old name is erased", [F(hostage, how="none"), F(hostage, how="one")]),
    ("hash at take, hash formed at a store", "C: the hash is tested at a take and formed at a store: the same", [F(hostage, how="told")]),
    ("form of the next record", "C: these rows follow the form of the next record: the same", [F(hostage, how="lists")]),
    ("one list", "C: one list in all acknowledgements: the same", [F(hostage, how="lists")]),
    ("list in an acknowledgement", "C: the list under an acknowledgement: the same", [F(hostage, how="claimed")]),
]


def alone(rows):
    """Each rule that is dropped with others and has no row of its own, on the plays of all its rows."""
    out = {}
    for rules, _, plays in rows:
        for r in set(rules.split(", ")) - {x[0] for x in rows}:
            if ", " in rules: out[r] = out.get(r, []) + plays
    return [(r, r + " alone", out[r]) for r in dict.fromkeys(x for rules, _, _ in rows for x in rules.split(", ")) if r in out]


IDLE = alone(A + B + C) + [
    ("kind of statement", "a kind of statement", [wrong_c, wrong_matrix]), ("KEM key signed", "the signature on the KEM key", [other_kem]), ("KEM key signed, own KEM key", "this and the holder's own key", [other_kem]),
    ("bits at the holder", "bits at the holder", [verdicts]), ("key in d", "rho and t under the signature on d", [replayed, other_matrix]), ("echo on d", "the echo on d", [two_writings]),
    ("record in mask", "the record in a mask", [F(guessed, how="masks"), F(guessed, how="record")]), ("U in key, U in stream", "the set in a key of a batch and its stream", [F(guessed, how="sibling")])]
LIMITS = [
    ("a fault in c between digest and use: the key", F(wrong_c, fault="used c"), {"the fault before the digest": wrong_c}),
    ("a fault in the matrix between digest and use: the key", F(wrong_matrix, fault="used A"), {"the fault before the digest": wrong_matrix}),
    ("T - f members with the same fault in c: their shares leave", same_fault, {"one such member": F(same_fault, how="one")}),
    ("a dealt zero, one fault beside f corrupt members in one batch: the key", one_batch, {"f - 1 corrupt members and faults in two batches": adding}),
    ("f + 1 identity keys of an import's record, one from a host that keeps its master seed, after a move: the key from the holder's verdicts", changed_gifts,
     {"f keys": F(changed_gifts, how="one key"), "this master seed erased": F(changed_gifts, how="erased"), "the holder's seeds erased": F(changed_gifts, how="stop")}),
    ("f + 1 link seeds of members after a stop: the key", open_links, {"f seeds": F(open_links, how="one seed"), "the members' seeds erased": F(open_links, how="erased")}),
    ("d held back until after a stop: members store and sign", held_back, {"the members' seeds erased": F(held_back, how="erased")}),
    ("one member withholds its signature: the holder keeps the key", withheld, {"all signatures": F(withheld, how="all")}),
    ("the holder's caller shows two keys: the label is used up", two_keys, {"one key": F(two_keys, how="one")}),
] + [("a silent maker bars %s" % text, F(silent_maker, kind=kind), {"its seeds handed": F(silent_maker, kind=kind, how="handed")}) for kind, text in (("make", "a key generation"), ("import", "an import"), ("move", "a move"))] + [
    ("a false hash that a newcomer cannot test bars the proof of a move", barred_proof, {"the true list": F(barred_proof, how="true")}),
]
controls(check, A + B + C, IDLE, HONEST, World)
for text, play, others in LIMITS:
    got = {name: int(bool(x(World()))) for name, x in {"": play, **others}.items()}
    check("under all rules, %s: %d of 1, and %s" % (text, got[""], ", ".join("%d of 1 with %s" % (got[x], x) for x in others)), got.pop("") and not any(got.values()))
print("%d rows with %d plays (A %d, B %d, C %d), %d drops with no play found, and %d moves under all rules" % (len(A + B + C), sum(len(x[2]) for x in A + B + C), len(A), len(B), len(C), len(IDLE), len(LIMITS)))
print("a batch of an import is void with chance 2^%.1f at 8 spares" % math.log2(math.comb(11272, 9) / 8380417 ** 9))
sys.exit(1 if bad else 0)
