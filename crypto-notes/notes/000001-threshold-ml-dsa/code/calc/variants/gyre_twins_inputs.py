"""Gyre with a coordinator under copies: parties take messages and make the tests of Tables 1 and 2 (proofs/resets-gyre.md, section 3).

Run: python3 gyre_twins_inputs.py   (about four minutes)
Models: callers, members, newcomers, a verifier and an honest coordinator with its replay, over the field of 2^31 - 1, with real dealings, pads, tokens, seals, tags, echoes, votes, one fold of the check,
robust openings and gifts, and an ideal KEM and ideal signatures. The key has two values. A nonce has 31 bits for each, from opened squares, and a response is the nonce plus a scalar challenge times the key.
Each pair of these bits has one product under a mask. This stands in for the slots of A.3 (specs/gyre.md), and carries the last step of the plays on split views. A link is a name, which plays give truly.
Not modelled: the circuits of part A, several folds, the extension field, the public test, stock signatures, byte formats, labels that rise, notices and loads from older images.
A play reads only messages, supplied draws and the state of corrupt parties.
"""
import sys
from functools import partial as F

from _gyre_twins_names import *
from _inputs_kit import controls

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def honest(size, byte, to, after, slow=None):
    """Key generation, two messages in one batch, a move with erasure, and a message on the first T new parties."""
    def signs_(net, K, who, msgs):
        got = Lead(net).serve(K.task("sign", B=len(msgs)), {j: K.at[j] for j in who}, [(m, K.approvals(m)) for m in msgs])
        for k, (m, w, psi, sid) in enumerate(got or ()):
            at = tuple(j for s, j in net.bits if s == sid)
            bits = mul(lag(at, (0,)), np.array([net.bits[sid, j][k] for j in at]))[0]
            if not set(bits) <= {0, 1} or ((nonce(bits) + challenge(K.pk, m, w) * K.key() - psi) % p).any():
                return False
        return bool(got) and len(got) == len(msgs)

    def run(net):
        A = Com(net, *size, byte).born()
        trusted = Verifier(net, A.r).trust(t=A.task("keygen") | dict(name=None, pk=None), pk=A.pk, name=A.name, certs=A.certs)
        if slow:
            A.at[slow].lie = lie(say={"all": None})
        key, B = A.key(), Com(net, *to, after, (), A)
        ok = trusted and signs_(net, A, A.at, [b"one", b"two"]) and move(A, B) and B.falls(key) and signs_(net, B, range(1, to[1] + 1), [b"three"])
        print("     %d of %d, f = %d, byte %s, to %d of %d, byte %s%s: %s, %d refusals" % (size[1], size[0], size[2], byte, to[1], to[0], after, ", one silent" * bool(slow), "true" if ok else "FALSE", len(net.refused)), flush=True)
        return ok and not net.refused
    return run


HONEST = [honest((3, 3, 1), (0, False), (4, 3, 1), (1, False)), honest((4, 3, 1), (1, True), (7, 5, 2), (2, False)), honest((7, 5, 2), (2, False), (7, 5, 2), (2, True)),
          honest((7, 5, 2), (4, True), (5, 5, 2), (0, False)), honest((7, 5, 2), (1, False), (3, 3, 1), (1, True), 3), honest((7, 5, 2), (2, True), (9, 6, 2), (2, False), 1)]
KEYS = [
    ("range at label, range in task", "the byte in range: a move loses the key", [F(lost, byte=(5, False)), F(lost, byte=(5, True))]),
    ("noted", "the noted byte: one twin gives the key of a key generation under another byte", [F(noted, byte=(0, False))]),
    ("noted, range in task", "both tests on a purpose with no byte: the same", [F(noted, byte=None)]),
    ("byte hashed", "the purpose hashes the byte: the key, by e_0 = 0 or by twins with no option", [altered, F(split, how="option")]),
    ("hedge", "the hedge of the link seed: the key with no twin", [raw]),
    ("form from record", "the form from the record: the key, by forged tags toward one twin", [F(played, how="form")]),
    ("seed free", "no key generation under a seed with a name: the key, if all sources repeat", [again]),
    ("old record", "quorums from the old record: the key from gifts beside a disclosure", [giving]),
    ("draw hashed", "the link seed beside the draw of a hello: the key with no twin", [drawn]),
    ("objection signed", "an objection is signed: the key, by forged tags", [F(played, how="unsigned")]),
    ("names dealer", "an objection names the dealer: the same", [F(played, how="reused")]),
    ("size of M", "quorums from the size of M: the key from two sets of dealers, in a batch that shrinks", [dealers]),
    ("tags under links", "tags under links: the key, by forged tags", [F(played, how="base")]),
    ("apart from mask", "a key of tags apart from the mask: the same", [F(played, how="mask")]),
    ("sid in statement", "the batch in a statement: the key from signatures on old votes, with no twin", [F(beside, how="signed")]),
    ("sid in key, sid in tag, sid in statement", "the batch in key, tag and statement: the same from their tags", [F(beside, how="old")]),
    ("S needed", "a seal set in each request for parts: the key from split views", [F(split, how="absent")]),
    ("S size", "h members in S: the same", [F(split, how="small")]),
    ("S distinct", "distinct members in S: the same", [F(split, how="repeat")]),
    ("seals", "seals: the same", [F(split, how="seals")]),
    ("token node", "the node in a token: the same", [F(split, how="node")]),
    ("token order", "sender and receiver in a token: the same", [F(split, how="order")]),
    ("seal group", "the group in a seal: the same", [F(split, how="groups")]),
    ("seal block", "the block in a seal: the same", [F(split, how="blocks")]),
    ("view quorum", "h_lock at the first echo: the same, with no option", [F(split, how="lock")]),
    ("vote quorum", "h_vote: the key from a disclosure beside a use", [F(beside, how="twins")]),
    ("seed only", "a disclosure shows the seed only: the key, by forged tags", [F(played, how="shown")]),
    ("use quorum", "h_use: the key from two messages", [messages]),
    ("distinct senders", "distinct senders: the same, with no twin", [repeated]),
    ("senders inside", "senders inside P: the same at 5 of 8, with two twins", [outsider]),
    ("verifier byte", "the byte at a verifier: it trusts a key that one twin gives", [believed]),
    ("sid once", "no batch opens twice: the key, if all sources repeat", [reopened]),
]
SPLITS = [F(split, how=x) for x in ("seals", "node", "order", "groups", "blocks")]
IDLE = [("noted", "the noted byte alone, on a purpose with no byte", [F(noted, byte=None)]), ("range at label", "the range at the caller alone", KEYS[0][2]), ("range in task", "the range in a task alone", KEYS[0][2] + [F(noted, byte=None)]),
        *[(x, y, [F(beside, how="old"), F(beside, how="signed")]) for x, y in (("sid in key", "the batch in the key alone"), ("sid in tag", "the batch in the tag alone"), ("sid in key, sid in tag", "the batch in both"))],
        ("S inside", "S inside P", [F(split, how="outside")]),
        ("complainer reads none", "the rule that no request is read after a complaint", [framed(k, lie(deal_=([5], True)), lie(deal_=([4],)), sealed=True) for k in ("sign", "keygen", "reshare")]),
        *[(x, y, SPLITS) for x, y in (("token set", "S in a token"), ("seal set", "S in a seal"), ("token set, seal set", "S in both"), ("seal node", "the node in a seal"), ("seal member", "the member in a seal"))]]
controls(check, KEYS + NAMES, IDLE, HONEST, World)
print("%d rows with %d plays, and %d drops with no play found" % (len(KEYS + NAMES), sum(len(x[2]) for x in KEYS + NAMES), len(IDLE)))
sys.exit(1 if bad else 0)
