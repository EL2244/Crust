"""Tables A and B of proofs/block-sessions.md in one run, on messages from the first task to a signature.

Run:  python3 block_joined_inputs.py   (about three minutes)

Real: ML-DSA-65 keys made in a session, the verifier of the package cryptography, the nonce on lines from shared signs, digests, tags, commitments, tosses 1 and 2, pads, both forms of Multiply on single values,
key rows with their check, test, digit, cell and cover rows, Lift, the pick on a file, four online rounds, dealing, resharing, marks and key files.
Scaled: blocks of 4 attempts on 11,280 lines of 8 points, sets of up to 3 and 5 signers, files of 4,608 bytes with eight rounding steps for Centre.
Ideal: the KEM, products, the circuits for trits, noise, masks and cells, the final check (one lane on the party's own formulas), and Reveal in key generation. The adversary may read an upload, and each check on it then fails (block_engine_key.py plays such a read on the messages of the engine). An honest upload serves its own session only. Tosses 3 and 4, C9 and C11 are left out, and of the conversion rows only one tied mask in a resharing is played.
Raised: 40% of the candidates for a mask in the last block of each honest life, and 50 and 70% in the plays on a mask above P, come from [P, 120 * 2^37), where 44 fresh bits put 0.09%.
The coordinator reads digests and other public values from the memory of a party.
"""
import os
import sys

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

from _block_joined_plays import *

World.ASIDE = ("pad prep", "pad load", "pad share", "pad online", "the share that C1 read", "read at the request", "hash again",
               "the consent names block and sharing", "the share is of this list", "at least T in S", "the key file of the block's share",
               "false bytes give way", "the copy leaves after the test", "no matrix is read from the store")
bad, count = [], dict(blocks=0, attempts=0, signed=0, void=0, files=0)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def tally(r, msg=MSG):
    """The nonces meet the definition, and responses open exactly on accepted attempts."""
    live, ok = len(r.B(r.S[0])["A"]), exact(r)
    out = spend(r, msg)
    count.update(blocks=count["blocks"] + 1, attempts=count["attempts"] + live, void=count["void"] + NA - live, signed=count["signed"] + sum(bool(signature(r, R)) for R in out))
    return ok and all(true(r, R) == bit(r, R) for R in out)


def life(byte, T, N, N2):
    """A spoiled key generation and a second try, three blocks side by side in both forms, a key file, a move, the new key file, and a block of the new committee."""
    def run(W):
        g = Group(W, T, N, byte, lean=N == 3)
        def lie(name, j, c, p):
            if name == "toss":
                c["sum"][5] = (c["sum"][5] + 1) % P
        ok = not g.generate(lie=lie).go() and not any(x.disk["shares"] or x.mem for x in g.p.values()) and g.generate("c").go()
        W.refused.clear()
        rs = [g.block(), g.block(g.all[:T], "c", made(2)), g.block(g.all[-T:], hand=False)]
        while any(r.out is not None and r.at < len(r.steps) for r in rs):
            [r.step() for r in rs if r.at < len(r.steps)]
        ok &= all(r.out is not None and tally(r) for r in rs) and bool(filed(g))
        h = Group(W, T, N2, byte, order=1)
        ok &= g.move(h, g.all[:T], "uc"[byte & 1]).go()
        f = filed(h)
        [x.retire(**f) for x in g.p.values()]
        W.voids = .4
        r = h.block()
        count["files"] += 2
        return ok and r.go() and tally(r) and not any(x.disk["shares"] or x.mem for x in g.p.values()) and opened_key(g, {j: h.share(j) for j in h.all[-T:]}) and not W.refused
    return run


rand = lambda x: x + words(P, len(x), "shift")
TABLE = (("the final check", "the final check: the key, from an upload that was read", [spoiled]),
         ("the last echo waits for the check", "the last echo waits for it: sent one round early, it lets a party load beside an honest party that has stopped", [alone("check")]),
         ("tags of toss 1", "C4 on toss 1: two honest parties read two coins under one name", [two_coins]),
         ("tags of the last echo", "C4 on the last echo: a party loads beside an honest party that has stopped", [alone("check")]),
         ("tags of toss 2, tags of the last echo", "C4 on toss 2 and on the last echo: the same, on two views of the program", [alone("toss")]),
         ("toss 2 waits", "toss 2 waits for the last reply: a rejected response shows", [tries(weights)]),
         ("entry 9 is weighed", "entry 9 is weighed: a block is ready on a loading that is false in its MACs, and true in the key", [false(9, first, shows=off_mac)]),
         ("entry 17 is weighed", "entry 17: the same", [false(17, first, shows=off_mac)]),
         ("entry 13 is weighed", "entry 13: a rejected response shows", [false(13, lambda x: x + gram(5) * (np.arange(len(x)) < 128 * NA) * (np.arange(len(x)) % 128 == 0))]),
         ("entry 19 is weighed", "entry 19: the same", [false(19, rand)]), ("entry 20 is weighed", "entry 20: the same", [false(20, rand)]),
         ("entry 23 is weighed", "entry 23: a response opens on a mask above P", [false(23, np.ones_like, .5, above)]),
         ("entry 25 is weighed", "entry 25: a rejected response shows", [false(25, lambda x: x + UP * (np.arange(len(x)) < len(x) // 121))]),
         ("entry 27 is weighed", "entry 27: honest parties store shares of another vector", [off_key]),
         ("void attempts are dropped", "void attempts are dropped: a response opens on a mask above P", [tries(void)]),
         ("direction in the stream", "a stream for each direction: two directions share their public signs", [ways]),
         ("coin of the own session", "the coin is of the own session: two live blocks share their public signs", [shared]),
         ("scales of the own block", "scales and dithers are of the own block: a response opens on other scales than its test", [scales]),
         ("C6", "C6 on the key rows: a rejected response shows", [loaded("plain")]),
         ("the check share waits", "the check share waits for the echo of commitments: the same", [loaded("early")]),
         ("own entry of the committed check, own entry of the opened check", "C2 on both lists of this check: the same", [loaded("own")]),
         ("tags of the opened check", "C4 on the openings of this check: two honest parties are ready on two lists of commitments", [two_lists]),
         ("tags of the committed check, tags of the opened check, pad check", "C4 on both echoes of this check, and its pad: the same, on two views of the loading", [two_views]),
         ("digit rows in the check", "digit rows: a response opens on a false commitment", [online(2, 300, lambda r, out: any(true(r, R) for R in out))]),
         ("the test row in the check", "the test row: a rejected response shows", [online(3, UP, leak)]),
         ("consent to sign", "consent to sign: a forgery", [tries(forged, 2)]), ("unspent", "spent attempts: a rejected response shows, from three requests side by side", [tries(probed)]),
         ("unspent, round 4 erases the attempt", "with the erasure in round 4: the key, from two requests in a row and from two side by side", [tries(twice, 3), tries(woven)]),
         ("framed", "framing: a string that begins with 255 is signed", [tries(string, 2)]), ("the mark", "the mark: a key file is signed with no mark", [unmarked]),
         ("form in the name", "the form enters sid: two honest parties run two forms under one name", [one_name("form")]),
         ("part in the name", "the hash of the file enters sid: two honest parties are ready on two files", [one_name("file")]),
         ("one byte at an old party", "one byte in a resharing, at old parties: the key moves to a corrupt committee of another byte", [moved("to")]),
         ("one byte at a new party", "at new parties: a key of the digit 5 from a corrupt committee signs on the third set", [moved("from")]),
         ("one byte at an old party, one byte at a new party", "at both: the same, with an honest party on each side", [moved("byte")]),
         ("consent to move", "consent to move: the key", [moved("word")]),
         ("the order rises", "the order number rises: an old share outlives the key file, and a late fall gives the key", [moved("order")]),
         ("a key file ends blocks", "a key file ends blocks: a retired committee signs", [moved("blocks")]),
         ("a key file erases the share", "it erases the share: a late fall gives the key", [moved("share")]),
         ("equal seeds", "equal seeds: a new party stores a seed that the adversary named", [seeds([1])]), ("tags of the seed", "C4 on the seed: the same", [seeds([1, 2])]),
         ("tags of the echo after storing", "C4 after storing: a mark beside an honest party with no share", [early_mark]),
         ("one key at the store", "one key, tested at storing: a place holds two keys", [second(True)]),
         ("one key at C1, one key at the store", "and at C1: the same, one after the other", [second(False)]),
         ("size of S in a resharing", "the size of S in a resharing: four old parties move a key of the digit 5", [taken("size")]))
TABLE += tuple((rule, rule + ": C1 took the task", [taken(what)]) for rule, what in (
    ("form named by the application", "form"), ("no attempts in a key session", "na"), ("no file in a key session", "file"), ("consent to make", "make"), ("keys drawn for this use", "flag"),
    ("one committee for these keys", "list"), ("no key in both", "both"), ("the told key", "key")))
IDLE = (("tags of toss 2", "C4 on toss 2 alone", [alone("toss")]), ("C7 on bits", "C7 on bits", [false(23, lambda x: x + 2, shows=False)]), ("C5 on the check", "C5 on the check of the key rows, on one other opening (a search over openings needs about P^3 = 2^132 calls of the hash)", [loaded("again")]),
        ("own entry of the committed check", "C2 on the commitments alone", [loaded("own")]), ("own entry of the opened check", "C2 on the openings alone", [loaded("own")]),
        ("tags of the committed check", "C4 on the commitments alone", [two_views, two_lists]), ("pad check", "the pad of the check alone", [two_views]),
        ("tags of the committed check, tags of the opened check", "C4 on both echoes, while the pad stands, for two views of the loading", [two_views]),
        ("round 4 erases the attempt", "the erasure in round 4 alone", [tries(twice, 3), tries(woven)]), ("unspent", "the test on spent attempts alone, for two responses on one nonce (block_centred_scalars.py gets the key by another move)", [tries(twice, 3), tries(woven)]),
        ("one key at C1", "the test for one key at C1 alone", [second(False)]), ("part in the nonce", "the hash of the file in the nonce", [one_name("file")]))

if __name__ == "__main__":
    TABLE, IDLE = ([(a, b, c * 2 if len(c) == 1 else c) for a, b, c in rows] for rows in (TABLE, IDLE))
    controls(check, TABLE, IDLE, [life(*x) for x in ((0x05, 2, 3, 2), (0x06, 3, 5, 4), (0x14, 2, 4, 3), (0x15, 2, 2, 3), (0x16, 2, 3, 5), (0x34, 2, 3, 4), (0x35, 3, 3, 3), (0x36, 2, 2, 2))], World)
    joint = [(r.split(", "), plays) for r, _, plays in TABLE if ", " in r]
    check("the moves of the %d rows that join rules fail with any one of these rules kept" % len(joint), not any(p(World(i, set(r) - {k})) for r, plays in joint for k in r for i, p in enumerate(plays)))
    check("valid signatures: %(signed)d from %(attempts)d attempts in %(blocks)d blocks, beside %(void)d void attempts and %(files)d key files" % count, count["signed"] > 0 and count["void"] > 0)
    for form, word in (("c", "carry"), ("u", "hidden slot")):
        runs = {k: [carry(k, form=form)(World(s)) for s in (0, 1)] for k in ("lr", "ct", "Pk", "Pt", "Pc")}
        back = [carry(k, True, form)(World(0)) for k in runs]
        check("a false %s on a product that opens, or in a key row, ends the block: %d of 6" % (word, sum(out is None for k in ("lr", "ct", "Pk") for _, out in runs[k])), all(out is None for k in ("lr", "ct", "Pk") for _, out in runs[k]))
        check("in a test or cell row the block passes, and no rejected response shows", all(out is not None and not leak(r, out) for k in ("Pt", "Pc") for r, out in runs[k]))
        check("taken back by a cheater, it changes nothing: %d signatures in 5 blocks" % sum(bool(signature(r, R)) for r, out in back for R in out), all(out is not None and all(true(r, R) == bit(r, R) for R in out) for r, out in back))
    loose = [World(s) for s in (0, 1)]
    [setattr(W, "loose", True) for W in loose]
    check("an honest upload serves no other session; control: without this guard of the ideal engine the sources of a passing block show", not any(borrowed(World(s)) for s in (0, 1)) and all(borrowed(W) for W in loose))
    print("     rows %d, plays %d, idle rows %d" % (len(TABLE), sum(len(x[2]) for x in TABLE), len(IDLE)))
    sys.exit(bool(bad))
