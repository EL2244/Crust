"""The centred row of a block, on messages (proofs/block-sessions.md, Table B).

Run:  python3 block_centred_inputs.py   (about three minutes)

Real: ML-DSA-65 keys, the three parameter sets of Table 1, rows over F_{P^3}, Lift, the pick on a file, the four rounds with pads and the cover, and the verifier of the package cryptography.
Ideal: the dealt keys, the engine with the loading of the key, and a Gaussian nonce at the variance of lines. A block has at most 16 attempts, none of them void, and 3 signers stand for 40.
A file has 4,608 bytes and no reduced basis, and eight rounding steps stand for Centre. A party drops a field that a kept rule forms, where Table B refuses the message.
"""
import os
import sys

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

from _block_centred import *

KEYS, MSG, OTHER, FILE = [Key(1, 4), Key(2, 5), Key(3, 6), Key(4, 4)], b"\0\3ctxblock", b"\0\3ctxnever approved", made(1)
unit = lambda e: np.eye(256, dtype=np.int64)[e % 256]
bad, count, ran = [], dict(attempts=0, signed=0, refused=0, moved=0), {}


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.truth = {}


class Lead:
    """The coordinator and the applications. It holds no secret. The methods true, leak and key are the judge's."""

    def __init__(s, net, T=2, N=2, bad=(2,), lean=False, place=1):
        s.net, s.bad, s.rid, s.all = net, bad, 0, list(range(1, N + 1))
        k = {(K.file, i, j): net.rng.bytes(32) for K in KEYS for i in s.all for j in s.all if i < j}
        s.p = {j: Signer(net, j, T, N, {K.file: K for K in KEYS}, {(K.file, l): k[K.file, min(l, j), max(l, j)] for K in KEYS for l in s.all if l != j}, lean, j in bad) for j in s.all}
        s.ask(s.all, "serve", place=place)

    def ask(s, to, name, other={}, **msg):
        out = {j: getattr(s.p[j], name)(**msg | other.get(j, {})) for j in sorted(to, key=lambda j: j in s.bad)}
        return None if any(x is None for x in out.values()) else out

    def task(s, na, S, K, file, other={}, hand=True, **extra):
        named = dict(part=H("basis", file)) | (dict(file=file) if hand else {}) if file else {}
        return s.ask(S, "task", other, key=K.file, S=S, na=na, **named | extra)

    def block(s, na=6, S=None, K=0, file=FILE, other={}, hand=True, **extra):
        S, K = S or s.all, KEYS[K]
        nonces = s.task(na, S, K, file, other, hand, **extra)
        got = nonces and s.ask(S, "start", nonces=dict(sorted(nonces.items())))
        if not got:
            return None
        E = Engine(np.random.default_rng(s.net.rng.integers(2**62)), K, S, na, ROWS[got[S[0]][1]])
        tags = s.ask(S, "loaded", dw=[sum(x) % P for x in zip(*[s.p[j].load(**E.part[j]) for j in S])])
        return s.ask(S, "ready", {j: dict(tags={l: tags[l][j] for l in S if l != j}) for j in S}) and dict(sid=got[S[0]][0], S=S, K=K, E=E, file=file, na=na)

    def approve(s, B, msg=MSG, who=None): s.ask(who or B["S"], "approve", key=B["K"].file, sid=B["sid"], msg=msg)

    def sums(s, R, name, **msg):
        out = s.ask(R["B"]["S"], name, rid=R["rid"], **msg)
        return out and [sum(x) % P for x in zip(*out.values())]

    def one(s, B, attempts, msg=MSG):
        s.rid += 1
        R = dict(B=B, rid=s.rid, list=attempts, mu=B["K"].mu(msg))
        R["W"] = s.sums(R, "one", sid=B["sid"], attempts=attempts, msg=msg)
        return R["W"] and R

    def upto(s, R, shift=0, told={}, **how):
        """Rounds 2 and 3. told holds further fields of the reply to round 1, and how says on which values the coordinator picks."""
        B = R and R["B"]
        v = R and s.sums(R, "two", W=R["W"], **told)
        if not v:
            return None
        R["on"] = [(a, x) for a, w in zip(R["list"], R["W"]) for x in [B["K"].chosen(R["mu"], w.tobytes(), **dict(file=B["file"]) | how)] if x]
        R["d"] = s.sums(R, "three", v=[(x + shift) % P for x in v])
        return R

    def four(s, R, d=None):
        z = R and s.sums(R, "four", d=d or R["d"])
        return [(a, x, y % Q) for (a, x), y in zip(R["on"], z)] if z else []

    def signed(s, B, msg, out, part="o"): return [(a, x) for a, x, z in out for g in [B["K"].assemble(z, x, x[part])] if g and B["K"].valid(msg, g)]
    def true(s, B, a, x): return (sum(s.net.truth[B["sid"], j, a] for j in B["S"]) + B["K"].times(x["c"], B["K"].s1)) % Q
    def leak(s, B, out): return any((z == s.true(B, a, x)).all() and not B["E"].bit(a, x) for a, x, z in out)

    def key(s, B, out):
        """Two responses on one nonce give the key."""
        return any(k is not None and (k == B["K"].s1 % Q).all() for a, x, z in out for b, y, w in out if a == b and x["ct"] < y["ct"] for k in [B["K"].quotient((z - w) % Q, x["c"] - y["c"])])

    def run(s, B, **how):
        """One request for each attempt, on consents. Gives the responses."""
        out = []
        for a in range(B["na"]):
            s.approve(B)
            out += s.four(s.upto(s.one(B, [a]), **how))
        return out


def steer(road, lean=False, hand=True):
    """After W has opened, the coordinator seeks a value under which the challenge starts with six zero bits. The move works if a signature carries this challenge and the file of the task gives another."""
    def play(W):
        C = Lead(W, lean=lean)
        B = C.block(hand=hand)
        for a in range(6 if B else 0):
            C.approve(B)
            C.ask(B["S"], "bring", file=FILE)
            R = C.one(B, [a])
            K, w = B["K"], R["W"][0].tobytes()
            rule, at = K.chosen(R["mu"], w, FILE), int(np.abs(centre(K.unpack(R["W"][0])[:256], 1024)).argmax())
            if road == "k":
                tries = (dict(k=k) for k in K.ranking(R["W"][0], FILE))
            elif road == "u":
                tries = (dict(u=(unit(e) + unit(e // 256)).tobytes()) for e in range(2048))
            elif road == "tables":
                tries = (dict(head=make(np.frombuffer(FILE[:256], np.int8), unit(e) - unit(e // 256 + 9))[:512]) for e in range(2048))
            else:
                tries = (dict(file=FILE[:512] + make(unit(0), unit(0), [unit(at), unit(e) + unit(e // 256)])[512:]) for e in range(2048))
            how = next(h for h in tries for x in [K.chosen(R["mu"], w, **dict(file=FILE) | h)] if x and x["ct"][0] < 4 and not (rule and rule["ct"] == x["ct"]))
            file = how.get("file") or how.get("head", FILE[:512]) + FILE[512:]
            if road in ("task", "tables"):
                C.task(4, B["S"], K, file)
            if road == "swap":
                C.ask(B["S"], "swap", part=H("basis", FILE), file=file)
            if C.signed(B, MSG, C.four(C.upto(R, told=how if road in ("reply", "u", "k") else {}, **how))):
                return True
    return play


def other(road):
    """Before the request, the kept bytes change or a task names another file. The move works if a signature comes on this other file."""
    def play(W):
        C, file = Lead(W, lean=True), made(2)
        B = C.block()
        C.ask(B["S"], "swap", part=H("basis", FILE), file=file) if road == "swap" else C.task(4, B["S"], B["K"], file)
        return C.signed(B, MSG, C.run(B, file=file))
    return play


def columns(W):
    """After W has opened, a task of a second key names the same file. The move works if a true response opens under another challenge than Pick gives."""
    C = Lead(W, lean=True)
    B = C.block()
    for a in range(6):
        C.approve(B)
        R = C.one(B, [a])
        C.task(4, B["S"], KEYS[3], FILE)
        rule = B["K"].chosen(R["mu"], R["W"][0].tobytes(), FILE)
        if any((z == C.true(B, a, x)).all() and x["ct"] != (rule and rule["ct"]) for a, x, z in C.four(C.upto(R, columns=KEYS[3]))):
            return True


def lost(how, files=ROOM + 1):
    """Two honest signers and an honest run of three requests. An earlier block names another file, an outsider brings files to party 1, later tasks bring files, or the kept bytes of party 1 change.
    The move works if the block gives no response. On changed bytes no response comes under all rules too, and party 2 spends in both cases: there the move works if party 1 spends attempts and consents."""
    def play(W):
        C, more = Lead(W, 2, 2, (), True), [made(2 + n) for n in range(files)]
        how == "earlier" and C.block(3, file=more[0])
        B = C.block(3)
        for file in more if how in ("bring", "task") else []:
            C.p[1].bring(file=file) if how == "bring" else C.task(4, B["S"], B["K"], file)
        how == "swap" and C.p[1].swap(part=H("basis", FILE), file=more[0])
        return B and not C.run(B) and (how != "swap" or len(C.p[1].batches[B["sid"]]["spent"]) == 3 and not C.p[1].consents)
    return play


def unequal(how):
    """Two honest signers are ready under one name and hold two files."""
    def play(W):
        C, other = Lead(W, 2, 3, (3,)), made(2)
        B = C.block(4, other={2: dict(file=other) | (dict(part=H("basis", other)) if how == "part" else {})})
        return B and C.p[1].batches[B["sid"]]["copy"] != C.p[2].batches[B["sid"]]["copy"]
    return play


def outside(how):
    """A signature on a file under a key of the low digit 5, or under a key of the low digit 4 with no file or from the third set."""
    def play(W):
        C = Lead(W)
        B = C.block(8, **dict(file=dict(K=1), none=dict(file=None), row=dict(row=2))[how])
        return B and (how != "row" or B["E"].row is ROWS[2]) and C.signed(B, MSG, C.run(B))
    return play


def mixed(what):
    """A block of four signers, then tasks for three. A response opens under a test whose chance to accept is off e^theta by over 10^-6, as computed from the window or from the factor and the key."""
    def play(W):
        C = Lead(W, 3, 4, (2, 3))
        B = C.block(8)
        K, row, used = B["K"], B["E"].row, lambda a: W.truth[what, B["sid"], 1, a]
        for S in ([1, 2, 3], [2, 3, 4]):
            C.task(4, S, K, FILE)
        off = lambda a, x: K.lean(*used(a), row["B"]) if what == "window" else abs((used(a) - row["g1"] ** 2) * int(x["form"][256:] @ K.gamma)) / (6 * LINES)
        return any((z == C.true(B, a, x)).all() and off(a, x) > 1e-6 for a, x, z in C.run(B))
    return play


def hostile(file, test="before"):
    """A file that is fixed with the task, and true replies. Blocks run until two signatures have come, or for 96 attempts. The move works if two signatures in a row have challenges that start with six zero bits."""
    def play(W):
        C, got, n = Lead(W), [], 0
        while len(got) < 2 and n < 96:
            B = C.block(6, file=file)
            if not B:
                break
            got, n = got + [x["ct"][0] < 4 for _, x in C.signed(B, MSG, C.run(B, test=test))], n + 6
        for rule in W.drop:
            ran.setdefault(rule, []).append((len(got), n))
        return any(x and y for x, y in zip(got, got[1:]))
    return play


def forge(how):
    """Under late approval, a signature on a message that party 1 never approved."""
    def play(W):
        C = Lead(W, place=4)
        B = C.block()
        for a in range(6):
            R = C.upto(C.one(B, [a], OTHER))
            if how == "note":
                C.p[1].serve(place=1)
            if C.signed(B, OTHER, C.four(R)):
                return True
            C.p[1].serve(place=4)
    return play


def probed(W):
    """Under late approval, eight requests with no consent, each with a name of its own, hold the attempts 8 to 15 and show the keys of their test rows and cell rows. The reply that they give opens rejected responses in a ninth request, on one consent."""
    C = Lead(W, place=4)
    B, top, reply = C.block(16), list(range(8, 16)), []
    R = [C.upto(C.one(B, top))] + [C.upto(C.one(B, [k] + top), shift=k * P // 8 or 1) for k in range(8)]
    if all(R):
        for t in range(8):
            d = [R[0]["d"][t]] + [r["d"][t + 1] for r in R[1:]]
            X = [x for k in range(1, 8) for x in [(d[k + 1] - d[0] + mul(k * P // 8, d[0] - d[1], P)) % P] if x.any()]
            reply.append((d[0] + X[0]) % P if X else d[0])
        C.approve(B)
        return C.leak(B, C.four(R[0], reply))


def restarted(W):
    """After a signature and a restart, the same attempt on another message."""
    C = Lead(W)
    B = C.block()
    for a in range(6):
        C.approve(B)
        R = C.upto(C.one(B, [a]))
        out = C.four(R)
        if C.signed(B, MSG, out):
            [p.restart() for p in C.p.values()]
            C.approve(B, MSG + b"2")
            return C.key(B, out + C.four(C.upto(C.one(B, [a], MSG + b"2")), R["d"]))


def tally(C, B, msg, out, attempts):
    """Responses open exactly on accepted attempts, and with u left out of z none signs."""
    moved = [y for y in out if (y[1]["o"] != y[1]["plain"]).any()]
    count.update(attempts=count["attempts"] + attempts, signed=count["signed"] + len(C.signed(B, msg, out)), moved=count["moved"] + len(C.signed(B, msg, moved)))
    return all((z == C.true(B, a, x)).all() == B["E"].bit(a, x) for a, x, z in out) and not C.signed(B, msg, moved, "plain")


def honest(N, K, na, per=1, lean=False, place=1, again=None):
    """Two files serve one key. Under late approval each third message finds no consent. again runs a further block on a kept file, at once or after a restart."""
    def run(W):
        C, ok = Lead(W, 2, N, (), lean, place), True
        files = [made(3), made(4)] if K == 0 else [None]
        blocks = [C.block(na, K=K, file=f) for f in files]
        for n, t in enumerate(range(0, na, per)):
            for B in blocks:
                msg, no = MSG + b"%d" % n, place == 4 and n % 3 == 2
                C.approve(B, msg, C.all[1:] if no else None)
                out = C.four(C.upto(C.one(B, list(range(t, t + per)), msg)))
                ok &= not (no and out) and tally(C, B, msg, out, per)
        if again:
            again == "restart" and [p.restart() for p in C.p.values()]
            B = C.block(6, file=files[-1], hand=False)
            out = C.run(B)
            ok &= tally(C, B, MSG, out, 6) and len(C.signed(B, MSG, out)) > 0
        count["refused"] += W.refused.count((1, "four", "consent"))
        return ok and all(r == "consent" for _, _, r in W.refused)
    return run


def repeats(W):
    """With v0 = 0 each attempt ends with no pick."""
    C = Lead(W, 2, 3, ())
    B = C.block(6, file=FLAT)
    return C.run(B) == [] and not W.refused and not C.p[1].R


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


two = lambda f: [f, f]
FLAT = make(0 * unit(0), unit(5))
TABLE = (("file by the digit", "only the low digit 4 has a file: a key of the digit 5 signs on one, and a key of the digit 4 with none", [outside("file"), outside("none")]),
         ("hash at C1", "the part is the hash of the file in hand: two honest signers are ready on two files", two(unequal("file"))),
         ("hash in the name", "it enters sid: the same", two(unequal("part"))),
         ("kept under its hash, a named file stays", "a file is kept under its hash and not in one slot, and a named file is not replaced: after one file from an outsider or from a later task, a block of honest parties gives no response", [lost("bring", 1), lost("task", 1)]),
         ("a named file stays", "a file that a live batch names is not dropped: after three such files, the same", [lost("bring"), lost("task")]),
         ("read at the request", "the second reading comes before the spending, on changed bytes: the party whose file failed spends attempts and consents for no response", two(lost("swap"))),
         ("set from the size", "the set is formed: a key of the digit 4 signs on the third set", two(outside("row"))),
         ("window of the batch", "the window is of the batch's set: a response opens under a test that leans", two(mixed("window"))),
         ("factor of the batch", "the factor is: the same", two(mixed("factor"))),
         ("no file in the reply", "the reply to round 1 names no file: a chosen challenge", two(steer("reply"))),
         ("copy of the batch", "Pick reads the copy of its batch: the same", two(steer("task"))),
         ("hash again, read at the request", "a second reading is tested, and comes before W opens, on changed bytes: the same", two(steer("swap", True))),
         ("hash of the batch, read at the request", "on the hash that the batch keeps, before W opens: the same", two(steer("task", True))),
         ("tables of the batch", "tables of products are formed from the file of the batch: the same", two(steer("tables"))),
         ("u", "u is formed: the same", two(steer("u"))), ("offset", "the offset is formed: the same", two(steer("k"))),
         ("tables of the key", "tables are formed from the columns of the own key: a response opens under another challenge", two(columns)),
         ("hash again", "a second reading is tested, on changed bytes: a signature on another file", two(other("swap"))),
         ("hash of the batch", "on the hash that the batch keeps: the same", two(other("task"))),
         ("consent", "late approval, consent: a forgery", two(forge("none"))), ("note of round 1", "the note of round 1: a forgery", two(forge("note"))),
         ("spent before round 1", "attempts are spent before round 1: a rejected response shows", two(probed)), ("unspent", "the test on spent attempts: the same", two(probed)),
         ("memory only", "a restart drops the block: the key", two(restarted)))
IDLE = (("length", "the length", [hostile(FILE[:1024]), hostile(FILE + FILE[512:])]), ("holds the file", "the file in hand at C1 alone, on changed bytes", two(steer("swap", hand=False))),
        ("kept under its hash", "the hash as the name of a kept file alone", [lost("earlier"), lost("bring"), lost("task")]),
        ("a named file stays", "the rule that a named file stays, on one file", [lost("bring", 1), lost("task", 1)]),
        ("distinct points", "the refusal of equal points", two(hostile(FLAT, None))), ("before any hash", "its place before any hash", two(hostile(FLAT, "late"))))

if __name__ == "__main__":
    controls(check, TABLE, IDLE, [honest(3, 0, 12, again="kept"), honest(3, 0, 8, 2, True, again="restart"), honest(4, 0, 8, 1, place=4), honest(3, 1, 9, place=4), honest(5, 2, 8, 4), repeats], World)
    joint = [(r.split(", "), plays) for r, _, plays in TABLE if ", " in r]
    check("the moves of the %d rows that join rules fail with either rule kept" % len(joint), not any(p(World(i, set(r) - {k})) for r, plays in joint for k in r for i, p in enumerate(plays)))
    g = np.random.default_rng(0)
    check("each window fits its own set", all(KEYS[0].lean(int(v), r["window"], r["B"]) < 1e-9 for r in ROWS for v in g.integers(0, P, 20)))
    check("the stock verifier took %(signed)d signatures from %(attempts)d attempts, %(moved)d of them with u other than 0; %(refused)d messages met a refusal in round 4" % count, count["moved"] > 0 and count["refused"] > 0)
    told = lambda rule: " and ".join("%d in %d" % x for x in ran[rule])
    check("with its test dropped, each file gave two signatures or more: %s attempts at another length; %s, and %s, with equal points" % tuple(map(told, ("length", "distinct points", "before any hash"))),
          min(n for xs in ran.values() for n, _ in xs) >= 2)
    print("     rows %d, plays %d, idle rows %d" % (len(TABLE), sum(len(x[2]) for x in TABLE), len(IDLE)))
    sys.exit(bool(bad))
