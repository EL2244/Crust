"""Computes each line of vectors/*.txt again from the stored seeds and the coordinator's stored choices.
Controls then change one input of each file and must fail, and cheats must end at the test that the text names.
Usage: python3 check.py [files]"""
import sys
from bisect import bisect
from hashlib import shake_256
from multiprocessing import Pool
from unittest.mock import patch

import keys
from cheats import cheats
from rows import ROWS
from signer import *
from heavy import heavy


def digest(b): return shake_256(b).hexdigest(32)


def runs(given, out, keep, change=honest):
    """Appends the values that the specification gives for the inputs among the given lines, and keeps each message."""
    one = dict(given)
    def raw(name): return bytes.fromhex(one[name])
    P, head = row(int(one["row"])), raw("description head")
    all_, dates = range(1, P.N + 1), [num(x) for x in split(head[69:], 8)]
    nodes, disks = group(P, {i: raw(f"seed {i}") for i in all_}, {i: raw(f"run {i}") for i in all_}, dates,
                         tuple(map(int, one["now"].split())), keep, change)
    for x in nodes.values():
        x.approves = lambda gid, ctx, msg: ctx == b"ctx"
    out += [("description", digest(disks[1]["description"])), ("description head", disks[1]["description"][:-4160 * P.N].hex())]
    out += [("record", digest(disks[1]["store"][:record_size(P)])), ("mark 1", digest(b"".join(disks[1]["marks"])))]
    out += [(f"store {i}", digest(disks[i]["store"])) for i in all_]
    out += [("public key", digest(nodes[1].g.pk))]
    choices, s, m = [bytes.fromhex(v) for k, v in given if k == "choice"], 0, 0

    def offsets(g, v):
        r = Reader(choices.pop(0)[73 + 48 * P.T:])
        return change("offsets", 2, {j: r.number(2) for j, bit in enumerate(r.codes(1, P.K)) if bit})

    def wanted(g, v): return [num(x) for x in split(choices.pop(0)[73:], 2)] if choices and choices[0][:65] == le(6, 1) + v.cm else []

    def run(m, msg):
        S = [i for i in all_ if int(one[f"set {m}"]) >> i - 1 & 1]
        return session([nodes[i] for i in S], raw(f"session {s}"), [raw(f"fresh {s} {i}") for i in S], b"ctx", msg, offsets, wanted, keep, change)

    def counts(name):
        for i, x in nodes.items():
            head, matrices = (b"", b"") if dates else (x.counts.head(), x.counts.matrices())
            assert dates or Counts(x.g, i).load(head, matrices).head() == head
            out.extend([(f"head {name} {i}", digest(head)), (f"matrices {name} {i}", digest(matrices))])

    while f"signature {m}" in one:
        sig = None
        while not sig:
            sig, s = run(m, le(m, 8)), s + 1
        out.append((f"signature {m}", digest(sig)))
        counts(m)
        m += 1
    if "head open 1" in one:  # The sessions that are left stop after step 3 and stay open.
        while choices:
            _, s = run(0, None), s + 1
        counts("open")


def parts(flip, out, stored):
    """Values of single functions on each row."""
    def data(name, size): return shake_256((name + "!" * (name == flip)).encode()).digest(size)
    def values(name, count, bits): return (unpack(data(name, 1024 * count), 32) >> 32 - bits) - 2**(bits - 1)
    def words(x, kind): return digest(x.astype(kind).tobytes())

    def edges(grid, centre):
        """The coins at which the result of Round changes."""
        k0, W = Weights(grid, centre)
        return digest(" ".join(f"{k0 - x if x < grid.h else k0 + 1 + x - grid.h} {sum(W[:x + 1])}" for x in range(2 * grid.h) if W[x]).encode())

    def least(P, xh, name):
        """The least value at which line 2 of KeyCheck holds, with the other two bounds out of the way."""
        top = {"nr": 2**32, "nb1": 32, "nb2": 32}
        return bisect(range(top[name]), False, key=lambda v: all(Good(changed(P, **top | {name: v}), x) for x in xh))

    def verdicts(key, table, nr, nb1, nb2):
        """KeyCheck on the samples of table: on the tightest row, with nr, nb1 or nb2 lowered, and with each count above zero lowered."""
        P = changed(key.g.P, nr=nr, nb1=nb1, nb2=nb2, nc=64, counts=table.max(0).tolist())
        rows = [P, changed(P, nr=max(nr - 1, 0)), changed(P, nb1=nb1 - 1), changed(P, nb2=nb2 - 1)]
        rows += [changed(P, counts=[x - (a == z) for a, x in enumerate(P.counts)]) for z, x in enumerate(P.counts) if x]
        with patch.object(keys, "Hits", lambda *_: table):  # These rows have the same hits.
            return "".join(str(int(KeyCheck(changed(key, g=changed(key.g, P=x))))) for x in rows)

    def ranges(P):
        """Line 2 on rests with one coefficient on either side of either end of its range, at each place."""
        Q, ends = changed(P, nr=2**26), [2**(P.nb1 if p < N1 else P.nb2) for p in range(N1 + N2)]
        return digest(bytes(Good(Q, P.den * v * (np.arange(N1 + N2) == p)) for p, e in enumerate(ends) for v in (e - 1, e, -e, -e - 1)))

    def each_set(key, quorums, xh):
        """KeyCheck on three samples, with no rest changed and then with each rest in turn: with its last coefficient at 2^nb2 and all hits
        allowed, and doubled under wider ranges with no hit allowed at the last level."""
        P = key.g.P
        wide = changed(P, nr=2**26, nc=3, counts=[3] * len(P.counts))
        tight = changed(wide, nb1=P.nb1 + 1, nb2=15, counts=wide.counts[:-1] + [0])
        def far(x): return np.append(x[:-1], P.den << P.nb2)
        def one(Q, at, change):
            with patch.object(keys, "Rest", lambda _, S: change(xh[quorums.index(S)]) if S == at else xh[quorums.index(S)]):
                return str(int(KeyCheck(changed(key, g=changed(key.g, P=Q)))))
        return "".join(one(Q, at, change) for Q, change in ((wide, far), (tight, lambda x: 2 * x)) for at in [None, *quorums])

    def failing(n, last=[0]):
        """The least party whose check fails in a run on row 253 with the fresh bytes n in each byte, or 0."""
        def seen(name, i, value):
            last[0] = i if name == "key" else last[0]
            return value
        try:
            group(row(253), {i: bytes([i] * 64) for i in (1, 2, 3)}, {i: bytes([n] * 32) for i in (1, 2, 3)}, change=seen)
        except Abort as why:
            assert str(why) == "V7"
            return str(last[0])
        return "0"

    c, y, n, vw = fips.sample_in_ball(65, data("challenge", 48)), values("y", 5, 17), values("n", 6, 15), H(b"view3", [])
    for P in map(row, ROWS):
        def put(name, value): out.append((f"{P.number} {name}", value))
        quorums = [S for S in sets(P, P.T) if 2 in S]
        key = Shares(Record(P=P, gid=H(b"view", []), salt=H(b"view2", [])), 2, data("seeds", 32 * len(quorums)))
        I = [257 * rho + 6 * a for rho in range(6) for a in range(P.m)]
        put("digest", row_digest(P)[:32].hex())
        for S in quorums[0], quorums[-1]:
            xh = Rest(key, S)
            e1 = exponent(P, I, times(c, xh), y, n)
            put("rest", words(xh, "<i8")), put("rounded", words(rounded(P, xh), "<i4")), put("answer", words(Answer(key, S), "<i4"))
            put("exponent", f"{e1} {ceil(abs(e1), P.den**2)}")
        xh, lower = np.array([Rest(key, S) for S in quorums]), changed(key, g=changed(key.g, P=changed(P, lv=7 * P.lv // 8)))
        table, bounds = Hits(lower, rounded(P, xh), 64), [least(P, xh, name) for name in ("nr", "nb1", "nb2")]
        put("hits", words(table, "<u4")), put("late", words(Hits(lower, rounded(P, xh), 200, P.nc - 200), "<u4"))
        put("norm", " ".join(map(str, bounds))), put("verdicts", verdicts(lower, table, *bounds))
        flat = changed(lower, g=changed(lower.g, P=changed(lower.g.P, dl=0)))  # All levels count alike.
        put("flat", verdicts(flat, Hits(flat, rounded(P, xh), 64), *bounds))
        for name, made in ("amounts", 1000), ("made", 2500):
            counts, amounts = Counts(Record(P=P, way=1, start=1000, end=1000 + 2**24), 2, made), []
            for now in (5000, 999), (5000, 3000), (7000, 2**20), (6000, 2**21), (2**25, 1000 + 2**24), (2**26, 1001 + 2**24):
                counts.tick(*now)
                amounts += [counts.Qa, counts.Q, counts.B1, counts.B2]
            put(name, " ".join(map(str, amounts)))
        if P.number == 11:
            put("long", stored["11 long"] if flip else words(Hits(lower, rounded(P, xh), 70000), "<u4"))  # A control takes the stored value, for time.
        if P.number in (2, 5, 8, 11):
            for at in 40, 56 + 6 * P.m, 408:  # The bytes run out in the challenge, in the last row of places, and not at all.
                b = data("sample", at) + b"\xff" * (408 - at)
                with patch.object(keys, "F", lambda key, purpose, n, label: b[136 * n:][:136]):
                    put("short", words(Hits(lower, rounded(P, xh), 1), "<u1"))
            put("ranges", ranges(P)), put("each set", each_set(key, quorums, xh))
        put("mask", words(Mask(key.pair[1], H(b"mask", [vw, le(5, 2), bytes([9] * 48), pack(c, 8)])), "<u4"))
        put("tag", Tag(key.pair[3], 2, 3, vw).hex())
        most = bisect(range(2**62), False, key=lambda f: not Admit(changed(widths(P), fm=f, fe=P.fe + 24), I, c)) - 1
        put("admit", str(most))  # The largest fm that Admit takes at fe + 24.
        for centre in 0, 12345, q - 2:
            put("coarse", edges(coarse(P), centre)), put("fine", edges(fine(P), P.bB * centre + 7))
    out.extend((f"reset {r}", heavy(Counts, 49, r)) for r in range(6))
    out.extend((f"failing {n}", failing(n)) for n in (FAILS, FAILS + 1))


FAILS = 205  # The least fresh byte on which a check fails.
INPUTS = ("row", "seed", "run", "now", "set", "session", "fresh", "choice")


def lines(path): return [tuple(x.split(" = ")) for x in Path(path).read_text().splitlines() if not x.startswith("#")]
def controls(given): return ["run 1", "session 0", next(k for k, _ in given if "fresh" in k)] if given[0][0] == "row" else ["seeds", "challenge", "y", "n"]
def listed(path, one): return cheats(Path(path).name, row(int(one["row"])), lambda name: bytes.fromhex(one[name])) if "row" in one else []


def compare(path, flip):
    """Computes a file, or a control with one input changed, which stops at the first message that differs."""
    given, out, log = lines(path), [], []
    want = [x for x in given if x[0].split()[0] not in INPUTS]
    first = sum(x[0].split()[0] not in ("Keygen", "Offline", "Online") for x in want)

    def keep(name, b):
        log.append((name, digest(b)))
        require(not flip or log[-1] == want[first + len(log) - 1], "differs")

    try:
        if given[0][0] == "row":
            runs([(k, format(int(v[0], 16) ^ 1, "x") + v[1:]) if k == flip else (k, v) for k, v in given], out, keep)
        else:
            parts(flip, out, dict(given))
    except (Abort, KeyError, IndexError):
        pass  # The stored choices no longer fit, and lines are missing.
    wrong = [a[0] for a, b in [*zip(want[:first], out), *zip(want[first:], log)] if a != b]
    if flip:
        return f"control on {flip}", bool(wrong), wrong[:3]
    return f"{len(want)} lines", not wrong and len(want) == len(out + log), wrong[:3]


def cheat(path, number):
    given, end = lines(path), None
    test, changes = listed(path, dict(given))[number]

    def change(name, i, x): return changes["all " + name](x) if "all " + name in changes else changes[name](x) if i == 2 and name in changes else x

    try:
        runs(given, [], lambda name, b: None, change)
    except Exception as error:
        end = str(error) + f": {error.party}" * bool(error.party) if isinstance(error, Abort) else repr(error)
    return f"cheat {number} on {', '.join(changes)} ends at {test}", end == test, end


def work(job): return job[0](*job[1:])


if __name__ == "__main__":
    files = sys.argv[1:] or sorted(map(str, (Path(__file__).resolve().parent / "vectors").glob("*.txt")), key=lambda f: -len(lines(f)))
    jobs = [(compare, f, flip) for f in files for flip in [None, *controls(lines(f))]]
    jobs += [(cheat, f, number) for f in files for number in range(len(listed(f, dict(lines(f)))))]
    results = []
    with Pool() as pool:
        for job, (name, passed, note) in zip(jobs, pool.imap(work, jobs)):
            results.append((name, passed, note))
            if job[0] == compare or not passed:
                print(Path(job[1]).name, name + ":", "pass" if passed else "FAIL", note, flush=True)
    print(sum(job[0] == cheat and x[1] for job, x in zip(jobs, results)), "cheats end at their tests")
    sys.exit(not (files and all(x[1] for x in results)))
