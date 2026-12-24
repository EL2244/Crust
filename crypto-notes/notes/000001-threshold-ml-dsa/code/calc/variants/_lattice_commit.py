"""The lattice commitment and the parties of lattice_commit_inputs.py (proofs/moulin-unaided.md, appendix and Table B)."""
import functools

from _moulin_late import H, Net, P, Party, Q, Refused, controls, flow, fmul, np, of_bytes, step, to_bytes, vec, words

QC, COLS, NEW = 1048573, 142, 128
TWIST = np.exp(1j * np.pi * np.arange(256) / 256)
fft = lambda x: np.fft.fft(np.asarray(x, float) * TWIST)
back = lambda y: np.rint((np.fft.ifft(y) / TWIST).real).astype(np.int64)


def times(C, r):
    """The product of a matrix, given with its transform, and a vector, modulo X^256 + 1 and QC."""
    part = lambda x: back(np.einsum("ijk,jk->ik", C[1], fft(x))) % QC
    return part(r) if r.max() <= 1 else (part(r & 1023) + 1024 * part(r >> 10)) % QC


held = lambda a: (a, fft((a + QC // 2) % QC - QC // 2))
ring = lambda a, b: times(held(a[None, None]), b[None])[0]


@functools.lru_cache(24)
def matrix(seed, n):
    """The matrix at number n: one stream for each entry, read by rejection."""
    out = np.zeros((7, COLS, 256), np.int64)
    for i in range(7):
        for k in range(COLS):
            b = np.frombuffer(flow(840, "crs", "lc", seed, 7 * (n - 1) + i, k), np.uint8).astype(np.int64).reshape(-1, 3)
            v = (b[:, 0] | b[:, 1] << 8 | b[:, 2] << 16) & 2**20 - 1
            out[i, k] = v[v < QC][:256]
    return held(out)


def inverse(a):
    """The ring has two factors of degree 128, so a unit has an order that divides QC^128 - 1."""
    out, e = np.eye(256, dtype=np.int64)[0], QC**128 - 2
    for bit in bin(e)[2:]:
        out = ring(out, out)
        out = ring(out, a) if bit == "1" else out
    return out


def solve(M, b):
    """x with M x = b over the ring, by elimination."""
    n = len(M)
    A = [list(M[i]) + [b[i]] for i in range(n)]
    for c in range(n):
        inv = inverse(A[c][c])
        A[c] = [ring(x, inv) for x in A[c]]
        A = [row if i == c else [(x - ring(row[c], y)) % QC for x, y in zip(row, A[c])] for i, row in enumerate(A)]
    return np.array([row[n] for row in A])


digits = lambda x: (np.frombuffer(x.ljust(64, b"\0"), np.uint8)[:, None] >> 2 * np.arange(4) & 3).ravel().astype(np.int64)
string = lambda m: bytes(((m.reshape(64, 4) & 3) << 2 * np.arange(4)).sum(1).astype(np.uint8))
top = lambda m: np.r_[np.zeros((6, 256), np.int64), [2**18 * m % QC]]
commit = lambda C, rnd, m: (times(C, rnd) + top(m)) % QC
bits = lambda *a: np.unpackbits(np.frombuffer(flow(32 * COLS, a), np.uint8)).reshape(COLS, 256).astype(np.int64)
total = lambda pieces: (sum(int.from_bytes(x, "little") for x in pieces) % 2**512).to_bytes(64, "little")


class Member(Party):
    """A party of one session, at its number n. It runs a list of tosses, or the three steps of each call on rows that an ideal engine gave."""

    def __init__(s, net, n, pairs, corrupt=False):
        super().__init__(net, n, corrupt)
        s.n, s.pairs, s.R = n, pairs, None

    def holds(s, x):
        if not x:
            s.R = None
            raise Refused("holds")

    def need(s, **tests):
        """A failed test ends the session."""
        try:
            super().need(**tests)
        except Refused:
            s.R = None
            raise

    def forms(s, rule): return s.keeps(rule) or s.corrupt and rule not in s.net.drop      # a cheater forms values as the honest party does

    def of(s, n):
        """The matrix of the party at number n. A cheater takes the matrices that party 1 takes."""
        if n in s.R["given"] and not s.forms("own matrix is formed" if n == (1 if s.corrupt else s.n) else "matrices of others are formed"):
            return held(s.R["given"][n])
        return matrix(s.R["seed"] if n <= NEW else None, n if s.forms("number in the matrix") else 1)

    def draw(s, name, *inp):
        rnd = bits(s.R["key"], name if s.forms("own stream") else 0, inp if s.forms("own stream") else 0)
        return rnd if s.forms("all of rnd is drawn") else rnd * (np.arange(COLS) < 6)[:, None]

    def tag(s, i, j, name, x): return flow(32, "echo", s.pairs[i if j == s.n else j], name, i, j, s.R["dg"], x)
    def echo(s, name, x): s.R |= dict(at=name, own=x); return x, {l: s.tag(s.n, l, name, x) for l in s.R["all"] if l != s.n}

    def listed(s, name, who, got, tags):
        """C2 and C4 on an echo. The digest then takes in the list."""
        R = s.R
        s.holds(R and R["at"] == name and set(got) == set(who) and set(tags) == set(who) - {s.n})
        R["at"] = None
        s.need(own_entry=s.n not in who or H(got[s.n]) == H(R["own"]), echo=lambda: all(t == s.tag(l, s.n, name, got[l]) for l, t in tags.items()))
        R["dg"] = H("view", R["dg"], got)

    def opens(s, n, c, opening, size):
        """C5. Gives the string."""
        rnd, m = opening
        s.holds(vec(rnd, (COLS, 256), QC) and vec(m, (256,), 2**24))
        y = commit(s.of(n), rnd, m)
        s.need(digits_in_the_ring=m.max() < QC, rnd_is_binary=rnd.max() <= 1, digits_below_4=m.max() < 4, first_six_rows=(y[:6] == c[:6]).all(), last_row=(y[6] == c[6]).all(), form_of_the_string=not m[66 if size == 17 else 256:].any())
        return string(m)[:size]

    @step("sid", "who", "send", "tosses", "seed", "matrices?")
    def start(s, sid, who, send, tosses, seed, matrices=None):
        """The task, which is trusted. who takes part, and send commits. seed is that of the stored share, which only old parties hold."""
        s.R = R = dict(sid=sid, dg=sid, all=who, send=send, seed=seed if s.n <= NEW else None, key=s.fresh(), given=matrices or {}, at="commit", tosses=tosses, own=None, totals={})
        if s.n in send:
            R["piece"] = {t: (s.draw(("toss", t)), digits(flow(64, R["key"], "piece", t))) for t in tosses}
            R["own"] = [commit(s.of(s.n), *R["piece"][t]) for t in tosses]
            s.net.truth[sid, s.n] = {t: string(x[1]) for t, x in R["piece"].items()}
        return R["own"] or True

    @step("got")
    def commitments(s, got):
        R = s.R
        s.holds(R and R["at"] == "commit" and set(got) == set(R["send"]) and all(len(x) == len(R["tosses"]) and all(vec(c, (7, 256), QC) for c in x) for x in got.values()))
        s.need(own_entry=s.n not in got or H(got[s.n]) == H(R["own"]))
        R |= dict(com=got, dg=H("view", R["dg"], got))
        return s.toss(0)

    def toss(s, k):
        R = s.R
        R["k"] = k
        if s.n in R["send"]:
            return s.echo(("toss", k), R["piece"][R["tosses"][k]])
        R["at"] = ("toss", k)
        return True

    @step("got", "tags")
    def tossed(s, got, tags):
        s.holds(s.R and "k" in s.R)
        R, k = s.R, s.R["k"]
        s.listed(("toss", k), R["send"], got, tags)
        R["totals"][R["tosses"][k]] = total(s.opens(n, R["com"][n][k], got[n], 64) for n in R["send"])
        return s.toss(k + 1) if k + 1 < len(R["tosses"]) else R["totals"]

    @step("sid", "who", "seed", "calls", "matrices?")
    def rows(s, sid, who, seed, calls, matrices=None):
        """From the ideal engine: for each call the shares of values, keys and products."""
        s.R = dict(sid=sid, dg=sid, all=who, seed=seed, key=s.fresh(), given=matrices or {}, calls=calls, k=0, out=[])
        return s.reveal()

    def pad(s, x, *label):
        for l in set(s.R["all"]) - {s.n}:
            x = x + (1 if l > s.n else -1) * words(P, x.size, s.pairs[l], min(l, s.n), max(l, s.n), label).reshape(x.shape)
        return x % P

    def reveal(s): s.R["at"] = "reveal"; return s.pad(s.R["calls"][s.R["k"]]["y"], "reveal", s.R["dg"])

    @step("y")
    def sums(s, y):
        R = s.R
        s.holds(R and R["at"] == "reveal" and vec(y, R["calls"][R["k"]]["y"].shape))
        A, R["dg"], R["y"] = R["calls"][R["k"]], H("view", R["dg"], y), y
        x = s.pad((A["M"] - fmul(y, A["D"], P)).sum(0) % P, "check", R["dg"])
        s.net.truth[R["sid"], s.n, R["k"]] = x
        R["open"] = (s.draw("check", R["dg"], x), digits(to_bytes(x)))
        return s.echo(("commit", R["k"]), commit(s.of(s.n), *R["open"]))

    @step("got", "tags")
    def committed(s, got, tags):
        s.holds(s.R and all(vec(c, (7, 256), QC) for c in got.values()))
        s.listed(("commit", s.R["k"]), s.R["all"], got, tags)
        s.R["com"] = got
        return s.echo(("open", s.R["k"]), s.R["open"])

    @step("got", "tags")
    def checked(s, got, tags):
        s.holds(s.R)
        R = s.R
        s.listed(("open", R["k"]), R["all"], got, tags)
        x = [of_bytes(s.opens(n, R["com"][n], got[n], 17)) for n in R["all"]]
        s.need(form_of_the_string=all((y < P).all() for y in x), check=not (sum(x) % P).any())
        s.holds(R["k"] == 0 or (R["y"] < 2**20 * Q).all())                      # the range test of C10
        R["out"].append(R["y"])
        R["k"] += 1
        return s.reveal() if R["k"] < len(R["calls"]) else R["out"]
