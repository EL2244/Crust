"""Rime's test against faults (proofs/rime-faults.md): one fault of Premise F inside Commit, read at Reveal, before any test has run.
With the row on the nonce run at the end of Commit too, nothing leaves. Runs on the toy rime_faults.py (its definitions, none of its parts 2 to 4).

Run: python3 rime_fault_commit.py
"""
import os, sys
D = os.path.dirname(os.path.abspath(__file__))
os.chdir(D); sys.path.insert(0, D)
src = open("rime_faults.py").read()
exec(src[:src.index("# Part 2.")])
Old = Signer
MODE = {"where": None, "early": False}

class Signer(Old):
    def nonce(s, st, k):
        if k not in st.__dict__.setdefault("y", {}) and k == 0 and s.i == MODE["who"] and MODE["where"]:
            P = s.P
            y = sign.Signer.nonce(s, st, k)
            first, true = s.words(y), y
            aim = 8192 * (s.pieces[s.host.net.hidden][P.n1:] % 1024)      # a function of the memory
            if MODE["where"] == "nonce":      # after H has taken it in
                y = np.concatenate([0 * y[:P.n1], aim])
                w = core.image(P, s.g.rho, y)
            else:
                w = aim
            cells = core.top_bits(P, w)
            for name, x in (("y", y), ("cells", cells), ("true", true), ("guard", s.digest(st, k, first, cells))):
                setattr(st, name, getattr(st, name, {}) | {k: x})
        return Old.nonce(s, st, k)
    def commit(s, request, fresh):
        out = Old.commit(s, request, fresh)
        st, P = s.now, s.P
        if MODE["early"] and any(s.digest(st, k, s.words(st.y[k]), core.top_bits(P, core.image(P, s.g.rho, low(st.y[k])))) != st.guard[k] for k in st.y):
            MODE["refused"] += 1
            raise core.Abort("test at Commit")
        return out

def solve(P, rho, b):
    """x with A x = b on the first five rows, root by root."""
    A = np.array([[fips.ntt(core.image(P, rho, np.eye(1, P.n1 + P.n2, 256 * j, dtype=np.int64)[0]))[i] for j in range(5)] for i in range(5)]).astype(object)
    bh, x = np.array(fips.ntt(b % q)).astype(object), np.zeros((5, 256), object)
    for r in range(256):
        M = [[int(A[i, j, r]) for j in range(5)] + [int(bh[i, r])] for i in range(5)]
        for c in range(5):
            p = next(i for i in range(c, 5) if M[i][c]); M[c], M[p] = M[p], M[c]
            inv = pow(M[c][c], -1, q); M[c] = [v * inv % q for v in M[c]]
            for i in range(5):
                if i != c: M[i] = [(v - M[i][c] * u) % q for v, u in zip(M[i], M[c])]
        x[:, r] = [M[i][5] for i in range(5)]
    return core.centred(np.array(fips.ntt_inverse(x.astype(np.int64))).reshape(-1))

for byte, T, N in ((1, 2, 3), (2, 3, 5), (129, 3, 5)):
    for where, early in (("image", False), ("nonce", False), ("image", True), ("nonce", True), (None, True), (None, False)):
        n, C, S = Game(T, full=True), tuple(range(1, T)), tuple(range(1, T + 1))
        g, n.hidden = group(n, byte, T, N, 0, C), C
        MODE.update(where=where, early=early, who=T, refused=0)
        for h in g.h.values(): h.restart()
        true = g.h[T].p.pieces[C].copy()
        try:
            co, asks = begun(n, g, S, b"m")
            m = co.m[T]
            cells = (m.sw - m.pad).reshape(g.P.K, -1)[0] % 1024
            s2 = (cells + 512) % 1024 - 512
            s1 = solve(g.P, g.k.rho, g.k.images[C] - s2)
            got = int((s1 == true[:1280]).sum()), int((s2 == true[1280:]).sum()), bool(g.h[T].sign(req=asks[T]))
        except Exception as e:
            got = "no Reveal (%s)" % type(e).__name__
        print("suite byte %d, %d of %d, fault on %s, test at Commit %s: refusals at Commit %d; (s1 of 1280, s2 of 1536, Sign answers) %s" % (byte, T, N, where, early, MODE["refused"], got), flush=True)
