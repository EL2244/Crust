"""usage: python_vectors.py OUTDIR
Applies the FAEST′ edits to the source of the two Python implementations of v3.0 in
faest-v3-security/python and writes two vectors per parameter set to OUTDIR/python.json."""
import hashlib, json, os, sys, types
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.abspath(sys.argv[1])
SOURCES = os.path.join(HERE, "../../../faest-v3-security/python")
SETS = [e + str(l) + s for e in ("", "EM-") for l in (128, 192, 256) for s in "sf"]  # rows of Table 3.2
sys.path.insert(0, SOURCES + "/first")

def load(name, edits):
    path = f"{SOURCES}/{name}/faest.py"; src = open(path).read()
    for count, old, new in edits:
        assert src.count(old) == count, old
        src = src.replace(old, new)
    m = types.ModuleType(name); m.__file__ = path
    m.VID = lambda s: bytes([1, SETS.index(s) + 1])
    m.XOR = lambda a, mu: bytes(x ^ y for x, y in zip(a, mu)) + a[len(mu):]
    exec(src, m.__dict__); return m

LBL = "self.H(12, VID(self.name) + pk[0] + pk[1], 2 * n)"
A = load("first", [
    (1, "self.H(3, k + mu + rho, n + 16)", "self.H(3, VID(self.name) + k + mu + rho, 3 * n)"),
    (1, "t[:n], t[n:]", "t[:n], self.H(7, t[n:] + mu, 16)"),
    (2, "self.H(4, ivp + mu,", f"self.H(4, ivp + {LBL},"), (2, "self.H(9, mu +", f"self.H(9, {LBL} +"),
    (1, "self.fe(a) + B(ctr, 4)", "self.fe(a) + mu + B(ctr, 4)"), (1, "self.fe([a0] + a) + ctr", "self.fe([a0] + a) + mu + ctr"),
    (1, "self.fe(a[1:])", "XOR(self.fe(a[1:]), mu)"),
    (1, "a0 = self.owfverify(", "a[0] ^= I(mu[:n]); a[1] ^= I(mu[n:]); a0 = self.owfverify(")])
LBL = "H(p, 12, VID(p.name) + x + y, 2 * lam)"
B = load("second", [
    (1, 'H3(p, (k if h3_sk == "k" else x + k) + mu + rho)', "H(p, 3, VID(p.name) + k + mu + rho, 3 * lam)"),
    (1, "o[: lam // 8], o[lam // 8 :]", "o[: lam // 8], H(p, 7, o[lam // 8 :] + mu, 128)"),
    (1, "H4(p, ivpre + mu)", f"H4(p, ivpre + {LBL})"),
    (1, 'f["ivpre"] + mu', f'f["ivpre"] + {LBL}'), (2, "H2(p, 1, mu +", f"H2(p, 1, {LBL} +"),
    (1, "fcat(p, at) + i2b(ctr", "fcat(p, at) + mu + i2b(ctr"), (1, '+ f["ctr"]', '+ mu + f["ctr"]'),
    (1, "fcat(p, at[1:])", "XOR(fcat(p, at[1:]), mu)"), (1, "a0 = OWFVerify(", 'at = split(XOR(f["a"], mu), lb); a0 = OWFVerify(')])

out = []
for name in SETS:
    a, p = A.Faest(name), B.Params(name)
    for i in range(2):
        r = lambda tag, n: hashlib.shake_128(f"{name} {i} {tag}".encode()).digest(n)
        k = r("k", p.lam // 8); k = bytes([k[0] & ~(1 << i)]) + k[1:]
        x = r("x", p.Nst_bytes); pk = (x, B.OWF(p, k, x))
        msg, rho = (r("msg", 201), r("rho", p.lam // 8)) if i else (b"", bytes(p.lam // 8))
        sig = B.Sign(p, msg, k, pk, rho)
        assert sig == a.sign(msg, k, pk, rho) and B.Verify(p, msg, pk, sig) and a.verify(msg, pk, sig), name
        out.append(dict(set=name, **{n: v.hex() for n, v in dict(k=k, x=x, y=pk[1], msg=msg, rho=rho, sig=sig).items()}))
json.dump(out, open(OUT + "/python.json", "w"))
print(f"ok   the two Python implementations agree on {len(out)} vectors")
