#!/usr/bin/env python3
"""prime.py B0 EXPONENTS PRIMES [LAMBDA,INDEX]: for t = B0 + the terms +-Y^e and the primes of l (both lists with commas), writes the entry of primes.json that
choice.py names and the certificates in lean/Sylvanite/{Spec/Math,Spec/Lemmas/Math,Proof/Math}/Primes/Cat3.lean. Lean checks them.
LAMBDA and INDEX say where the search of params/primes found t. For a new prime it runs primes/cofactor (primes/build.sh). The entry cat3 comes from
prime.py 6 1,-13,-85,-221,-233 37718617,22325029553,29604497655480319277,534471201403001522843892223 205,19423"""
import json, math, pathlib, subprocess, sys
from sympy import factorint, isprime
from choice import FIELD, LEVEL
root = pathlib.Path(__file__).resolve().parent.parent; b0 = int(sys.argv[1]); ex, lf = ([int(x) for x in a.split(",")] for a in sys.argv[2:4]); lf.sort()
def mul(a, b):
    n = len(a); o = [0] * n
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): o[(i + j) % n] += x * y * (1 if i + j < n else -1)
    return o
conj = lambda a: [x * (-1) ** i for i, x in enumerate(a)]
norm = lambda a: mul(a, conj(a))[::2]
def cofactor(a):
    "(c, p) with a c = p, the norm of a"
    if len(a) == 1: return [1], a[0]
    c, p = cofactor(norm(a)); up = [0] * len(a); up[::2] = c; return mul(conj(a), up), p
t = [b0] + [0] * 255
for e in ex: t[abs(e)] += 1 if e > 0 else -1
p = cofactor(t)[1]; l = math.prod(lf); g = (p - 1) // l; assert isprime(p) and l * g + 1 == p
z = next(w for w in (pow(b, (p - 1) // 512, p) for b in range(2, 99)) if pow(w, 256, p) == p - 1)
y = next(w for w in (pow(z, j, p) for j in range(1, 512, 2)) if sum(x * pow(w, i, p) for i, x in enumerate(t) if x) % p == 0)
R = {d: dict(t=a, l2_squared=sum(x * x for x in a), l1=sum(map(abs, a)), y0=str(pow(y, 256 // d, p)), t_prime=[str(x) for x in cofactor(a)[0]]) for d, a in ((256, t), (64, norm(norm(t))))}
f = root / "params/primes.json"; P = json.loads(f.read_text())
C = max(factorint(g, limit=2**20)); small = [x for x in factorint(C - 1, limit=2**20).items() if x[0] < 2**20]
if P[FIELD]["p"] != str(p):
    found = dict(zip(("lambda", "index"), map(int, sys.argv[4].split(",")))) if sys.argv[4:] else {}
    P[FIELD] = dict(found, b0=b0, signed_exponents=ex, p=str(p), l=str(l), l_factors=[str(x) for x in lf], g=str(g), rings={str(d): r for d, r in R.items()}, p_bits=p.bit_length(), p_bytes=-(-p.bit_length() // 8),
                    cofactor_primes=sorted(subprocess.check_output([root / "params/primes/cofactor", str((C - 1) // math.prod(r**e for r, e in small))], text=True).split(), key=int))
    f.write_text(json.dumps(P))
done = {}
def prove(n, fs=None):
    "Pocklington's certificate for n from the least primes of n - 1 whose product F has F^3 > n"
    if n in done: return
    if n < 2**16: done[n] = f"theorem prime_{n} : Nat.Prime {n} := by norm_num\n"; return
    if not fs:
        fs = sorted(factorint(n - 1).items())
        while math.prod(r**e for r, e in fs[:-1]) ** 3 > n: fs.pop()
    F = math.prod(r**e for r, e in fs); c = (n - 1) // F; D = (c % F) ** 2 - 4 * (c // F); s = 0 if n <= F * F or D < 0 else math.isqrt(D); assert n < F**3
    for r, _ in fs: prove(r)
    w = [(r, e, next(a for a in range(2, 999) if math.gcd(pow(a, (n - 1) // r, n) - 1, n) == 1)) for r, e in fs]
    done[n] = f"theorem prime_{n} : Nat.Prime {n} :=\n  prime_of_check _ {w} {s}\n    {''.join(f'(cons_prime prime_{r} ' for r, _ in fs)}nil_prime{')' * len(fs)} (by decide +kernel)\n"
prove(p, sorted([x for x in factorint(g, limit=2**20).items() if x[0] < 2**20] + [(r, 1) for r in lf]))
def write(d, imports, body): (root / "lean/Sylvanite" / d / "Primes/Cat3.lean").write_text(
    "".join(f"import Sylvanite.{i}\n" for i in imports) + f"set_option maxRecDepth 4096\n\nnamespace PrimeCert.Cat3\n\n{body}end PrimeCert.Cat3\n")
write("Spec/Lemmas/Math", ["Spec.Lemmas.Math.Primes.Pock", "Spec.Lemmas.Math.Primes.Ring"], "".join(done.values()))
write("Spec/Math", ["Spec.Lemmas.Math.Primes.Cat3"], f"def p : ℕ := {p}\ndef l : ℕ := {l}\ndef g : ℕ := {g}\ntheorem p_prime : p.Prime := prime_{p}\n"
      "theorem l_mul_g : l * g + 1 = p := by decide +kernel\n" + "".join(f"def t{d} : List Int := {r['t']}\ndef tPrime{d} : List Int := {[int(x) for x in r['t_prime']]}\n"
      f"theorem ring{d} : ringCheck {d} p {r['y0']} t{d} tPrime{d} = true := by decide +kernel\n" for d, r in R.items()))
old = set(done); prove(C, sorted(small + [(int(r), 1) for r in P[FIELD]["cofactor_primes"]]))
write("Proof/Math", ["Spec.Math.Primes.Cat3"], "".join(v for k, v in done.items() if k not in old) +
      f"theorem g_factors : ∃ C : ℕ, C.Prime ∧ {g // C} * C = g := ⟨_, prime_{C}, by decide +kernel⟩\n" f"def lFactors : List ℕ := {lf}\ntheorem l_eq : lFactors.prod = l := by decide +kernel\n"
      "theorem lFactors_prime : ∀ r ∈ lFactors, r.Prime ∧ 2 ^ 20 < r := by\n  simp only [lFactors, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]\n"
      f"  exact ⟨{', '.join(f'⟨prime_{r}, by decide +kernel⟩' for r in lf)}⟩\ntheorem sizes : 2 ^ {LEVEL} ≤ l ∧ 2 ^ {2 * LEVEL} ≤ g := by decide +kernel\n")
