#!/usr/bin/env python3
"""Writes lean/Sylvanite/Proof/Math/Live/Rates.lean from params/suites.json and Live/KeySuites.lean."""
import re, sys
from put import ROOT as root, LEAN, J, put
sys.path.insert(0, str(root / "params")); import live
coins = (LEAN / "Proof/Math/Live/KeySuites.lean").read_text()
q = lambda x: f"({x.numerator} / {x.denominator})"
body = ""
for s in J["suites"]:
    n = s["name"]; (k, X0, X1, e, (u0, e0), (u1, e1)), f = live.blind_rate(J, s); print(n, "blind fails", f, e, e0, e1)
    if f < 1000: body += f"""
set_option maxRecDepth 8000 in
theorem {n}_blind {{T : ℕ}} (hT : T ≤ 2 ^ {64 * J["digest_words"] - 24}) :
    suite_{n}.BlindFails T (({f} : ℕ) / 1000) ∧ suite_{n}.DummyFails T (({f} : ℕ) / 1000) :=
  blind_concrete cl_{n}_ok keyCfg_{n} fits_{n} matches_{n} rfl rfl
    (kn := {live.norm_knobs_lean(k)})
    (X₀ := {X0}) (X₁ := {X1}) (u₀ := {q(u0)}) (u₁ := {q(u1)}) (e₀ := {e0}) (e₁ := {e1})
    (by decide +kernel) (by decide +kernel) hT

theorem {n}_blindFails : suite_{n}.BlindFails (2 ^ {32 * J["digest_words"] + 8}) (({f} : ℕ) / 1000) :=
  ({n}_blind (Nat.pow_le_pow_right two_pos (by norm_num))).1

theorem {n}_dummyFails : suite_{n}.DummyFails (2 ^ {64 * J["digest_words"] - 24}) (({f} : ℕ) / 1000) := ({n}_blind le_rfl).2
"""
    m = re.search(rf"theorem {n}_keyCoins :\s*\(\((\d+) : ℕ\)", coins)
    if m:
        u, e, al = live.key_rate(s, int(m[1])); print(n, "alpha", al, e)
        body += f"""
set_option maxRecDepth 8000 in
theorem {n}_keyRate : suite_{n}.KeyRate (2 ^ 41) (({al} : ℕ) / 1000) :=
  keyRate_concrete keyCfg_{n}_ok cl_{n} rfl {n}_maskFits.2.2 (by decide +kernel)
    (X := {s["pk"]["f2_total"]}) (u := {q(u)}) (e := {e}) (by decide +kernel)
    (Nat.pow_le_pow_right two_pos (by norm_num)) {n}_keyCoins

set_option maxRecDepth 8000 in
theorem {n}_keyRateFar : suite_{n}.KeyRate (2 ^ 45) (({al} : ℕ) / 1000) :=
  keyRate_concrete keyCfg_{n}_ok cl_{n} rfl {n}_maskFits.2.2 (by decide +kernel)
    (X := {s["pk"]["f2_total"]}) (u := {q(u)}) (e := {e}) (by decide +kernel)
    (Nat.pow_le_pow_right two_pos (by norm_num)) {n}_keyCoins
"""
put(body, "Proof/Math/Live/Rates")
