import Sylvanite.Spec.Code.ZqDefs
import Sylvanite.Spec.Math.Ntt
import Sylvanite.Gen.Ntt
import Sylvanite.Gen.T.Ring
/-! Vocabulary for the statements about ring.rs. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl

/-- What the tables `t` compute, on `w` interleaved polynomials. -/
structure Ntt.Does (t : ntt.Ntt) (z : zq.Zq) (q logn : ℕ) (ψ : ZMod q) : Prop where
  fwd : ∀ (a : Slice U64) (w : ℕ), a.val.length = 2 ^ logn * w → Bd q a.val →
    ntt.Ntt.fwd t z a ⦃ r => r.val.length = a.val.length ∧ Bd q r.val ∧ ∀ i < 2 ^ logn, ∀ l < w,
      vw q r.val (i * w + l) =
        ∑ j ∈ Finset.range (2 ^ logn), vw q a.val (j * w + l) * nttPoint logn ψ i ^ j ⦄
  inv : ∀ (a : Slice U64) (w : ℕ) (c : ℕ → ℕ → ZMod q), a.val.length = 2 ^ logn * w → Bd q a.val →
    (∀ i < 2 ^ logn, ∀ l < w, vw q a.val (i * w + l) =
      ∑ j ∈ Finset.range (2 ^ logn), c l j * nttPoint logn ψ i ^ j) →
    ntt.Ntt.inv t z a ⦃ r => r.val.length = a.val.length ∧ Bd q r.val ∧
      ∀ j < 2 ^ logn, ∀ l < w, vw q r.val (j * w + l) = c l j ⦄

/-- `r` holds the tables for `Z_q[X]/(X^N + 1)`; `Ring::new` establishes it. -/
structure Ring.WF (r : ring.Ring) (q N logn : ℕ) (ψ : ZMod q) : Prop where
  prime : q.Prime
  zq : Zq.WF r.zq q
  hN : N = 2 ^ logn
  n_eq : r.n.val = N
  root : ψ ^ N = -1
  ntt : Ntt.Does r.ntt r.zq q logn ψ

/-- Block `i` of a flat list. -/
def blk (q N : ℕ) (l : List U64) (i : ℕ) : Fin N → ZMod q := fun c => vw q l (i * N + c)

/-- Polynomial `i` of a flat list of coefficients. -/
noncomputable def cf (q N : ℕ) (l : List U64) (i : ℕ) : Neg (ZMod q) N := Neg.ofCoeff (blk q N l i)

/-- `l` holds the reduced values (NTT form) of the ring elements `v`. -/
structure Vals {r : ring.Ring} {q N logn : ℕ} {ψ : ZMod q} (h : Ring.WF r q N logn ψ) {k : ℕ}
    (l : List U64) (v : Fin k → Neg (ZMod q) N) : Prop where
  len : l.length = k * N
  red : Bd q l
  eq : ∀ i : Fin k, blk q N l i = Neg.ntt logn ψ h.root (v i)

/-- `l` holds the reduced values of the entries of `M`, row by row. -/
structure MatVals {r : ring.Ring} {q N logn : ℕ} {ψ : ZMod q} (h : Ring.WF r q N logn ψ) {m n : ℕ}
    (l : List U64) (M : Matrix (Fin m) (Fin n) (Neg (ZMod q) N)) : Prop where
  len : l.length = m * n * N
  red : Bd q l
  eq : ∀ (i : Fin m) (j : Fin n), blk q N l (i * n + j) = Neg.ntt logn ψ h.root (M i j)

end Sylvanite.Impl
