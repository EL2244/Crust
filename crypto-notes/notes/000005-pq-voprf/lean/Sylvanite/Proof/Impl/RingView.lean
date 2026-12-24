import Sylvanite.Proof.Impl.RingBlocks
import Sylvanite.Spec.Lemmas.Eqns.Spec.Ring
/-! How the ring views behave under entrywise operations, concatenation and slicing. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
variable {r : ring.Ring} {q N logn k m : ℕ} {ψ : ZMod q}

theorem idx_lt (i : Fin k) (c : Fin N) : i * N + c < k * N := by
  have := blk_le (N := N) i.2; have := c.2; omega

theorem Coefs.coeff [NeZero N] {l : List U64} {v : Fin k → Neg (ZMod q) N} (h : Coefs q N l v)
    (i : Fin k) (c : Fin N) : Neg.coeff (v i) c = vw q l (i * N + c) := by
  rw [← h.eq, cf, Neg.coeff_ofCoeff]; rfl

theorem Coefs.of_eq {l : List U64} (hl : l.length = k * N) (hb : Bd q l) :
    Coefs q N l fun i : Fin k => cf q N l i := ⟨hl, hb, fun _ => rfl⟩

theorem Coefs.add {a b o : List U64} {u v : Fin k → Neg (ZMod q) N} (ha : Coefs q N a u)
    (hb : Coefs q N b v) (hl : o.length = a.length) (ho : Bd q o)
    (e : ∀ t < a.length, vw q o t = vw q a t + vw q b t) : Coefs q N o (u + v) :=
  ⟨hl.trans ha.len, ho, fun i => by
    rw [Pi.add_apply, ← ha.eq, ← hb.eq, cf, cf, cf, ← map_add]; congr 1; funext c
    exact e _ (ha.len ▸ idx_lt i c)⟩

theorem Vals.add {h : Ring.WF r q N logn ψ} {a b o : List U64} {u v : Fin k → Neg (ZMod q) N}
    (ha : Vals h a u) (hb : Vals h b v) (hl : o.length = a.length) (ho : Bd q o)
    (e : ∀ t < a.length, vw q o t = vw q a t + vw q b t) : Vals h o (u + v) :=
  ⟨hl.trans ha.len, ho, fun i => by
    rw [Pi.add_apply, map_add, ← ha.eq, ← hb.eq]; funext c; exact e _ (ha.len ▸ idx_lt i c)⟩

theorem Vals.sub {h : Ring.WF r q N logn ψ} {a b o : List U64} {u v : Fin k → Neg (ZMod q) N}
    (ha : Vals h a u) (hb : Vals h b v) (hl : o.length = a.length) (ho : Bd q o)
    (e : ∀ t < a.length, vw q o t = vw q a t - vw q b t) : Vals h o (u - v) :=
  ⟨hl.trans ha.len, ho, fun i => by
    rw [Pi.sub_apply, map_sub, ← ha.eq, ← hb.eq]; funext c; exact e _ (ha.len ▸ idx_lt i c)⟩

theorem Bd.append {B : ℕ} {a b : List U64} (ha : Bd B a) (hb : Bd B b) : Bd B (a ++ b) := by
  intro t ht
  rw [List.length_append] at ht
  by_cases c : t < a.length
  · rw [show (a ++ b)[t]! = a[t]! by simp_lists]; exact ha t c
  · rw [show (a ++ b)[t]! = b[t - a.length]! by simp_lists]; exact hb _ (by omega)

theorem blk_append_left {a : List U64} (b : List U64) (hl : a.length = k * N) (i : Fin k) :
    blk q N (a ++ b) i = blk q N a i := by
  funext c
  have := hl ▸ idx_lt i c
  unfold blk vw; congr 2; simp_lists

theorem blk_append_right {a : List U64} (b : List U64) (hl : a.length = k * N) (i : ℕ) :
    blk q N (a ++ b) (k + i) = blk q N b i := by
  funext c
  unfold blk vw; rw [add_mul, ← hl, add_assoc]; congr 2; simp_lists

theorem blk_slice {l : List U64} (hl : l.length = k * N) {s : ℕ} (hs : s + m ≤ k) (i : Fin m) :
    blk q N (l.slice (s * N) ((s + m) * N)) i = blk q N l (s + i) := by
  funext c
  have := idx_lt i c
  unfold blk
  rw [vw_slice q (hl ▸ Nat.mul_le_mul_right _ hs) (by rw [add_mul]; omega), add_mul, add_assoc]

theorem Vals.append {h : Ring.WF r q N logn ψ} {a b : List U64} {u : Fin k → Neg (ZMod q) N}
    {v : Fin m → Neg (ZMod q) N} (ha : Vals h a u) (hb : Vals h b v) :
    Vals h (a ++ b) (Fin.append u v) :=
  ⟨by rw [List.length_append, ha.len, hb.len, add_mul], ha.red.append hb.red, fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, ← ha.eq, Fin.val_castAdd, blk_append_left b ha.len]
    · rw [Fin.append_right, ← hb.eq, Fin.val_natAdd, blk_append_right b ha.len]⟩

theorem slice_len {l : List U64} (hl : l.length = k * N) {s : ℕ} (hs : s + m ≤ k) :
    (l.slice (s * N) ((s + m) * N)).length = m * N := by
  have := Nat.mul_le_mul_right N hs
  rw [List.slice_length, hl]; rw [add_mul] at this ⊢; omega

theorem Vals.slice {h : Ring.WF r q N logn ψ} {l : List U64} {v : Fin k → Neg (ZMod q) N}
    (hv : Vals h l v) {s : ℕ} (hs : s + m ≤ k) :
    Vals h (l.slice (s * N) ((s + m) * N)) fun i : Fin m => v ⟨s + i, by omega⟩ :=
  ⟨slice_len hv.len hs, hv.red.slice (hv.len ▸ Nat.mul_le_mul_right _ hs), fun i => by
    rw [← hv.eq, blk_slice hv.len hs]⟩

/-- `l` holds the integer coefficients of the ring elements `v`. -/
structure ICoefs (N : ℕ) {k : ℕ} (l : List I64) (v : Fin k → Neg ℤ N) : Prop where
  len : l.length = k * N
  eq : ∀ i : Fin k, Neg.ofCoeff (fun c : Fin N => l[i * N + c]!.val) = v i

theorem cast_ofCoeff (c : Fin N → ℤ) :
    Neg.cast (ZMod q) (Neg.ofCoeff c) = Neg.ofCoeff fun i => (c i : ZMod q) := by
  rw [Neg.cast, Neg.map, Neg.evalAt_ofCoeff]
  simp [Neg.ofCoeff, Algebra.smul_def]

/-- Entrywise reduction of integer coefficients. -/
theorem ICoefs.cast {a : List I64} {o : List U64} {v : Fin k → Neg ℤ N} (ha : ICoefs N a v)
    (hl : o.length = a.length) (ho : Bd q o) (e : ∀ t < a.length, vw q o t = (a[t]!.val : ZMod q)) :
    Coefs q N o fun i => Neg.cast (ZMod q) (v i) :=
  ⟨hl.trans ha.len, ho, fun i => by
    rw [← ha.eq, cast_ofCoeff, cf]; congr 1; funext c; exact e _ (ha.len ▸ idx_lt i c)⟩

/-- Entrywise centred lifts. -/
theorem Coefs.lift [NeZero N] {a : List U64} {o : List I64} {v : Fin k → Neg (ZMod q) N}
    (ha : Coefs q N a v) (hl : o.length = a.length)
    (e : ∀ t < a.length, o[t]!.val = (vw q a t).valMinAbs) : ICoefs N o fun i => Neg.lift (v i) :=
  ⟨hl.trans ha.len, fun i => by
    rw [Neg.lift]; congr 1; funext c; rw [ha.coeff]; exact e _ (ha.len ▸ idx_lt i c)⟩

end Sylvanite.Impl
