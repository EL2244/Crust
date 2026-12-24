import Mathlib.FieldTheory.Finite.Basic
import Sylvanite.Spec.Ext
import Sylvanite.Gen.Ext
import Sylvanite.Proof.Impl.ZqVec
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
variable {z : zq.Zq} {q : ℕ}

abbrev KA := Array U64 8#usize

/-- A well-formed element: entries below q, zero from position e on. -/
structure KOk (q e : ℕ) (a : KA) : Prop where
  bd : Bd q a.val
  zero : ∀ i, e ≤ i → vw q a.val i = 0

/-- The element of `F_q[Y]/(Y^e - β)` with the entries of `a` as coefficients. -/
noncomputable def kv [Fact q.Prime] (e : ℕ) (β : ZMod q) (a : KA) : Kx e β :=
  ∑ i ∈ Finset.range e, vw q a.val i • Kx.y e β ^ i

/-- `x` describes `F_q[Y]/(Y^e - β)`; `Ext::new` establishes it. -/
structure Ext.WF (q : ℕ) (x : ext.Ext) (e : ℕ) (β : ZMod q) : Prop where
  e_eq : x.e.val = e
  pos : 1 ≤ e
  le : e ≤ 8
  tb : Tw.Rep q x.tb β

theorem aidx_spec {α : Type} [Inhabited α] {n : Usize} (s : Array α n) (i : Usize) (h : i.val < n.val) :
    s.index_usize i ⦃ x => x = s.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos]

theorem aupd_spec {α : Type} {n : Usize} (s : Array α n) (i : Usize) (x : α) (h : i.val < n.val) :
    s.update i x ⦃ r => r.val = s.val.set i.val x ⦄ := by
  step as ⟨r, hr⟩
  simp [hr]

theorem rep_get {α : Type} [Inhabited α] (n : Usize) (x : α) {i : ℕ} (hi : i < n.val) :
    (Array.repeat n x).val[i]! = x := by
  rw [Array.repeat_val, getElem!_pos _ _ (by simpa using hi), List.getElem_replicate]

theorem vw_k0 (q i : ℕ) : vw q ext.K0.val i = 0 := by
  by_cases h : i < 8
  · unfold ext.K0 vw; rw [rep_get _ _ h]; simp
  · exact vw_of_le (by scalar_tac)

theorem k0_ok (h : Zq.WF z q) (e : ℕ) : KOk q e ext.K0 :=
  ⟨fun i hi => by have := h.gt; unfold ext.K0; rw [rep_get _ _ (by scalar_tac)]; simp; omega,
    fun i _ => vw_k0 q i⟩

theorem vw_k1 (q i : ℕ) : vw q ext.K1.val i = if i = 0 then 1 else 0 := by
  by_cases h : i < 8
  · unfold ext.K1 vw; interval_cases i <;> simp [Array.make]
  · rw [vw_of_le (by scalar_tac), if_neg (by omega)]

theorem k1_ok (h : Zq.WF z q) {e : ℕ} (he : 1 ≤ e) : KOk q e ext.K1 :=
  ⟨fun i hi => by
    have := h.gt
    have : i < 8 := by scalar_tac
    unfold ext.K1; interval_cases i <;> simp [Array.make] <;> omega,
   fun i _ => by rw [vw_k1, if_neg (by omega)]⟩

variable [Fact q.Prime]

theorem kv_k1 {e : ℕ} (he : 1 ≤ e) (β : ZMod q) : kv e β ext.K1 = 1 := by
  simp [kv, vw_k1, show 0 < e from he]

end Sylvanite.Impl
