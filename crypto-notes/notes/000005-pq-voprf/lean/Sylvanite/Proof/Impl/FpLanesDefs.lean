import Sylvanite.Gen.FpLanes
import Sylvanite.Proof.Impl.FpRing
/-! Vocabulary for arithmetic modulo p in eight lanes. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
variable {L : Usize}

abbrev L32 (L : Usize) := Array (Array U32 8#usize) L
abbrev L64 (L : Usize) := Array (Array U64 8#usize) L
/-- Limb i of lane l. -/
def l32 (a : L32 L) (l i : ℕ) : ℕ := ((a.val[i]!).val[l]!).val
/-- Column i of lane l. -/
def l64 (a : L64 L) (l i : ℕ) : ℕ := ((a.val[i]!).val[l]!).val

/-- Lane l of a holds x l in Montgomery form, below 2p. -/
structure Rep8 (p : ℕ) (a : L32 L) (x : ℕ → ZMod p) : Prop where
  norm : ∀ l < 8, ∀ i, l32 a l i < 2 ^ 29
  lt : ∀ l < 8, val29 (l32 a l) L.val < 2 * p
  eq : ∀ l < 8, (val29 (l32 a l) L.val : ZMod p) = x l * 2 ^ (29 * L.val)

/-- c holds the constants for the modulus p in every lane. -/
structure Lanes.WF (c : fp_lanes.Lanes L) (p : ℕ) : Prop where
  ok : POk L.val p
  hi : L.val ≤ 24
  norm : ∀ l < 8, ∀ i, l32 c.p l i < 2 ^ 29
  eq : ∀ l < 8, val29 (l32 c.p l) L.val = p
  ninv_lt : ∀ l < 8, (c.ninv.val[l]!).val < 2 ^ 29
  ninv_eq : ∀ l < 8, ((c.ninv.val[l]!).val * l32 c.p l 0 + 1) % 2 ^ 29 = 0
  one : Rep8 p c.one fun _ => 1

theorem dflt32 (l : ℕ) : ((default : Array U32 8#usize).val[l]!).val = 0 := g32_repeat (L := 8#usize) l
theorem dflt64 (l : ℕ) : ((default : Array U64 8#usize).val[l]!).val = 0 := g64_repeat (L := 8#usize) l
theorem l32_of_le (a : L32 L) (l : ℕ) {i : ℕ} (h : L.val ≤ i) : l32 a l i = 0 := by
  unfold l32; rw [getElem!_neg a.val i (by simpa using h)]; exact dflt32 l
theorem l64_of_le (a : L64 L) (l : ℕ) {i : ℕ} (h : L.val ≤ i) : l64 a l i = 0 := by
  unfold l64; rw [getElem!_neg a.val i (by simpa using h)]; exact dflt64 l

theorem get32_spec (a : L32 L) (i l : Usize) (hi : i.val < L.val) (hl : l.val < 8) :
    fp_lanes.get32 a i l ⦃ x => x.val = l32 a l.val i.val ⦄ := by
  unfold fp_lanes.get32
  step as ⟨r, hr⟩
  step as ⟨x, hx⟩
  rw [hx, hr, l32, getElem!_pos a.val, getElem!_pos]
theorem get64_spec (a : L64 L) (i l : Usize) (hi : i.val < L.val) (hl : l.val < 8) :
    fp_lanes.get64 a i l ⦃ x => x.val = l64 a l.val i.val ⦄ := by
  unfold fp_lanes.get64
  step as ⟨r, hr⟩
  step as ⟨x, hx⟩
  rw [hx, hr, l64, getElem!_pos a.val, getElem!_pos]
theorem set32_spec (a : L32 L) (i l : Usize) (x : U32) (hi : i.val < L.val) (hl : l.val < 8) :
    fp_lanes.set32 a i l x ⦃ r => ∀ k j, l32 r k j = if k = l.val ∧ j = i.val then x.val else l32 a k j ⦄ := by
  unfold fp_lanes.set32
  step as ⟨r, back, hr, hb⟩
  step as ⟨y, hy⟩
  subst hb hy
  intro k j
  simp only [l32, Array.set_val_eq]
  rw [get_set' _ _ (by simpa using hi)]
  by_cases e : j = i.val
  · rw [if_pos e, Array.set_val_eq, get_set' _ _ (by simpa using hl), e, hr, getElem!_pos a.val _ (by simpa using hi)]
    by_cases d : k = l.val <;> simp [d]
  · simp [e]
theorem set64_spec (a : L64 L) (i l : Usize) (x : U64) (hi : i.val < L.val) (hl : l.val < 8) :
    fp_lanes.set64 a i l x ⦃ r => ∀ k j, l64 r k j = if k = l.val ∧ j = i.val then x.val else l64 a k j ⦄ := by
  unfold fp_lanes.set64
  step as ⟨r, back, hr, hb⟩
  step as ⟨y, hy⟩
  subst hb hy
  intro k j
  simp only [l64, Array.set_val_eq]
  rw [get_set' _ _ (by simpa using hi)]
  by_cases e : j = i.val
  · rw [if_pos e, Array.set_val_eq, get_set' _ _ (by simpa using hl), e, hr, getElem!_pos a.val _ (by simpa using hi)]
    by_cases d : k = l.val <;> simp [d]
  · simp [e]

end Sylvanite.Impl
