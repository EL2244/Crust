import Refine.GraupelKeygen.Proof.Program.Lines
import Refine.MoulinUnaided.Proof.Program.Keep
/-! # The places of keys and masks of a set of rows -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GraupelKeygen.Program
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog Layout
variable [graupel_keygen.Ext] {n w first : ℕ} {S : mac.Placed} {r i l : Usize}
namespace Rows
section Stacks
variable {T : mac.Stacks} (h : StacksAre T) {v j : Usize} (hv : v.val < 98304)
include h hv
theorem stack_width : T.masks_at v ⦃ x => x.val = 3 ⦄ := by
  unfold mac.Stacks.masks_at
  have := Prog.slots_val
  step as ⟨i, hi⟩
  rw [Prog.slots_val] at hi
  exact nats_index h.masks (by omega)
theorem stack_key (hj : j.val < 6) : T.key v j ⦃ x => x.val = stack v.val j.val ⦄ := by
  have := Prog.slots_val
  unfold mac.Stacks.key
  step as ⟨i, hi⟩
  rw [Prog.slots_val] at hi
  refine spec_bind (nats_index h.first (by omega)) fun a ha => ?_
  rw [hi] at ha
  have : a.val ≤ 30 := by omega
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  rw [h5, h3, h4, h2, ha, Prog.slots_val]; rfl
theorem stack_mask (hj : j.val < 3) : T.mask v j ⦃ x => x.val = stack v.val (3 + j.val) ⦄ := by
  have := Prog.slots_val; have := keys_val
  unfold mac.Stacks.mask
  step as ⟨i, hi⟩
  rw [Prog.slots_val] at hi
  refine spec_bind (nats_index h.first (by omega)) fun a ha => ?_
  rw [hi] at ha
  have : a.val ≤ 30 := by omega
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  rw [h5, h3, h4, h2, h1, ha, Prog.slots_val, keys_val, Nat.add_assoc]; rfl
end Stacks

/-- The rows fill whole places inside the stacks. -/
def Fit (n w first : ℕ) : Prop := w % 3 = 0 ∧ 0 < w ∧ first + n * (w / 3) ≤ 98304
theorem fit_long : Fit 1 256974 0 := by unfold Fit; omega
theorem fit_small : Fit 16 3 85658 := by unfold Fit; omega
theorem Fit.slot (f : Fit n w first) {r i : ℕ} (hr : r < n) (hi : i < w) : w / 3 * r + i / 3 < n * (w / 3) := by
  have := Nat.mul_le_mul_left (w / 3) (show r + 1 ≤ n from hr)
  have := f.1
  rw [Nat.mul_comm n]; rw [Nat.mul_succ] at *; omega
theorem Fit.place (f : Fit n w first) {r i : ℕ} (hr : r < n) (hi : i < w) : first + (w / 3 * r + i / 3) < 98304 := by
  have := f.slot hr hi; have := f.2.2; omega
variable (f : Fit n w first) (h : Sited S n w first) (hr : r.val < n)
include f h hr
theorem width_spec : S.width r ⦃ x => x.val = 3 ⦄ := by
  have sp := f.slot hr f.2.1; have pl := f.place hr f.2.1
  unfold mac.Placed.width
  refine spec_bind (nats_index h.starts (by omega)) fun a ha => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (nats_index h.places (by rw [castSize, ha]; omega)) fun b hb => ?_
  rw [castSize, ha] at hb
  exact stack_width h.stacked (by rw [castSize, hb]; omega)
theorem slot_spec' (hi : i.val < w) : S.slot r i ⦃ v => v.val = w / 3 * r.val + i.val / 3 ⦄ := by
  have pl := f.place hr hi
  unfold mac.Placed.slot
  refine spec_bind (nats_index h.starts (by omega)) fun a ha => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (width_spec f h hr) fun x hx => ?_
  refine spec_bind (Pl.div_is hx (by omega)) fun y hy => ?_
  exact Pl.add_is (by rw [castSize, ha, hy]) (by omega)
theorem place_spec (hi : i.val < w) : S.place r i ⦃ v => v.val = first + (w / 3 * r.val + i.val / 3) ⦄ := by
  unfold mac.Placed.place
  refine spec_bind (slot_spec' f h hr hi) fun a ha => ?_
  refine spec_bind (nats_index h.places (ha ▸ f.slot hr hi)) fun b hb => spec.ret ?_
  rw [castSize, hb, ha]
theorem mask_spec (hi : i.val < w) :
    S.mask r i ⦃ a => a.val = stack (first + (w / 3 * r.val + i.val / 3)) (3 + i.val % 3) ⦄ := by
  have pl := f.place hr hi
  unfold mac.Placed.mask
  refine spec_bind (place_spec f h hr hi) fun a ha => ?_
  refine spec_bind (width_spec f h hr) fun x hx => ?_
  refine spec_bind (Pl.rem_is hx (by omega)) fun y hy => ?_
  refine spec_bind (stack_mask h.stacked (by omega) (by omega)) fun z hz => ?_
  have := stack_lt (v := a.val) (j := 3 + y.val) (by omega) (by omega)
  refine spec_mono (slot_spec (by omega)) fun t ht => ?_
  rw [ht, hz, ha, hy]
theorem key_beside_spec (hi : i.val < w) (hl : l.val < 3) :
    S.key_beside r i l ⦃ a => a.val = stack (first + (w / 3 * r.val + i.val / 3)) l.val ⦄ := by
  have pl := f.place hr hi
  unfold mac.Placed.key_beside
  refine spec_bind (place_spec f h hr hi) fun a ha => ?_
  refine spec_bind (stack_key h.stacked (by omega) (by omega)) fun z hz => ?_
  have := stack_lt (v := a.val) (j := l.val) (by omega) (by omega)
  refine spec_mono (slot_spec (by omega)) fun t ht => ?_
  rw [ht, hz, ha]
theorem key_spec (hl : l.val < 3) : S.key r l ⦃ a => a.val = stack (first + w / 3 * r.val) l.val ⦄ :=
  spec_mono (key_beside_spec f h (i := 0#usize) hr f.2.1 hl) fun a ha => by simpa using ha
omit f in
theorem carried_cell (hi : i.val < w) {β : Type} {g : Usize → Result β} {Q : β → Prop}
    (hg : ∀ x : Usize, x.val = r.val * w + i.val → x.val < S.carried.val.length → g x ⦃ y => Q y ⦄) :
    (do let a ← r * S.masks; let b ← a + i; g b) ⦃ y => Q y ⦄ := by
  have lt := h.carried ▸ cell_lt hr hi
  have e := h.masks
  refine spec_bind (Usize.mul_spec (by rw [e]; scalar_tac)) fun x hx => ?_
  rw [e] at hx
  refine spec_bind (Usize.add_spec (by scalar_tac)) fun y hy => hg y (by omega) (by omega)
end Rows
end Refine.GraupelKeygen.Program
