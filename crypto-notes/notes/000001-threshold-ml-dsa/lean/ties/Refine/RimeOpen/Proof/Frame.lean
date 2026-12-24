import Refine.RimeOpen.Abs
import Refine.Rime.Proof.Frame
/-! # The hash of the open form's frames -/
noncomputable section
namespace Rime.Tie.OpenTie
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Result Rust rime
open Common hiding fixed
open Rime.Tie (IsFrame new_frame IsParty pair_number_spec)
open Aeneas.Std.WP
variable [X : rime.Ext] {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ}

/-- The prefix of the open form. -/
def pre : String := "rime/open-65/"
@[step] theorem h_frame (nm : String) {row : params.Row} (hr : IsLine row ℓ) (tag : Slice U8) (h : bytes tag.val = ascii nm)
    (hl : nm.length ≤ 40) : frame.h row tag ⦃ f => IsFrame f (pre ++ nm) [] ∧ f.input.val.length = 64 ⦄ := by
  have hs : params.Suite.set row.suite = ok 65#u8 := by rw [hr.suite]; rfl
  unfold frame.h
  simp only [hr.form, hs, hr.shaped, Bool.false_eq_true, if_false, bind_tc_ok]
  refine new_frame pre nm _ tag ?_ h (by have : "rime/open-65/".length = 13 := rfl; simp only [pre]; omega)
  rw [Array.val_to_slice, pre]; decide
theorem pair_number_parties {a b : U16} {i j : Fin ℓ.n} (ha : IsParty a i) (hb : IsParty b j) (hn : ℓ.n ≤ 16) :
    frame.pair_number a b ⦃ r => r.val = 256 * pairNumber (G := G φ κ) i j ⦄ := by
  unfold IsParty at ha hb
  have := i.isLt; have := j.isLt
  refine spec_mono (pair_number_spec a b (by omega) (by omega)) fun r e => ?_
  rw [e, ha, hb]; rfl
end Rime.Tie.OpenTie
