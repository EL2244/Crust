-- Copied by test/flat-copies.py. Do not edit.
import Refine.Flat203.Proof.Opening
import Rust.Std.Spec
import Rust.FlatVerifyRegistered.Funs.Opening
/-! # The place of a position among rising positions -/
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result aggregate_flat_verify_registered

theorem rising_place_spec (rising : Slice U32) (x : U32) (hs : (rising.val.map (·.val)).Pairwise (· < ·))
    (hx : x.val ∈ rising.val.map (·.val)) :
    opening.place rising x ⦃ r => r.val = (rising.val.map (·.val)).idxOf x.val ∧ r.val < rising.length ⦄ := by
  set l := rising.val.map (·.val) with hl
  have hk : l.idxOf x.val < l.length := List.idxOf_lt_length_iff.2 hx
  have hn : l.length = rising.val.length := List.length_map _
  have get (j : ℕ) (h : j < rising.val.length) : rising.val[j].val = l[j]'(hn ▸ h) := by simp [hl]
  have at_k : l[l.idxOf x.val] = x.val := List.getElem_idxOf hk
  unfold opening.place opening.place_loop
  refine loop.spec_decr_nat (fun j => rising.val.length - j.val) (fun j => j.val ≤ l.idxOf x.val) _ _ _ ?_ (by simp)
  intro j hj
  have hj' : j.val < rising.val.length := by omega
  unfold opening.place_loop.body
  simp only [show j < rising.len by scalar_tac, if_true]
  step as ⟨y, hy⟩
  have e : y.val = l[j.val]'(hn ▸ hj') := by rw [hy, get]
  split
  · rename_i c
    have c' : y.val < x.val := c
    have : j.val ≠ l.idxOf x.val := fun h => by simp only [h, at_k] at e; omega
    step as ⟨j', h'⟩
    omega
  · rename_i c
    have c' : ¬ y.val < x.val := c
    have : j.val = l.idxOf x.val := by
      by_contra h
      have := List.pairwise_iff_getElem.1 hs j.val _ (hn ▸ hj') hk (by omega)
      omega
    simp only [WP.spec_ok]
    exact ⟨this, hj'⟩

end Refine.FlatRegistered.Code
