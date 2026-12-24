-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.RegHeader
import Refine.Flat203.Proof.Math.Labels
/-! # The labels of the header that registration writes -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Refine.Aggregate Refine.Flat Refine.Registration aggregate_flat_verify_registered
open Refine.Flat203.Reg (ofDigits_words packed_digit)
open Common (Bytes)
open Aggregate.Flat (addr)
open Aggregate.Registered (labelOf)

variable {pks : List Bytes}

theorem label_header (h2 : pks.length ≤ 2 ^ 14) (hle : ∀ i < pks.length, leastOf pks i ≤ i) (named : List Word) {i : ℕ}
    (hi : i < pks.length) : labelOf ((Registration.listOf pks).header named) named.length (Registration.listOf pks).n i =
      leastOf pks i := by
  obtain ⟨-, -, nk⟩ := listOf_n h2
  by_cases c : ∀ i < pks.length, leastOf pks i = i
  · rw [header_own c, labelOf, if_pos, c i hi]
    rw [List.getD_cons_zero, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · obtain ⟨h3, h4⟩ := packed_digit (leastOf pks) (Registration.listOf pks).n pks.length fun j hj => by
      have := hle j hj; omega
    rw [header_labelled c, labelOf, if_neg, Nat.add_comm 1, List.cons_append, List.drop_succ_cons, List.drop_left, List.map_map,
      ← h4 i hi]
    · generalize ∑ j ∈ Finset.range pks.length, leastOf pks j * 2 ^ ((Registration.listOf pks).n * j) = S at h3 ⊢
      generalize (Registration.listOf pks).n * pks.length = t at h3 ⊢
      rw [show (Fin.val ∘ fun a => (Fin.ofNat (2 ^ 64) (S / 2 ^ (64 * a)) : Word)) = fun a => S / (2 ^ 64) ^ a % 2 ^ 64 from
        funext fun a => by rw [← pow_mul]; rfl, ofDigits_words, Nat.mod_eq_of_lt (a := S)]
      rw [← pow_mul]
      exact h3.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [List.cons_append, List.getD_cons_zero, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega

theorem header_labels_spec (at' : Slice U64)
    (ha : List.Forall₂ (fun pk (a : U64) => le 8 a.val = List.ofFn (addr pk)) pks at'.val) (h2 : pks.length ≤ 2 ^ 14)
    (n : Usize) (nm root) (named : List Word) : registered.header.Header.new at' n nm root ⦃ h =>
      h.keys.val = pks.length ∧ h.n = n ∧ ∀ i : Usize, i.val < pks.length → h.label i ⦃ l => l.val =
        labelOf ((Registration.listOf pks).header named) named.length (Registration.listOf pks).n i ⦄ ⦄ := by
  have hl := ha.length_eq
  unfold registered.header.Header.new
  step with labels_of_spec ha h2 as ⟨l, own, e1, e2, e3⟩
  have ll : l.val.length = pks.length := by simpa using congrArg List.length e1
  split
  · rename_i c
    refine (spec_ok _).2 ⟨by simp [hl], rfl, fun i hi => ?_⟩
    rw [label_header h2 e2 named hi, e3.1 c i hi, registered.header.Header.label, if_neg (by simp [alloc.vec.Vec.new])]
    exact (spec_ok _).2 rfl
  · refine (spec_ok _).2 ⟨by simp [hl], rfl, fun i hi => ?_⟩
    rw [label_header h2 e2 named hi, registered.header.Header.label, if_pos (by show i.val < l.val.length; omega)]
    step as ⟨x, hx⟩
    have := congrArg (·[i.val]?) e1
    simp only [List.getElem?_map, List.getElem?_range hi, List.getElem?_eq_getElem (ll ▸ hi), Option.map_some,
      Option.some.injEq] at this
    rw [← this, ← hx]
    scalar_tac

end Refine.FlatRegistered.Code
