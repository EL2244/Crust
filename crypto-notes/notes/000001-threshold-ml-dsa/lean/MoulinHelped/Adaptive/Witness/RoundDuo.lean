import MoulinHelped.Adaptive.Witness.Across
import MoulinHelped.Adaptive.Witness.RoundReady
import MoulinHelped.Adaptive.Witness.RoundStep
/-! # Two signers and a helper in the game with falls -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness.Round
open Classical Finset Function Shared.Games Moulin.Proof Common

theorem pure_inj {α : Type} {a b : α} (h : PMF.pure a = PMF.pure b) : a = b := (PMF.mem_support_pure_iff _ _).1 (h ▸ (PMF.mem_support_pure_iff _ _).2 rfl)
theorem lifted_back (x : Fq) : ((((x.val : ℕ) : Moulin.Fp).val : ℕ) : Fq) = x := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((ZMod.val_lt x).trans (by norm_num [q, Moulin.P])), ZMod.natCast_zmod_val]
/-- Three parties with T = 2 and f = 1. -/
abbrev duo : Setup := ⟨3, 64, 1, 1, 0, 32, fun _ => 0, fun j => j.val + 1, fun _ => 2, fun _ => .c32, fun _ => 1⟩
theorem duo_fit : duo.Fit := (tie_ok (G := duo) (C := ∅)).2 MoulinHelped.Fast.Witness.duo0_ok
theorem duo_f (ρ : ℕ) : duo.f ρ = 1 := rfl
theorem duo_home (j : Party duo) : duo.committee j = 0 := rfl
theorem duo_alone (S key ρ) : ¬ (Task.reshare S key ρ : Task duo).Ok := fun h => by
  obtain ⟨i, hi⟩ := h.2.1
  obtain ⟨j, hj⟩ := h.2.2.2.2.2
  exact h.2.2.2.1 ((mem_filter.1 hj).2.symm.trans (mem_filter.1 (h.1 hi)).2)
theorem duo_holders {t : Task duo} (h : t.Ok) : t.holders = univ := by
  have three {S : Finset (Party duo)} : #S ≤ 3 := (card_le_univ S).trans_eq (Fintype.card_fin 3)
  rcases t with ρ | ⟨S, key, K, _ | k, w, T⟩ | ⟨S, key, ρ⟩
  · exact eq_univ_of_card _ (le_antisymm (card_le_univ _) h.2.2.1)
  · exact eq_univ_of_card _ (le_antisymm (card_le_univ _) h.2.2.1.1)
  · obtain u | u := h.2.2.2.2.2.2
    · cases u.1
    · have a : 2 * (1 + (k + 1) - 1) + 1 ≤ #S := u.2.1
      have := u.1; have := three (S := S); omega
  · exact absurd h (duo_alone _ _ _)
theorem capped_duo {z : Stand duo} (ok : ∀ y ∈ heads z.w, y.2.Ok) (once : ∀ j κ, (heads z.w).countP (fun y => y.1 = j ∧ y.2.cap.1 = κ) ≤ 1)
    (few : (z.opened.map (·.2.2)).sum ≤ 32) : z.Capped := fun D _ => by
  let _ := Bad.of D
  refine ⟨fun t => ?_, ((List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _).trans few⟩
  rw [count_heads]
  by_cases e : t.cap.1 = 2
  · refine (List.countP_eq_zero.2 fun y m u => ?_).le.trans (Nat.zero_le _)
    have := ok y m
    obtain ⟨i, _ | _ | _⟩ := y
    iterate 2 exact absurd ((of_decide_eq_true u).2.trans e) nofun
    exact duo_alone _ _ _ this
  rw [show t.cap.2 = 1 by cases t; exacts [rfl, rfl, absurd rfl e]]
  refine (List.countP_mono_left fun y m u => ?_).trans (once (((univ \ duo.corrupt).min).getD 0) t.cap.1)
  simp only [decide_eq_true_eq, Task.IsLeader, duo_holders (ok y m)] at u ⊢
  exact ⟨by rw [u.1]; rfl, u.2⟩
end MoulinHelped.Adaptive.Witness.Round
