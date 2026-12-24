import Rime.Counted.Kept.Proof.Answers.Cert
import Rime.Counted.Kept.Proof.Chain.All
import Rime.Counted.Kept.Proof.Pass
import Rime.Counted.Kept.Proof.Typed.Base
open Cost Rime.Counted.Kept Rime.Counted.Strings
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 2000
set_option maxRecDepth 8000
namespace Rime.Counted.Answers.Blocks
open Classical Cost.Val Common Rime.Keygen Cost.Flat
open Cost.Circuit
open Rime
open Common (Bytes Out Prog call)
open Rime.Shake (Hash Ans moveString)
open Cost.Data (code)
variable {x : Caps} {I' Q' α' : Type} {R' : Q' → Type} {c : ℕ → ℕ}

open Rime.Counted.Kept (Bill Priced Tests shaChain shaBill)
open Rime.Counted.Kept.Library.Sound
def _root_.Rime.Counted.Kept.bills (ρ : Row) (i j : ℕ) : Bill := match i with
  | 0 => passBill j | 1 => ownBill j
  | 2 => (if j = 0 then ownBill 0 else shaBill ρ false false 0 1 1 0 1 0).add 12
  | 3 => (if j = 0 then patchBill else shaBill ρ true false (ρ.t - 1) 1 1 0 1 0).add 12
  | _ => (if j = 0 then patchBill else shaBill ρ true true (ρ.t - 1) 257 17004 27 45200 41).add 12
def _root_.Rime.Counted.Kept.texts (i : ℕ) : ℕ := [32, 22, 66337, 68586, 103000].getD i 0
theorem untyped : Tests (fun y => if false = true ∧ typed x y then 1 else 0) (.num 0) (.num 0) 1 1 0 1 0 := by simpa using no_tests
theorem kem_ans (h : Prints c (kemNums x.ρ)) : Kept.KemAns x 24 22 c ownBill := fun r j m row f _ => by
  refine ⟨fun t z => match z with | .inl y => fat x _ (fun _ => none) t (.inl y) | .inr y => strN y, ansC ownC (.comp (.keep 3) strC),
    fun _ => ownChain, by decide, by decide,
    have := own_plain fun _ => 1 = 4; _root_.Cost.Plain.mono inferInstance (by rw [calls_eq h]; decide),
    flat_same _ _ fun t z => match z with | .inl _ => .inl rfl | .inr y => .inr fun F => ⟨_, kem_value row _ t y F, .own .ret⟩,
    fun t z l => ?_, fun D π θ t v _ => ?_⟩
  · cases z with
    | inl y => have := calm_kem (fun _ => none) t (.inl y) l; dsimp only; generalize fat x (kemChain x r j m) (fun _ => none) t (.inl y) = p at this ⊢; exact this.out
    | inr y => exact (calm_ask (calm_str (short_of l)) fun _ => calm_ret).out
  have l := long_facts row; have L := long_le (x := x)
  refine ⟨answers_of (n₀ := fun ℓ => 10760 + 2 * ℓ + π.g * ((ℓ - 1) / 1088 + 8)) (n₁ := fun ℓ => 8 * x.L + 2 * ℓ + π.g * ((ℓ - 1) / 1088 + whole x) + 6)
    (fun y => by dsimp only; rw [fat_xof, fatX_none]; exact own_run y) (fun y => ?_) (xof_steps h (by decide) rfl) (fun ℓ => ?_) (own_within h) fun a g w => ?_,
    fun j hj t' => priced_congr (own_priced hj) fun w z => ?_⟩
  · exact (ex_from (To.now (c := strC) (w := code y) (j := 5) rfl) (ex_str (move_facts row y).1)).mono
      (fun o _ q => ⟨q.1.trans (code_pb o).symm, by rw [q.1, Val.size, pb_size]; omega⟩) (by omega)
  · have := Nat.mul_le_mul_left π.g (show (ℓ - 1) / 1088 + whole x ≤ wholeOf x.ρ + 1 * ((ℓ + 5) / 1088) by omega)
    rw [steps_eq h (by decide)]; simp only [List.getD_cons_zero, List.getD_cons_succ]; omega
  · refine ⟨_, _, _, Nat.le_succ _, Rz.after gp_str (streams _ _ _ fun _ => Str.whole), fun n p a1 a2 => ?_⟩
    have s := spent_le (g := g) (z := max (w + 1) 3) a2
    rw [show (max (w + 1) 3 - 1) / 1088 = w / 1088 by omega, Nat.mul_add, Nat.mul_add] at s
    beta_reduce; rw [units_eq (j := 1) h (by decide) (by simp)]; simp [upto, Tier.at, Tier.add, Tier.zero, Nat.add_mul]; omega
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    all_goals simp [value_comp, value_pair, value_ite, value_fst, value_snd, value_keep, fst_pair, snd_pair]
theorem prf_ans (h : Prints c (prfNums x.ρ)) : Kept.PrfAns x 66020 66337 c (bills x.ρ 2) := fun r j =>
  cert_of (up := false) (sis := false) (seen := prfSeen) (below := fun _ => pure 0) (k₀ := ownC) h (fun _ => ⟨rfl, le_rfl⟩) nofun nofun (fun t y => fat_prf _ t y _) nofun
    (calm_prf _) (fun _ _ => calm_ret) (fun _ _ _ => nofun) (fun t v e => ⟨⟨rfl, fun _ u => absurd rfl u, fun _ _ _ u => absurd rfl u, fun _ => ⟨rfl, rfl⟩⟩, ⟨e, rfl, rfl⟩, nofun⟩)
    (by decide) own_plain (a := 10760) (b := 2) (by decide) rfl (fun _ _ _ t v _ y => by rw [fat_xof, fatX_none]; exact own_run y) (fun _ _ _ => own_within h)
    (fun _ _ _ _ _ => own_priced (j := 0) (by decide)) (fun _ => ⟨untyped, ownChain_size, le_rfl, le_rfl⟩) (by decide) fun _ => rfl
theorem key_ans (h : Prints c (keyNums x.ρ)) : Kept.KeyAns x 68210 68586 c (bills x.ρ 3) := fun r =>
  cert_of (up := true) (sis := false) (seen := latSeen) (k₀ := patchC) h (fun r => ⟨rfl, by have := row_small r; omega⟩) nofun nofun (fat_key _) (fun _ _ _ => rfl)
    (calm_key _) calm_fips (fun _ _ _ => nofun) lat_sees (by have := patch_size; simp; omega) patch_plain (a := 13600) (b := 6) (by decide) rfl
    (fun _ _ _ t v e y => by exact patch_run (LatView.kept e) y) (fun _ _ e => by exact patch_within (LatView.kept e) h)
    (C₀ := patchChain) (P₀ := patchBill) (fun _ _ _ _ e => by exact patch_priced (LatView.kept e))
    (fun _ => ⟨untyped, patchChain_size, le_rfl, le_rfl⟩) (by decide) fun _ => rfl
theorem sis_ans (h : Prints c (sisNums x.ρ)) : Kept.SisAns x 1108210 103000 c (bills x.ρ 4) := fun r =>
  cert_of (X := sisChain x r) (R' := fun _ : Bytes => Out) (view := fun t => LatView x t.1.1.1.1.2.2.1.data t.1.1.1.2.2 t.1.2.2 t.2) (up := true) (sis := true) (seen := latSeen)
    (k₀ := patchC) h (fun r => ⟨rfl, by have := row_small r; omega⟩) id (fun _ => rfl) (fat_sis _)
    (fun _ u => absurd rfl u) (calm_sis _) (fun y _ => calm_down y) (fun D π θ _ y => ⟨.ask rfl fun o _ q => .ret ⟨⟨q.1.trans (code_pb o), (pb_size o).le⟩, by
      have : (port x (fun _ : Bytes => Out) D π 4 θ).fee (.inl y) = π.g * (((code y).size - 1) / 1088 + 2) := by
        change (library x D π 4).toll (.inl (code y)) = _; simp only [library, true_or, if_true]
        rw [show perms x 2 .all = 2 from (rfl : _ = (2049 + 1088 - 2) / 1088).trans (by norm_num)]
      have := Nat.mul_le_mul_left π.g (show ((code y).size - 1) / 1088 + 2 ≤ (code y).size / 1088 + 2 by omega)
      change (code y).size + (0 + (port x (fun _ : Bytes => Out) D π 4 θ).fee (.inl y)) ≤ _; omega⟩⟩)
    lat_sees (by have := patch_size; simp; omega) patch_plain (a := 13600) (b := 6) (by decide) rfl
    (fun _ _ _ t v e y => by exact patch_run (LatView.kept e) y)
    (fun _ _ e => by exact patch_within (LatView.kept e) h)
    (C₀ := patchChain) (P₀ := patchBill) (fun _ _ _ _ e => by exact patch_priced (LatView.kept e))
    (fun r => ⟨by simpa using typed_tests r, patchChain_size, feedT_size r, testT_size r⟩) (by decide) fun _ => rfl
def _root_.Rime.Counted.Kept.Covered (c : Row → ℕ → ℕ → ℕ) (ρ : Row) : Prop := Blocks.Covered c (fun _ => texts) bills ρ
instance {c ρ} : Decidable (Covered c ρ) := by unfold Covered; infer_instance
theorem _root_.Rime.Counted.Kept.parts_of {c : Row → ℕ → ℕ → ℕ} (h : ∀ ρ ∈ Rime.rows, Covered c ρ) : Kept.Parts c := Blocks.parts_at h fun x _ =>
  ⟨⟨passChain, by decide, fun _ hj _ _ => pass_priced hj⟩, kem_ans fun _ _ => rfl, prf_ans fun _ _ => rfl, key_ans fun _ _ => rfl,
    sis_ans fun _ _ => rfl⟩
end Rime.Counted.Answers.Blocks
