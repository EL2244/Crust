import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Rime.Mldsa87.Masked.Proof.Figures.Defs
import Rime.Mldsa87.Masked.Witness.Live.Hash
import Rime.Mldsa87.Proof.HashBytes.Plan
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
open Rime.Mldsa87.Encoding
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Live hiding Fair Flat Keyed Sound Sure Width accept_zero bit_ofBits check_zero cross_zero energy_zero fine fineBall fine_admissible fine_ball fine_energy fine_small fine_weight fold_zero keyCheck_zero logMgf_zero ofBits recovered samp_of samp_when samp_zero samp_zeroStr scale_zero started step_zero toyF toyH toyTable toyTable_support toyWorld val val_H val_all val_bind val_discard val_expand val_failure val_ite val_map val_mapM val_mapM' val_mapM_none val_need val_pure val_test val_test_some value_zero vec_zero widths zeroAns zeroBits zeroStr zero₁ zero₂ zero₃ zero₄ zero₅ zero₆ zero₇
open Rime.Mldsa87.Live hiding accept_zero fine_admissible first_rows samp_zero widths zero₁ zero₂ zero₃ zero₄ zero₅ zero₆
open Rime.Mldsa87.MaskedForm.Live
open Rime.Live.Sign (byte msgOf)
open Rime.Mldsa87.Live.Sign (chal)
theorem least_first {α : Type} (f : α → ℤ) (a : α) (l : List α) (e : ∀ b ∈ l, f a ≤ f b) : least (a :: l) f = some a := by
  unfold least
  rw [List.foldl_cons, Option.elim_none]
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.foldl_cons, Option.elim_some, if_neg (not_lt.2 (e c (by simp)))]
    exact ih fun b hb => e b (by simp [hb])
theorem phase_zero (p) : phase (fun _ => 0) p = 0 := by simp [phase, q]
theorem turn_zero (e : ℕ) (p) : turn (fun _ => 0) e p = 0 := by simp [turn]
theorem phase_dec {t : ℕ} (ht : t ≤ 5) (p) : phase (openSum t 0) p = (32 * t : ℕ) := by
  simp only [phase, openSum, Pi.zero_apply, ZMod.val_zero]; interval_cases t <;> decide +kernel
theorem cells_zero {t : ℕ} (ht : t ≤ 5) (hidden : ℕ) :
    (cells 0 hidden (openSum t 0)).w1 0 = 0 ∧ (cells 0 hidden (openSum t 0)).o 0 = fun _ => 256 * (t : ℤ) := by
  have v (κ p) : ((phases 0 (openSum t 0)).a κ p + (phases 0 (openSum t 0)).b κ p + 2048).val = 32 * t + 2048 := by
    simp only [Phases.a, Phases.b, phases, phase_zero, Fin.getElem_fin, Vector.getElem_ofFn, Pi.zero_apply, turn_zero, phase_dec ht]
    interval_cases t <;> decide +kernel
  have f (n o p) : flip n o 0 p = 0 := by simp [flip]
  constructor <;> funext p <;> simp only [cells, f, Fin.getElem_fin, Vector.getElem_ofFn, v] <;> interval_cases t <;> simp
theorem score_pos {r d : ℤ} (hr : 0 ≤ r) (hd : 0 ≤ d) : 0 ≤ 2 * (r / 4) ^ 2 - (max (r - d) 0 / 4) ^ 2 := by
  have a : 0 ≤ max (r - d) 0 / 4 := by omega
  have b : max (r - d) 0 / 4 ≤ r / 4 := by omega
  nlinarith
theorem choose_zero {hidden n : ℕ} (hh : hidden ≤ 30000) (hn : n ≤ 5) {C : Cells} (e : C.o 0 = fun _ => 256 * (n : ℤ)) {c : Challenge} (a : admissible c = true) :
    choose hidden 0 C (fun _ => c) = some 0 := by
  have t : (fun p : Fin (8 * 256) => (Vector.ofFn fun p : Fin (8 * 256) => (modpm ((0 : Vec 8 Fq) p).val 8192 * 2 ^ 19 + q / 2) / q)[p]) = 0 := by
    funext p; simp [modpm, q]
  have r : (hidden * 24 / 10 * 2 ^ 19 / q : ℕ) ≤ 5000 := by unfold q; omega
  simp only [choose, Common.Standard.power2Round_eq, a, List.filter_true, List.finRange_succ (n := 7), t, Live.scale_zero]
  generalize (hidden * 24 / 10 * 2 ^ 19 / q : ℕ) = r2 at r
  refine least_first _ _ _ fun m _ => ?_
  simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.val_zero, Fin.zero_eta, e]
  refine le_trans (le_of_eq (sum_eq_zero fun p _ => ?_)) (sum_nonneg fun p _ => ?_)
  · have (d : ℤ) (hd : 15104 ≤ d) : max ((r2 : ℤ) - d) 0 = 0 := max_eq_right (by omega)
    interval_cases n <;> norm_num [this]
  · split
    · positivity
    · exact score_pos (Int.natCast_nonneg _) (abs_nonneg _)
abbrev mu (b : Bool) : Bytes := List.replicate 64 (byte b)
def pick0 (b : Bool) : Pick := ⟨mu b ++ w1Encode 0, List.replicate 64 (byte b), chal fine (byte b)⟩
variable {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (H : Bytes → Prog Z V Out) (hf : ∀ y, Live.Sign.ev g (H y) = Live.Sign.hash y)
include hf
theorem ev_steer {hidden t : ℕ} (hh : hidden ≤ 30000) (ht : t ≤ 5) (b) :
    Live.Sign.ev g (steer H 0 0 hidden (mu b) (openSum t 0)) = some (pick0 b) := by
  have e : sampleInBall (Live.Sign.hash (List.replicate 64 (byte b))) = chal fine (byte b) := rfl
  simp only [steer, Live.Sign.ev_bind, Live.Sign.ev_each, Live.Sign.ev_map, Live.Sign.ev_pure, hf, Live.Sign.hash_point, Live.Sign.take_const 64 (by decide), e,
    choose_zero hh ht (cells_zero ht hidden).2 (Live.Sign.chal_admissible _), Option.map_some, (cells_zero ht hidden).1, pick0]
def hinted (η : Vec 8 Bool) : Vec 8 (ZMod 16) := fun i => useHint (η i) 0
theorem ev_point (rho b) {y z η} (d : Strong.sigDecode y = some ⟨List.replicate 64 (byte b), z, η⟩)
    (s : size (centred z) ≤ 1) : Live.Sign.ev g (pointOf H ⟨rho, 0, 0⟩ (format [] (msgOf b)) y) = some (mu b ++ w1Encode (hinted η)) := by
  have a (c : Challenge) : (Mat.app 0 z - scale c fun i => (((0 : Vec 8 (Fin 1024)) i).val * 2 ^ 13 : Fq)) = 0 := by
    funext i; simp [Mat.app, scale, ringMul]
  simp only [pointOf, d, Option.elim_some, verify, recompute, Live.Sign.ev_bind, Live.Sign.ev_pure, Live.Sign.ev_mu g H hf, a, hf, Live.Sign.hash_point,
    Live.Sign.take_const 64 (by decide)]
  rw [if_pos ⟨by omega, trivial⟩]
  exact congrArg (fun w => some (mu b ++ w1Encode w)) (funext fun i => rfl)
omit hf
theorem hinted_none : hinted (fun _ => false) = 0 := by funext i; simp [hinted, useHint_form, decompose_form, modpm, q]
theorem hinted_one : hinted (fun i => i = 0) ≠ 0 := fun e => by
  have := congrFun e 0; simp [hinted, useHint_form, decompose_form, modpm, q] at this; exact absurd this (by decide)
theorem shift_small : size (centred (shiftOf 0)) ≤ 1 := by
  refine Finset.sup_le fun i _ => ?_
  have : shiftOf 0 i = 0 ∨ shiftOf 0 i = 1 ∨ shiftOf 0 i = -1 := by unfold shiftOf; dsimp only; split_ifs <;> simp
  rcases this with e | e | e <;> simp only [centred, e] <;> decide +kernel
theorem zero_small : size (centred (0 : Vec 7 Fq)) ≤ 1 := by simp [size, centred]
theorem plain_fine : ¬ Whole.Headed (B.bytes fine) ∧ ¬ Whole.Headed (B.bytes (Live.Sign.flip fine)) := by
  unfold Whole.Headed fine; decide +kernel
theorem plain_const (b : Fin 256) : ¬ Whole.Headed (B.bytes (fun _ => b : Out)) := by
  have : ∀ s ∈ Whole.tags, (padded s).getD 0 0 ≠ (padded s).getD 1 0 := by decide +kernel
  rintro ⟨-, s, hs, e⟩
  exact this s hs (by rw [← e]; rfl)
theorem plain_hash (y) : ¬ Whole.Headed (B.bytes (Live.Sign.hash y)) := by
  unfold Live.Sign.hash Live.Sign.ballOf; split_ifs
  exacts [plain_fine.2, plain_fine.1, plain_const _, plain_const _, plain_const _]
theorem plain_point (b w) : ¬ Whole.Headed (mu b ++ w) := by
  have : ∀ s ∈ Whole.tags, (padded s).getD 0 0 ≠ (padded s).getD 1 0 := by decide +kernel
  rintro ⟨-, s, hs, e⟩
  exact this s hs (by rw [← e]; rfl)
theorem plain_zero : ¬ Whole.Half 0 := by unfold Whole.Half; decide +kernel
end Rime.Mldsa87.MaskedForm.Witness
