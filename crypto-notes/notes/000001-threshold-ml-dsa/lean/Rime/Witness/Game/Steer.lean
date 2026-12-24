import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Rime.Model.HashBytes
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Witness.Live.KeyEval
import Rime.Witness.Live.SignFlip
import Shared.Circuit.Base1
import Shared.Games.Signatures.Format
import Shared.Shell.Base
import Shared.Shell.Base.Via
open Rime.Encoding
noncomputable section
namespace Rime.Witness
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
open Rime.Live.Sign (chal byte msgOf)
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
  have t : (fun p : Fin (6 * 256) => (Vector.ofFn fun p : Fin (6 * 256) => (modpm ((0 : Vec 6 Fq) p).val 8192 * 2 ^ 19 + q / 2) / q)[p]) = 0 := by
    funext p; simp [modpm, q]
  have r : (hidden * 24 / 10 * 2 ^ 19 / q : ℕ) ≤ 5000 := by unfold q; omega
  simp only [choose, Common.low_form, a, List.filter_true, List.finRange_succ (n := 7), t, _root_.Rime.Live.scale_zero]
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
def pick0 (b : Bool) : Pick := ⟨mu b ++ w1Encode 0, List.replicate 48 (byte b), chal (byte b)⟩
variable {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (H : Bytes → Prog Z V Out) (hf : ∀ y, Sign.ev g (H y) = Sign.hash y)
include hf
theorem ev_steer {hidden t : ℕ} (hh : hidden ≤ 30000) (ht : t ≤ 5) (b) :
    Sign.ev g (steer H 0 0 hidden (mu b) (openSum t 0)) = some (pick0 b) := by
  have e : sampleInBall (Sign.hash (List.replicate 48 (byte b))) = chal (byte b) := rfl
  simp only [steer, Sign.ev_bind, Sign.ev_each, Sign.ev_map, Sign.ev_pure, hf, Sign.hash_point, Sign.take_const 48 (by decide), e,
    choose_zero hh ht (cells_zero ht hidden).2 (Sign.chal_admissible _), Option.map_some, (cells_zero ht hidden).1, pick0]
def hinted (η : Vec 6 Bool) : Vec 6 (ZMod 16) := fun i => useHint (η i) 0
theorem ev_point (rho b) {y z η} (d : Strong.sigDecode y = some ⟨List.replicate 48 (byte b), z, η⟩)
    (s : size (centred z) ≤ 1) : Sign.ev g (pointOf H ⟨rho, 0, 0⟩ (format [] (msgOf b)) y) = some (mu b ++ w1Encode (hinted η)) := by
  have a (c : Challenge) : (Mat.app 0 z - scale c fun i => (((0 : Vec 6 (Fin 1024)) i).val * 2 ^ 13 : Fq)) = 0 := by
    funext i; simp [Mat.app, scale, ringMul]
  simp only [pointOf, d, Option.elim_some, verify, recompute, Sign.ev_bind, Sign.ev_pure, Sign.ev_mu g H hf, a, hf, Sign.hash_point,
    Sign.take_const 48 (by decide)]
  rw [if_pos ⟨by omega, trivial⟩]
  exact congrArg (fun w => some (mu b ++ w1Encode w)) (funext fun i => rfl)
omit hf
theorem hinted_none : hinted (fun _ => false) = 0 := by funext i; simp [hinted, useHint_form, decompose_form, modpm, q]
theorem hinted_one : hinted (fun i => i = 0) ≠ 0 := fun e => by
  have := congrFun e 0; simp [hinted, useHint_form, decompose_form, modpm, q] at this; exact absurd this (by decide)
theorem encoded (b) {z : Vec 5 Fq} (s : size (centred z) ≤ 1) {η : Vec 6 Bool} (n : #{i | η i} ≤ 55) :
    ∃ y, Strong.sigDecode y = some ⟨List.replicate 48 (byte b), z, η⟩ :=
  (Strong.format_holds _).2 ⟨List.length_replicate, fun i => by
    have := (le_sup (f := fun i => (centred z i).natAbs) (mem_univ i)).trans s
    dsimp only at this ⊢; omega, n⟩
theorem shift_small : size (centred (shiftOf 0)) ≤ 1 := by
  refine Finset.sup_le fun i _ => ?_
  have : shiftOf 0 i = 0 ∨ shiftOf 0 i = 1 ∨ shiftOf 0 i = -1 := by unfold shiftOf; dsimp only; split_ifs <;> simp
  rcases this with e | e | e <;> simp only [centred, e] <;> decide +kernel
theorem zero_small : size (centred (0 : Vec 5 Fq)) ≤ 1 := by simp [size, centred]
theorem plain_fine : ¬ Whole.Headed (B.bytes fine) ∧ ¬ Whole.Headed (B.bytes (Sign.flip fine)) := by
  unfold Whole.Headed fine; decide +kernel
theorem plain_const (b : Fin 256) : ¬ Whole.Headed (B.bytes (fun _ => b : Out)) := by
  have : ∀ s ∈ Whole.tags, (padded s).getD 0 0 ≠ (padded s).getD 1 0 := by decide +kernel
  rintro ⟨s, hs, e⟩
  exact this s hs (by rw [← e]; rfl)
theorem plain_hash (y) : ¬ Whole.Headed (B.bytes (Sign.hash y)) := by
  unfold Sign.hash Sign.ballOf; split_ifs
  exacts [plain_fine.2, plain_fine.1, plain_const _, plain_const _, plain_const _]
theorem plain_point (b w) : ¬ Whole.Headed (mu b ++ w) := by
  have : ∀ s ∈ Whole.tags, (padded s).getD 0 0 ≠ (padded s).getD 1 0 := by decide +kernel
  rintro ⟨s, hs, e⟩
  exact this s hs (by rw [← e]; rfl)
theorem plain_zero : ¬ Whole.Half 0 := by unfold Whole.Half; decide +kernel
end Rime.Witness
