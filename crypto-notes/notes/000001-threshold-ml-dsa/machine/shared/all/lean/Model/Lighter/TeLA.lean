import Model.Lighter.TeDef
/-! Means over the noise. -/
namespace Lighter.TeL
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' avg avgVec)
attribute [local instance] Semiring.natCast Ring.intCast
open Skel E2E
theorem nsum3 (v : Nat → Nat) : sumTo 3 v = v 0 + v 1 + v 2 := by simp [sumTo]
theorem vec_add {N : Nat} : ∀ (m : Nat) (F G : (Nat → Nat) → ℝ), avgVec N m (fun U => F U + G U) = avgVec N m F + avgVec N m G
  | 0, _, _ => rfl
  | m + 1, F, G => by
    show avg N (fun u => avgVec N m fun U => F (Noise.vcons u U) + G (Noise.vcons u U))
      = avg N (fun u => avgVec N m fun U => F (Noise.vcons u U)) + avg N (fun u => avgVec N m fun U => G (Noise.vcons u U))
    rw [← Noise.avg_add]; exact Noise.avg_congr fun u _ => vec_add m _ _
theorem avg_rev (N : Nat) (f : Nat → ℝ) : avg N (fun u => f (N - 1 - u)) = avg N f := by
  unfold Noise.avg; rw [sumTo_rev]
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub Noise.avg Noise.avgVec
theorem iv_t {p : Prop} [Decidable p] (h : p) : (iv p : ℝ) = 1 := if_pos h
theorem iv_f {p : Prop} [Decidable p] (h : ¬ p) : (iv p : ℝ) = 0 := if_neg h
theorem iv_nn (p : Prop) [Decidable p] : (0 : ℝ) ≤ iv p := Noise.iv_nonneg p
theorem iv_le {p q : Prop} [Decidable p] [Decidable q] (h : p → q) : (iv p : ℝ) ≤ iv q := by
  by_cases c : p
  · rw [iv_t c, iv_t (h c)]; exact Std.le_refl _
  · rw [iv_f c]; exact iv_nn q
theorem lin_avg (N : Nat) : LinExp (fun F : Nat → ℝ => avg N F) := ⟨Noise.avg_add N, Noise.avg_mul_left N⟩
theorem avg_nn {N : Nat} {f : Nat → ℝ} (hN : 0 < N) (h : ∀ i, i < N → 0 ≤ f i) : 0 ≤ avg N f := by
  have := Noise.avg_le (N := N) (f := fun _ => (0 : ℝ)) (g := f) h
  rwa [Noise.avg_const hN] at this
variable {R : Row}
theorem fine_le {F G : Nat → ℝ} (h : ∀ d, d < 150994944 → F d ≤ G d) : R.fineR F ≤ R.fineR G := by
  unfold Row.fineR
  refine Noise.avg_le fun u _ => Noise.avgVec_le 3 fun v hv => h _ ?_
  have := hv 0 (by decide); have := hv 1 (by decide); have := hv 2 (by decide)
  generalize above R.A u = a
  omega
theorem lin_fine (R : Row) : LinExp R.fineR where
  add F G := by
    unfold Row.fineR; rw [← Noise.avg_add]; exact Noise.avg_congr fun u _ => vec_add 3 _ _
  smul c F := by
    unfold Row.fineR; rw [← Noise.avg_mul_left]; exact Noise.avg_congr fun u _ => Noise.avgVec_mul_left c 3 _
theorem fine_const (R : Row) (c : ℝ) : R.fineR (fun _ => c) = c := by
  unfold Row.fineR
  rw [Noise.avg_congr (g := fun _ => c) fun u _ => Noise.avgVec_const (by decide) c 3, Noise.avg_const (by decide)]
theorem fine_nn {F : Nat → ℝ} (h : ∀ d, 0 ≤ F d) : 0 ≤ R.fineR F := by
  have := fine_le (R := R) (F := fun _ => 0) (G := F) fun d _ => h d
  rwa [fine_const] at this
theorem fine_avg (R : Row) (M : Nat) (F : Nat → Nat → ℝ) : R.fineR (fun d => avg M fun r => F r d) = avg M fun r => R.fineR (F r) := by
  unfold Row.fineR
  rw [Noise.avg_comm]
  exact Noise.avg_congr fun u _ => Noise.avgVec_avg M 3 fun r v => F r (𝐒 * (15 - above R.A u) + (v 0 + v 1 + v 2))
theorem noise_le {F G : Option Nat × Option Nat → ℝ} (h : ∀ u d d', u < 𝐔 → d < 150994944 → d' < 150994944 →
    F (R.level u d, R.level (𝐔 - 1 - u) d') ≤ G (R.level u d, R.level (𝐔 - 1 - u) d')) : R.noiseR F ≤ R.noiseR G :=
  Noise.avg_le fun u hu => fine_le fun d hd => fine_le fun d' hd' => h u d d' hu hd hd'
theorem lin_noise (R : Row) : LinExp R.noiseR where
  add F G := by
    unfold Row.noiseR; rw [← Noise.avg_add]
    refine Noise.avg_congr fun u _ => ?_
    rw [← (lin_fine R).add]; congr 1; funext d; exact (lin_fine R).add _ _
  smul c F := by
    unfold Row.noiseR; rw [← Noise.avg_mul_left]
    refine Noise.avg_congr fun u _ => ?_
    rw [← (lin_fine R).smul]; congr 1; funext d; exact (lin_fine R).smul _ _
/-- The noise reaches a. -/
def rb (a : Int) : Option Nat → Bool
  | none => false
  | some n => decide (a ≤ n)
noncomputable def reach (a : Int) (o : Option Nat) : ℝ := iv (rb a o = true)
theorem tail_eq (R : Row) (a : Int) : R.tail a = avg 𝐔 fun u => R.fineR fun d => reach a (R.level u d) := by
  unfold Row.tail
  refine Noise.avg_congr fun u _ => congrArg R.fineR (funext fun d => ?_)
  cases R.level u d <;> rfl
theorem noise_fst (R : Row) (a : Int) : R.noiseR (fun e => reach a e.1) = R.tail a := by
  rw [tail_eq]
  exact Noise.avg_congr fun u _ => congrArg R.fineR (funext fun d => fine_const R (reach a (R.level u d)))
theorem noise_snd (R : Row) (a : Int) : R.noiseR (fun e => reach a e.2) = R.tail a := by
  rw [tail_eq, ← avg_rev 𝐔 fun u => R.fineR fun d => reach a (R.level u d)]
  exact Noise.avg_congr fun u _ => fine_const R (R.fineR fun d => reach a (R.level (𝐔 - 1 - u) d))
theorem fine_E (R : Row) (g : Nat → Rat) : ofRat (R.fine.E g) = R.fineR fun d => ofRat (g d) := by
  unfold Row.fine Row.fineR
  rw [Dist.E_bind]
  unfold unifNat
  rw [E_unif_range]
  refine Noise.avg_congr fun u _ => ?_
  rw [Dist.E_map]
  unfold draws
  rw [E_prodF_unif (by decide)]
  exact Noise.avgVec_congr 3 fun v _ => by rw [nsum3]
theorem noise_E (R : Row) (g : Option Nat × Option Nat → Rat) : ofRat (R.noiseLaw.E g) = R.noiseR fun e => ofRat (g e) := by
  unfold Row.noiseLaw Row.noiseR
  rw [Dist.E_bind]
  unfold unifNat
  rw [E_unif_range]
  refine Noise.avg_congr fun u _ => ?_
  rw [Dist.E_bind, fine_E]
  congr 1; funext d
  rw [Dist.E_map, fine_E]
theorem ofRat_ind (o : Option Bool) (j : Bool) : ofRat (ind (o == some j)) = iv (o = some j) := by
  by_cases c : o = some j
  · rw [iv_t c, c, beq_self_eq_true]; exact Real.ofRat_one
  · rw [iv_f c, beq_false_of_ne c]; exact Real.ofRat_zero
theorem pr_noise (R : Row) (g : Option Nat × Option Nat → Option Bool) (j : Bool) :
    ofRat (R.noiseLaw.Pr fun e => g e == some j) = R.noiseR fun e => iv (g e = some j) := by
  unfold Dist.Pr; rw [noise_E]; congr 1; funext e; exact ofRat_ind _ _
theorem pr_range {α : Type} (d : Dist α) (g : α → Option Bool) : 0 ≤ ofRat (d.Pr fun e => g e == some false) ∧
    0 ≤ ofRat (d.Pr fun e => g e == some true) ∧ ofRat (d.Pr fun e => g e == some false) + ofRat (d.Pr fun e => g e == some true) ≤ 1 := by
  refine ⟨ofRat_nonneg (d.E_nonneg fun _ => ind_nonneg _), ofRat_nonneg (d.E_nonneg fun _ => ind_nonneg _), ?_⟩
  rw [← Real.ofRat_add, ← Real.ofRat_one, Real.ofRat_le]
  unfold Dist.Pr
  rw [← Dist.E_add]
  refine d.E_test_le_one fun x => ?_
  show 0 ≤ ind (g x == some false) + ind (g x == some true) ∧ ind (g x == some false) + ind (g x == some true) ≤ 1
  rcases g x with _ | _ | _ <;> decide +kernel
end Lighter.TeL
