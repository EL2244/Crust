import MoulinMajority.Live.Hints.Proof.TransferOffset
import MoulinMajority.Live.Proof.NewPoints
/-! # From the attempt to normal vectors: the join -/
open Common Shared.Gauss.Numbers MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.Live.Hints
open Common Finset Moulin.Proof MoulinMajority.Correct Classical Shared.Games MoulinMajority.IdealSigner
open Moulin (Fp)
open Moulin.Live (Chal49)
open scoped ENNReal
variable {G : Setup}
attribute [local irreducible] Common.sampleInBall

/-- With the offset of least score and the challenge c, the nonce y meets the three bounds. -/
def Fits (rho : Shared.Games.Rho) (A : Mat) (k : Pair) (c : Fin 256 → ℤ) (y : Both Fq) : Prop :=
  let p : Pick := ⟨least row A (digitsOf A y) 0, [], c⟩; Short A k y p (signatureOf rho A k y p)
theorem chal_le {ψ : (Fin 256 → ℤ) → ℝ≥0∞} (h : ∀ c, ψ c ≤ 2) :
    mean (unif Chal49) (fun c => ψ c.1) ≤ mean (unif Out) (fun o => ψ (sampleInBall o)) + .ofReal (1 / 2 ^ 60) := by
  let φ (c : Fin 256 → ℤ) : ℝ≥0∞ := 1 - 2⁻¹ * ψ c
  have half (c) : 2⁻¹ * ψ c ≤ 1 := (mul_le_mul_right (h c) _).trans_eq (ENNReal.inv_mul_cancel (by norm_num) (by norm_num))
  have whole {α : Type} (p : PMF α) (f : α → Fin 256 → ℤ) : mean p (fun x => φ (f x)) + 2⁻¹ * mean p (fun x => ψ (f x)) = 1 := by
    rw [← mean_mul, ← mean_add]
    exact (mean_congr _ fun x _ => tsub_add_cancel_of_le (half _)).trans (mean_const ..)
  have a := Moulin.Live.mean_sampled_le (φ := φ) fun c => tsub_le_self
  have b : mean (unif Chal49) (fun c => φ c.1) + 2⁻¹ * mean (unif Chal49) (fun c => ψ c.1) ≤
      mean (unif Chal49) (fun c => φ c.1) + (1 / 2 ^ 400 + 2⁻¹ * mean (unif Out) fun o => ψ (sampleInBall o)) := by
    rw [whole _ Subtype.val, ← add_assoc]
    exact (whole (unif Out) sampleInBall).ge.trans (add_le_add a le_rfl)
  have c := mul_le_mul_right ((ENNReal.add_le_add_iff_left (mean_ne_top _ fun _ => tsub_le_self)).1 b) 2
  rw [mul_add, ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, one_mul, add_comm] at c
  refine c.trans (add_le_add le_rfl ?_)
  rw [← Smoothing.ofReal_half_pow, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show (400 : ℕ) = 61 + 339 from rfl, pow_add]
  have : (1 : ℝ) ≤ 2 ^ 339 := one_le_pow₀ one_le_two
  generalize (2 : ℝ) ^ 339 = X at this
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith
/-- For one offset, the first answer gives a success with this chance. -/
theorem one_offset (core : Core) (mass : Mass) {k : Pair} (hp : Passes row k) (rho A i) {γ : ℝ} (h : Succeeds γ A k)
    (a : Both Fp) (m : Pair) (small : ∀ e, Small (middle a m e)) :
    .ofReal (0.586 * γ) ≤ mean (unif Out) (fun o => ind (Filter (sampleInBall o)) *
      mean (unif Moulin.Block) fun β => mean (unif (Moulin.Coin × Fp)) (fun u => ind (Passed k (sampleInBall o) i β u)) *
        mean plain fun d => ind (Fits rho A k (sampleInBall o) (lifted a m (β.nonce i) d))) + .ofReal (1 / 2 ^ 55 + 1 / 2 ^ 60) := by
  let ψ (e : Both Fp) (c : Fin 256 → ℤ) : ℝ≥0∞ := ind (Filter c) * ideal (middle a m e) fun z => ind (Good rho A k c z)
  have two (e c) : ψ e c ≤ 2 := (mul_le_mul' (ind_le_one _) (le_trans (ENNReal.tsum_le_tsum fun z => mul_le_mul_right (ind_le_one _) _)
    (mass (middle a m e)))).trans_eq (one_mul _)
  have low : .ofReal γ ≤ mean (unif Out) (fun o => mean (unif (Both Fp)) fun e => ψ e (sampleInBall o)) + .ofReal (1 / 2 ^ 60) := by
    rw [mean_comm, ← mean_add_const]
    exact le_mean _ fun e _ => (h rho _ (small e)).trans (chal_le (ψ := ψ e) (two e))
  calc ENNReal.ofReal (0.586 * γ) = .ofReal 0.586 * .ofReal γ := ENNReal.ofReal_mul (by norm_num)
    _ ≤ .ofReal 0.586 * mean (unif Out) (fun o => mean (unif (Both Fp)) fun e => ψ e (sampleInBall o)) + .ofReal (1 / 2 ^ 60) := by
        refine (mul_le_mul_right low _).trans ((mul_add ..).trans_le (add_le_add le_rfl ?_))
        exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (by norm_num))
    _ ≤ _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ← add_assoc, ← mean_mul]
        refine add_le_add ((mean_mono _ fun o _ => ?_).trans_eq (mean_add_const ..)) le_rfl
        by_cases f : Filter (sampleInBall o)
        · simp only [ψ, ind_pos f, one_mul]
          exact core k (keyTest_of hp) ⟨sampleInBall o, ⟨o, rfl⟩, f⟩ i a m (Fits rho A k (sampleInBall o))
        · simp only [ψ, ind_neg f, zero_mul, mean_const, mul_zero, zero_le]
theorem nonce_form (π : Past G) (hrow : π.t.row = row) (x d e : Pair) : π.y x (d + e) =
    let r := d + residue row (modP x - (both π.o - unlift row (e - π.others))) d
    (modq r.1 + (π.C.1 + modq (e - π.others).1), modq r.2 + (π.C.2 + modq (e - π.others).2)) := by
  have b : both (fun g => flat (modP x) g - π.o g) = modP x - both π.o := by
    conv_rhs => rw [← both_flat (modP x)]
    rfl
  have form : rounded π.t (fun g => flat (modP x) g - π.o g) (d + e - π.others) =
      d + residue row (modP x - (both π.o - unlift row (e - π.others))) d + (e - π.others) := by
    rw [rounded, b, add_sub_assoc, Round.residue_shift', hrow, add_right_comm]
  have m {n : ℕ} (a b : Vec n ℤ) : modq (a + b) = modq a + modq b := funext fun _ => Int.cast_add _ _
  simp only [Past.y, form]
  generalize d + residue row _ d = r
  generalize e - π.others = ρ
  exact Prod.ext (by simp only [Prod.fst_add, m]; abel) (by simp only [Prod.snd_add, m]; abel)
theorem has_offset {π : Past G} (ok : π.Ok) {e : Pair} (tame : Tame e) : ∃ a m, (∀ e', Small (middle a m e')) ∧
    ∀ x d, π.y x (d + e) = lifted a m x d := by
  obtain ⟨hrow, -, f63, card, -, -, lifts, typ⟩ := ok
  let β : Block := default
  obtain ⟨y, ey, n1, n2⟩ := lifts β 0 (-π.rest)
  rw [hrow, card, nonce_eq, neg_add_cancel] at n1 n2
  rw [show -π.rest = (-π.rest - e) + e from (sub_add_cancel ..).symm, nonce_form π hrow, nonce_eq] at ey
  obtain ⟨m, hm, small⟩ := offset _ (π.C.1 + modq (e - π.others).1, π.C.2 + modq (e - π.others).2) π.rest e _ β 0 y typ tame (by omega) ey n1 n2
  refine ⟨_, m, small, fun x d => ?_⟩
  rw [nonce_form π hrow, lifted, ← (Prod.mk.inj hm).1, ← (Prod.mk.inj hm).2]
theorem excess_tame {π : Past G} (ok : π.Ok) : .ofReal 0.999 ≤ mean π.t.excess fun e => ind (Tame e) := by
  obtain ⟨hrow, f1, f63, -, r1, r2, -⟩ := ok
  have one (d) (hd : d ∈ [Class.c32.row.d1, Class.c32.row.d2]) :
      √((π.t.f + 1) * dev (narrowChain π.t.f d) ^ 2 - dev d ^ 2) ^ 2 ≤ 0.004 * dev d ^ 2 := by
    have h : (1000 : ℝ) * ((π.t.f + 1) * chainSq (narrowChain π.t.f d)) ≤ 1004 * chainSq d := by
      exact_mod_cast (narrowChains π.t.f (mem_Icc.2 ⟨f1, f63⟩) d hd).2
    rw [Real.sq_sqrt']
    refine max_le ?_ (by positivity)
    rw [dev_sq, dev_sq]; nlinarith
  rw [Task.excess, r1, r2, hrow]
  exact tameOften _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (one _ (by simp)) (one _ (by simp))
theorem first_zero {c : Fin 16 → Fin 256 → ℤ} (h : Filter (c 0)) : first c = some 0 := by
  rw [first, List.finRange_succ, List.find?_cons_of_pos (by simpa using h)]
theorem draw_eq (k : Pair) (c : Fin 256 → ℤ) (i : Fin 4) (F : Pair → ℝ≥0∞) :
    mean (unif Moulin.Block) (fun β => mean (unif (Moulin.Coin × Fp)) (fun u => ind (Passed k c i β u)) * F (β.nonce i)) =
      mean (unif BlockDraw) fun z => ind (AcceptedAt k c i z) * F (slice (Block.nonce z.1) i) := by
  refine Eq.trans (mean_congr _ fun β _ => ?_) (mean_unif_prod (α := Block) (β := Fin 4 → Coin × Fp) _).symm
  simp only [nonce_eq, mean_mul_const]
  refine congrArg (· * _) ?_
  rw [← Ladder.each_unif, ← Gauss.mean_each_coord (fun _ : Fin 4 => unif (Moulin.Coin × Fp)) i fun u => ind (Passed k c i β u)]
  refine mean_congr _ fun u _ => ?_
  unfold AcceptedAt
  rw [nonce_eq, accepts_eq, logRatio_eq, noise_eq]; rfl
theorem transfer_of (core : Core) (mass : Mass) : Transfer := fun G π rho A k i γ ok _ hp hγ h => by
  let W (z : BlockDraw) (y : Both Fq) (q : Option Pick) : Prop := ∃ p ∈ q, AcceptedAt k p.c i z ∧ Short A k y p (signatureOf rho A k y p)
  let S := π.mean A i fun z y q => ind (W z y q)
  have whole : π.fails rho A k i + S = 1 := by
    simp only [S, Past.fails, Past.mean, ← mean_add]
    simp only [W, add_comm (ind ¬ _), ind_add_ind_not, mean_const]
  let T (o : Out) (z : BlockDraw) (δ : Pair) : ℝ≥0∞ := ind (Filter (sampleInBall o)) * (ind (AcceptedAt k (sampleInBall o) i z) *
    ind (Fits rho A k (sampleInBall o) (π.y (slice (Block.nonce z.1) i) δ)))
  have a : mean (unif BlockDraw) (fun z => mean π.t.blurred fun δ => mean (unif Out) fun o => T o z δ) ≤ S := by
    refine mean_mono _ fun z _ => mean_mono _ fun δ _ => le_mean _ fun o _ => ?_
    rw [← Gauss.mean_each_coord (fun _ : Fin 16 => unif Out) 0 fun o => T o z δ]
    refine mean_mono _ fun o' _ => ?_
    simp only [T, ← ind_and]
    refine ind_mono fun ⟨f, acc, fit⟩ => ⟨⟨least row A _ 0, take 48 (o 0), sampleInBall (o' 0)⟩, ?_, acc, fit⟩
    rw [pickFrom, first_zero (c := fun j => sampleInBall (o' j)) f]; rfl
  let X (e : Pair) : ℝ≥0∞ := mean (unif Out) fun o => mean (unif BlockDraw) fun z => mean plain fun d => T o z (d + e)
  have b : mean π.t.excess X = mean (unif BlockDraw) (fun z => mean π.t.blurred fun δ => mean (unif Out) fun o => T o z δ) := by
    simp only [X, Task.blurred, mean_bind', mean_pure', ok.1]
    rw [mean_comm, ← mean_congr _ fun z _ => mean_comm π.t.excess _ _]
    simp only [mean_comm π.t.excess (unif BlockDraw)]
    rw [mean_comm]
    refine mean_congr _ fun z _ => ?_
    rw [mean_comm]
    exact mean_congr _ fun e _ => mean_comm ..
  have c (e) (tame : Tame e) : .ofReal (0.586 * γ) ≤ X e + .ofReal (1 / 2 ^ 55 + 1 / 2 ^ 60) := by
    obtain ⟨a, m, small, form⟩ := has_offset ok tame
    refine (one_offset core mass hp rho A i h a m small).trans (add_le_add (le_of_eq (mean_congr _ fun o _ => ?_)) le_rfl)
    simp only [T, form, mean_mul]
    exact congrArg (_ * ·) (draw_eq k (sampleInBall o) i fun x => mean plain fun d => ind (Fits rho A k (sampleInBall o) (lifted a m x d)))
  have d : .ofReal (0.58 * γ) ≤ S + .ofReal (1 / 2 ^ 54) := calc
    _ ≤ .ofReal 0.999 * .ofReal (0.586 * γ) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal (by nlinarith)
    _ ≤ mean π.t.excess fun e => ind (Tame e) * .ofReal (0.586 * γ) := by
        rw [mean_mul_const]; exact mul_le_mul_left (excess_tame ok) _
    _ ≤ mean π.t.excess fun e => X e + .ofReal (1 / 2 ^ 54) := mean_mono _ fun e _ => by
        by_cases t : Tame e
        · rw [ind_pos t, one_mul]; exact (c e t).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by norm_num)))
        · rw [ind_neg t, zero_mul]; exact zero_le
    _ ≤ _ := by rw [mean_add_const, b]; exact add_le_add a le_rfl
  have top (x y : ℝ≥0∞) (e : x + y = 1) : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (e ▸ le_self_add)
  have hF := top _ _ whole
  have hS := top _ _ ((add_comm ..).trans whole)
  have w := congrArg ENNReal.toReal whole
  have d' := toReal_le_add_ofReal hS (by positivity) d
  rw [ENNReal.toReal_add hF hS, ENNReal.toReal_one] at w
  rw [ENNReal.toReal_ofReal (by positivity)] at d'
  rw [← ENNReal.ofReal_toReal hF]
  exact ENNReal.ofReal_le_ofReal (by linarith)
end MoulinMajority.Live.Hints
