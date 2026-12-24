import Model.Smooth.Cond5
import Model.Smooth.Laws
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 3000
namespace Sm
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo tsum th G eps exp rho pm mass Noise.avgVec prodTo

open Skel (Dist Dom)
open Sig.Real (ofRat)
open Sig.Assemble (Rq coef ofInts matVec)

open Classical in
/-- The matrices that the whole dither of the small set does not smooth to within 2^−1000. -/
noncomputable def badMat (A : E2E.Mat) : Bool :=
  decide (¬ Smooth 2816 1536 (tv ((11432 * 11432 : Nat) : ℝ) ((1809 * 1809 : Nat) : ℝ)) (phi A) (((2 ^ 1000 : Nat) : ℝ)⁻¹))

/-- 1 + 2^−81.5, per attempt. -/
def F0 : Rat := 1 + 7 / (10 * 2 ^ 81)

theorem dl_ofRat_inv_pow (k : Nat) : ofRat (1 / 2 ^ k) = (((2 ^ k : Nat) : ℝ))⁻¹ := by
  rw [show (1 : Rat) / 2 ^ k = (((2 ^ k : Nat) : Rat))⁻¹ by rw [Rat.natCast_pow, Rat.div_def, Rat.one_mul]; rfl,
    Real.ofRat_inv, Real.ofRat_natCast]

theorem dl_ind_iv (p : Prop) (i j : Decidable p) : ofRat (Skel.ind (@decide p i)) = @iv ℝ _ _ p j := by
  unfold iv
  cases i with
  | isTrue h => rw [if_pos h]; rfl
  | isFalse h => rw [if_neg h]; rfl

theorem badMat_share : E2E.matLaw.Pr badMat ≤ 1 / 2 ^ 1282 := by
  apply Real.ofRat_le.1
  have e : ofRat (E2E.matLaw.Pr badMat)
      = badShare ((11432 * 11432 : Nat) : ℝ) ((1809 * 1809 : Nat) : ℝ) (((2 ^ 1000 : Nat) : ℝ)⁻¹) := by
    unfold E2E.matLaw Dist.Pr E2E.draws E2E.unifNat badShare
    rw [Dist.E_map, E_prodF_unif (by decide), show (30 * 256 : Nat) = 7680 from rfl]
    refine Noise.avgVec_congr _ (fun v _ => ?_)
    exact dl_ind_iv _ _ _
  have h := share_of_mean mean_small_whole (by decide) (by decide) (by decide) 1000 (by decide)
  rw [show 2283 - 1000 - 1 = 1282 from rfl] at h
  rw [e, dl_ofRat_inv_pow]
  have p : (0 : ℝ) < ((2 ^ 1282 : Nat) : ℝ) := Noise.cast_pos (Nat.two_pow_pos _)
  apply Noise.le_of_mul_le p
  rw [Field.mul_inv_cancel (Noise.cast_ne (Nat.two_pow_pos _)), CommSemiring.mul_comm]
  exact h

theorem dl_pm_draws_unif (N n : Nat) {v : Nat → Nat} (hs : Supp n v) (hv : ∀ i, i < n → v i < N) :
    pm (E2E.draws (E2E.unifNat N) 0 n) v = ((N : ℝ)⁻¹) ^ n := by
  unfold E2E.draws E2E.unifNat
  rw [pm_prodF _ _ _ hs, ← prodTo_const]
  exact prodTo_congr (fun i hi => by rw [pm_unif List.nodup_range (List.mem_range.2 (hv i hi)), List.length_range])

theorem dl_flat_ge (r w : Nat → Int) (hr : ∀ n, n < 2816 → -8238285127680 ≤ r n ∧ r n ≤ 8238285127680)
    (hr0 : Supp 2816 r) (hw : ∀ m, m < 1536 → 0 ≤ w m ∧ w m < 𝐪) (hw0 : Supp 1536 w) :
    ((𝐏ₙ : ℝ)⁻¹) ^ 2816 * ((𝐪ₙ : ℝ)⁻¹) ^ 1536 ≤ pm E2E.flatView (r, w) := by
  unfold E2E.flatView
  have a := (pm_bind (E2E.draws (E2E.unifNat 𝐏ₙ) 0 2816) (fun r => (E2E.draws (E2E.unifNat 𝐪ₙ) 0 1536).map fun w =>
    ((fun n => if n < 2816 then cmod (r n) 𝐏 else 0 : Nat → Int), (fun m => if m < 1536 then (w m : Int) else 0 : Nat → Int)))
    (r, w)).term_le (a := cut 2816 fun n => (r n % 𝐏).toNat) trivial
  refine Std.le_trans ?_ a
  rw [dl_pm_draws_unif _ _ (supp_cut _ _) (fun i hi => by rw [cut_lt _ hi]; omega)]
  apply Noise.mul_le_left (pow_nonneg' (Noise.inv_nonneg' (Noise.cast_nonneg _)) _)
  rw [← dl_pm_draws_unif 𝐪ₙ 1536 (v := cut 1536 fun m => (w m).toNat) (supp_cut _ _)
    (fun i hi => by rw [cut_lt _ hi]; have := hw i hi; omega)]
  refine (pm_map _ _ (r, w)).term_le (Prod.ext (funext fun n => ?_) (funext fun m => ?_))
  · show (if n < 2816 then cmod ((cut 2816 (fun n => (r n % 𝐏).toNat) n : Nat) : Int) 𝐏 else 0) = r n
    split
    · next h => rw [cut_lt _ h]; have := hr n h; unfold cmod; split <;> omega
    · next h => exact (hr0 n (by omega)).symm
  · show (if m < 1536 then ((cut 1536 (fun m => (w m).toNat) m : Nat) : Int) else 0) = w m
    split
    · next h => rw [cut_lt _ h]; have := hw m h; omega
    · next h => exact (hw0 m (by omega)).symm

def liftY (X e : Nat → Int) : Nat → Int := cut 2816 fun n => Lift.lifted (E2E.lam n) (X n) (e n)
def toFq (w : Nat → Int) : Nat → Fq := fun m => if m < 1536 then (w m : Fq) else 0

theorem polyQ_liftY (X e : Nat → Int) {i : Nat} (hi : i < 11) :
    polyQ (liftY X e) i = E2E.polysQ (fun n => Lift.Round (E2E.lam n) (X n) (e n)) i := by
  unfold polyQ E2E.polysQ
  refine Assemble.ofInts_congr (fun j hj => ?_)
  unfold liftY Lift.Round
  rw [cut_lt _ (by omega), Int.emod_emod]

theorem phi_liftY (A : E2E.Mat) (X e : Nat → Int) : phi A (liftY X e) = toFq (E2E.liftView A X e).2 := by
  funext m
  unfold phi toFq E2E.liftView E2E.abar
  split
  · next h =>
    simp only [if_pos h]
    unfold coef
    rw [ZP.intCast_val, polyQ_liftY X e (i := 5 + m / 256) (by omega)]
    congr 2
    unfold matVec
    exact sumTo_congr (fun l hl => by rw [polyQ_liftY X e (by omega)])
  · rfl

theorem dl_widths_le {f : Nat} (h1 : 1 ≤ f) (h2 : f ≤ 63) (n : Nat) :
    tv ((11432 * 11432 : Nat) : ℝ) ((1809 * 1809 : Nat) : ℝ) n ≤ tE f n / ((𝐏ₙ : ℝ) * (𝐏ₙ : ℝ)) := by
  have P0 : (0 : ℝ) < (𝐏ₙ : ℝ) := Noise.cast_pos (by decide)
  have key : ∀ σ : Nat, ((σ : Rat) * ((𝐏ₙ : Rat) * (𝐏ₙ : Rat)) ≤ tEq f n) → (σ : ℝ) ≤ tE f n / ((𝐏ₙ : ℝ) * (𝐏ₙ : ℝ)) := by
    intro σ h
    have a := Real.ofRat_le.2 h
    rw [Real.ofRat_mul, Real.ofRat_mul, Real.ofRat_natCast, Real.ofRat_natCast] at a
    have b := kn_div_le (a := (σ : ℝ)) (b := 1) (c := tE f n) (by grind) (Noise.mul_pos' P0 P0)
      (by rw [Semiring.mul_one]; exact a)
    rwa [show (σ : ℝ) / 1 = (σ : ℝ) by grind] at b
  have r := (tE_range h1 h2 n).1
  unfold tv
  unfold partOf at r
  split
  · next h =>
    rw [if_pos h] at r
    exact key _ (Rat.le_trans (by decide +kernel) r)
  · next h =>
    rw [if_neg h] at r
    exact key _ (Rat.le_trans (by decide +kernel) r)

theorem dl_coeff_le {t : ℝ} (ht : 0 < t) (e Y a : Int) (h : 𝐏 * Y = a + e) :
    DG t 0 e ≤ rho (t / ((𝐏ₙ : ℝ) * (𝐏ₙ : ℝ))) ((Y : ℝ) - (a : ℝ) / (𝐏ₙ : ℝ))
      * ((𝐏ₙ : ℝ)⁻¹ * (G (t / ((𝐏ₙ : ℝ) * (𝐏ₙ : ℝ))))⁻¹) := by
  have P0 : (0 : ℝ) < (𝐏ₙ : ℝ) := Noise.cast_pos (by decide)
  have c : (𝐏ₙ : ℝ) * (Y : ℝ) = (a : ℝ) + (e : ℝ) := by
    rw [← Ring.intCast_add, ← h, Ring.intCast_mul, ← Ring.intCast_natCast]; rfl
  generalize (𝐏ₙ : ℝ) = p at *
  have pn : p ≠ 0 := by grind
  have u0 := kn_div_pos ht (Noise.mul_pos' P0 P0)
  have e1 : p * p * (t / (p * p)) = t := by grind
  have s1 := rho_scale pn u0 ((Y : ℝ) - (a : ℝ) / p)
  have s2 := G_scale P0 u0
  rw [e1] at s1 s2
  rw [show p * ((Y : ℝ) - (a : ℝ) / p) = (e : ℝ) - 0 by grind] at s1
  have d := kn_DG_zero_le ht e
  rw [s1, s2] at d
  have g := G_pos u0
  apply Noise.le_of_mul_le (Noise.mul_pos' P0 g)
  generalize G (t / (p * p)) = γ at *
  generalize rho (t / (p * p)) ((Y : ℝ) - (a : ℝ) / p) = ρ at *
  have gn : γ ≠ 0 := by grind
  have e2 : p * γ * (ρ * (p⁻¹ * γ⁻¹)) = ρ := by grind
  rw [e2]; grind

theorem dl_prodTo_inv (n : Nat) (f : Nat → ℝ) : prodTo n (fun i => (f i)⁻¹) = (prodTo n f)⁻¹ := by
  induction n with
  | zero => rw [prodTo_zero, prodTo_zero, Field.inv_one]
  | succ n ih => rw [prodTo_succ, prodTo_succ, ih, Field.inv_mul]

theorem dl_view_le (A : E2E.Mat) {f : Nat} (h1 : 1 ≤ f) (h2 : f ≤ 63) (X : Nat → Int) {ε : ℝ}
    (hS : Smooth 2816 1536 (fun n => tE f n / ((𝐏ₙ : ℝ) * (𝐏ₙ : ℝ))) (phi A) ε) (z : (Nat → Int) × (Nat → Int)) :
    pm ((E2E.eLaw f).map (E2E.liftView A X)) z
      ≤ ofRat FE * (1 + ε) * (((𝐏ₙ : ℝ)⁻¹) ^ 2816 * ((𝐪ₙ : ℝ)⁻¹) ^ 1536) := by
  have P0 : (0 : ℝ) < (𝐏ₙ : ℝ) := Noise.cast_pos (by decide)
  have Q0 : (0 : ℝ) < (𝐪ₙ : ℝ) := Noise.cast_pos (by decide)
  have F0' : (0 : ℝ) ≤ ofRat FE := Real.ofRat_le.2 (by decide +kernel)
  have ht : ∀ n, n < 2816 → 0 < tE f n / ((𝐏ₙ : ℝ) * (𝐏ₙ : ℝ)) := fun n _ => kn_div_pos (tE_pos f n) (Noise.mul_pos' P0 P0)
  have g := GV_pos ht
  let c : Nat → ℝ := fun n => ((𝐪 * ((E2E.lam n * X n) % 𝐏) + z.1 n : Int) : ℝ) / (𝐏ₙ : ℝ)
  have K0 : 0 ≤ ofRat FE * (((𝐏ₙ : ℝ)⁻¹) ^ 2816 * (GV 2816 fun n => tE f n / ((𝐏ₙ : ℝ) * (𝐏ₙ : ℝ)))⁻¹) :=
    Noise.mul_nonneg' F0' (Noise.mul_nonneg' (pow_nonneg' (Noise.inv_nonneg' (Std.le_of_lt P0)) _)
      (Noise.inv_nonneg' (Std.le_of_lt g)))
  have ex : ∀ e, E2E.liftView A X e = z → ∀ n, n < 2816 →
      𝐏 * liftY X e n = 𝐪 * ((E2E.lam n * X n) % 𝐏) + z.1 n + e n := by
    intro e he n hn
    have a := Lift.lifted_exact (E2E.lam n) (X n) (e n)
    have b : z.1 n = Lift.residue (E2E.lam n) (X n) (e n) := by rw [← he]; exact if_pos hn
    unfold liftY
    rw [cut_lt _ hn, a, b]; omega
  have M := ((mass_hasSum ht c (fun y => phi A y = toFq z.2)).ub.inj (T := fun e => Supp 2816 e ∧ E2E.liftView A X e = z)
    (liftY X) (fun e he => ⟨supp_cut _ _, by rw [phi_liftY, he.2]⟩)
    (fun e e' he he' h => he.1.ext he'.1 (fun n hn => by
      have a := ex e he.2 n hn
      have b := ex e' he'.2 n hn
      rw [h] at a; omega))).mul_left K0
  have S1 : SumLe (fun e => Supp 2816 e ∧ E2E.liftView A X e = z) (pm (E2E.eLaw f)) _ :=
    M.mono (fun _ h => h) (fun e he => by
      refine Std.le_trans (eLaw_le h1 h2 e) ?_
      rw [Semiring.mul_assoc]
      apply Noise.mul_le_left F0'
      refine Std.le_trans (prodTo_le (fun n _ => Std.le_of_lt (DG_pos (tE_pos f n) 0 _))
        (fun n hn => dl_coeff_le (tE_pos f n) (e n) (liftY X e n) _ (ex e he.2 n hn))) (Std.le_of_eq ?_)
      rw [prodTo_mul, prodTo_mul, prodTo_const, dl_prodTo_inv, CommSemiring.mul_comm]
      rfl)
  have S2 := (pm_map (E2E.eLaw f) (E2E.liftView A X) z).least _ (S1.of_supp (fun e he => by
    by_cases hs : (E2E.eLaw f).Supp e
    · exact Or.inl ⟨(eLaw_supp h1 h2 hs).1, he⟩
    · right; rw [pm_eq_zero hs]; exact Std.le_refl _))
  refine Std.le_trans S2 ?_
  have sm := (hS (toFq z.2) (fun m hm => if_neg (by omega)) c).2
  have qi := Noise.pow_mul_inv_pow (a := (𝐪ₙ : ℝ)) (by grind) 1536
  have gi := Field.mul_inv_cancel (a := GV 2816 fun n => tE f n / ((𝐏ₙ : ℝ) * (𝐏ₙ : ℝ))) (by grind)
  have q0 : 0 ≤ ((𝐪ₙ : ℝ)⁻¹) ^ 1536 := pow_nonneg' (Noise.inv_nonneg' (Std.le_of_lt Q0)) _
  have k := Noise.mul_le_left (Noise.mul_nonneg' K0 q0) sm
  generalize mass 2816 (fun n => tE f n / ((𝐏ₙ : ℝ) * (𝐏ₙ : ℝ))) c (fun y => phi A y = toFq z.2) = μ at *
  generalize (GV 2816 fun n => tE f n / ((𝐏ₙ : ℝ) * (𝐏ₙ : ℝ)))⁻¹ = γi at *
  generalize (GV 2816 fun n => tE f n / ((𝐏ₙ : ℝ) * (𝐏ₙ : ℝ))) = γ at *
  generalize ((𝐪ₙ : ℝ)⁻¹) ^ 1536 = qI at *
  generalize (𝐪ₙ : ℝ) ^ 1536 = qq at *
  generalize ((𝐏ₙ : ℝ)⁻¹) ^ 2816 = pI at *
  generalize ofRat FE = F at *
  have e1 : F * (pI * γi) * qI * (qq * μ) = F * (pI * γi) * μ * (qq * qI) := by grind
  have e2 : F * (pI * γi) * qI * (γ * (1 + ε)) = F * (1 + ε) * (pI * qI) * (γ * γi) := by grind
  rwa [e1, e2, qi, gi, Semiring.mul_one, Semiring.mul_one] at k

/-- specs/moulin-signing.md, section 2, condition 5, read on the whole dither, with the residues of Lift shown (section 8
there): for all matrices but a share 2^−1282, for every f and every share X, the residues and w = Āȳ under the real dithers
of f + 1 rounders have at most 1 + 2^−81.5 times the chance of uniform values.  Left out: that A is uniform (ExpandA) and
the streams behind the draws. -/
theorem smoothing : E2E.Smoothing (1 / 2 ^ 1282) F0 badMat := by
  refine ⟨badMat_share, fun A hA f h1 h2 X => dom_of_pm (fun z => ?_)⟩
  have F0' : (0 : ℝ) ≤ ofRat F0 := Real.ofRat_le.2 (by decide +kernel)
  by_cases hz : ∃ e, E2E.liftView A X e = z
  · have hS : Smooth 2816 1536 (tv ((11432 * 11432 : Nat) : ℝ) ((1809 * 1809 : Nat) : ℝ)) (phi A)
        (((2 ^ 1000 : Nat) : ℝ)⁻¹) := by
      unfold badMat at hA
      exact Classical.byContradiction (@_root_.of_decide_eq_false _ (_) hA)
    have hW := hS.widen (t' := fun n => tE f n / ((𝐏ₙ : ℝ) * (𝐏ₙ : ℝ)))
      (fun i _ => by unfold tv; split <;> exact Noise.cast_pos (by decide)) (fun i _ => dl_widths_le h1 h2 i)
    obtain ⟨e, rfl⟩ := hz
    have a := dl_view_le A h1 h2 X hW (E2E.liftView A X e)
    have b := dl_flat_ge (E2E.liftView A X e).1 (E2E.liftView A X e).2
      (fun n hn => by unfold E2E.liftView; simp only [if_pos hn]; exact Lift.residue_bound _ _ _)
      (fun n hn => if_neg (by omega))
      (fun m hm => by unfold E2E.liftView; simp only [if_pos hm]; exact Assemble.coef_range _ _)
      (fun m hm => if_neg (by omega))
    have c : ofRat FE * (1 + ((2 ^ 1000 : Nat) : ℝ)⁻¹) ≤ ofRat F0 := by
      rw [← dl_ofRat_inv_pow, ← Real.ofRat_one, ← Real.ofRat_add, ← Real.ofRat_mul]
      exact Real.ofRat_le.2 (by decide +kernel)
    have u0 : (0 : ℝ) ≤ ((𝐏ₙ : ℝ)⁻¹) ^ 2816 * ((𝐪ₙ : ℝ)⁻¹) ^ 1536 :=
      Noise.mul_nonneg' (pow_nonneg' (Noise.inv_nonneg' (Noise.cast_nonneg _)) _)
        (pow_nonneg' (Noise.inv_nonneg' (Noise.cast_nonneg _)) _)
    exact Std.le_trans a (Std.le_trans (Noise.mul_le_right u0 c) (Noise.mul_le_left F0' b))
  · rw [(pm_map (E2E.eLaw f) (E2E.liftView A X) z).unique (hasSum_empty (fun e he => hz ⟨e, he⟩))]
    exact Noise.mul_nonneg' F0' (pm_nonneg _ _)

theorem dl_mass_draws {α : Type} {d : Dist α} (h : d.mass = 1) (a : α) (n : Nat) : (E2E.draws d a n).mass = 1 :=
  Skel.prodF_mass _ (fun _ => h) _

theorem dl_mass_unif {n : Nat} (h : 0 < n) : (E2E.unifNat n).mass = 1 :=
  Dist.mass_unif (fun e => by have := congrArg List.length e; rw [List.length_range] at this; exact Nat.ne_of_gt h this)

end Sm
