import Whiteout.Proof.Base.Rotations
import Whiteout.Proof.Base.Widths
import Whiteout.Proof.General.Simulated
import Whiteout.Statement.Game
/-! # Flat vectors and indexed vectors

The general game indexes coefficients by pairs, and the common library holds them flat. These maps carry products,
rotations and Gaussians across. -/

noncomputable section
namespace Whiteout
open Common Classical Finset Function
open scoped Matrix ENNReal
variable {n : ℕ} {S : Type}
def flat (x : Fin n × Fin 256 → S) : Vec n S := fun c => x (c.divNat, c.modNat)
def unflat (v : Vec n S) : Fin n × Fin 256 → S := fun p => v (finProdFinEquiv p)

@[simp] theorem flat_at (x : Fin n × Fin 256 → S) (p : Fin n × Fin 256) : flat x (finProdFinEquiv p) = x p :=
  congrArg x (finProdFinEquiv.symm_apply_apply p)
@[simp] theorem unflat_flat (x : Fin n × Fin 256 → S) : unflat (flat x) = x := funext (flat_at x)

@[simp] theorem flat_unflat (v : Vec n S) : flat (unflat v) = v :=
  funext fun c => congrArg v (finProdFinEquiv.apply_symm_apply c)

def flatL (n : ℕ) : (Fin n × Fin 256 → Fq) ≃ₗ[Fq] Vec n Fq where
  toFun := flat
  invFun := unflat
  left_inv := unflat_flat
  right_inv := flat_unflat
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp] theorem flatL_apply (x : Fin n × Fin 256 → Fq) : flatL n x = flat x := rfl
@[simp] theorem flatL_symm (x : Vec n Fq) : (flatL n).symm x = unflat x := rfl

theorem ringMul_flat [CommRing S] (a : Fin 256 → S) (x : Fin n × Fin 256 → S) (j : Fin n) (k : Fin 256) :
    ringMul a (flat x) j k = Base.Negacyclic.rmul a (fun e => x (j, e)) k := by
  simp only [ringMul, flat_at, Base.Negacyclic.rmul, Matrix.mulVec, dotProduct, Base.Negacyclic.nega]

theorem scale_flat [CommRing S] (c : Fin 256 → ℤ) (x : Fin n × Fin 256 → S) :
    scale c (flat x) = flat (Base.Ring.bd (fun k => (c k : S)) *ᵥ x) := by
  funext i
  rw [scale, ringMul_flat, flat, Base.Ring.bd_mulVec]
theorem scale_mulV (c : Fin 256 → ℤ) (x : Base.Ring.VV) : scale c (flat x) = flat (Base.Ring.mulV c x) := scale_flat c x
theorem scale_mulG (c : Fin 256 → ℤ) (x : Base.Ring.GG) : scale c (flat x) = flat (Base.Ring.mulG c x) := scale_flat c x
def toPair (x : Base.Ring.Ix → ℤ) : Pair := (flat fun p => x (.inl p), flat fun p => x (.inr p))
def ofPair (s : Pair) : Base.Ring.Ix → ℤ := Sum.elim (unflat s.1) (unflat s.2)
@[simp] theorem toPair_ofPair (s : Pair) : toPair (ofPair s) = s := Prod.ext (flat_unflat s.1) (flat_unflat s.2)

@[simp] theorem ofPair_toPair (x : Base.Ring.Ix → ℤ) : ofPair (toPair x) = x := by
  funext i; rcases i with p | p <;> simp [ofPair, toPair]
theorem modq_toPair (x : Base.Ring.Ix → ℤ) : modq (toPair x).1 = flat (Base.Ring.prOf x) := rfl

theorem app_flat (A : Mat) (x : Base.Ring.VV) : A.app (flat x) = flat fun p : Fin 6 × Fin 256 =>
    ∑ j, Base.Negacyclic.rmul (A p.1 j) (fun e => x (j, e)) p.2 := by
  funext c; simp only [Mat.app, ringMul_flat, flat]

theorem image_toPair (A : Mat) (x : Base.Ring.Ix → ℤ) : image A (toPair x) = flat (Base.Ring.AbarOf A x) := by
  rw [Common.image, modq_toPair, app_flat]
  funext c
  change _ = (Smoothing.barA A *ᵥ Smoothing.red x) (c.divNat, c.modNat)
  refine .trans ?_ (congrFun (Matrix.fromCols_mulVec (fun (p : Fin 6 × Fin 256) (l : Fin 5 × Fin 256) =>
    (Base.Negacyclic.nega (A p.1 l.1) p.2 l.2 : Fq)) 1 (Smoothing.red x)) (c.divNat, c.modNat)).symm
  rw [Matrix.one_mulVec]
  simp only [Pi.add_apply, flat, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Base.Negacyclic.rmul]
  rfl

/-- A rotation as a sign and a shift. -/
def signed (g : ZMod 512) : Bool × Fin 256 := (decide (256 ≤ g.val), ⟨g.val % 256, Nat.mod_lt _ (by norm_num)⟩)

theorem mono_signed (g : ZMod 512) :
    (fun k : Fin 256 => if g.val = k then (1 : ℤ) else if g.val = k + 256 then -1 else 0) = Base.Ring.mono (signed g) := by
  funext k
  have hg : g.val < 512 := ZMod.val_lt g
  have hk := k.2
  simp only [Base.Ring.mono, signed, Pi.single_apply, Fin.ext_iff, decide_eq_true_eq]
  split_ifs <;> omega

theorem rot_flatG (g : ZMod 512) (x : Base.Ring.GG) : rot g (flat x) = flat (Base.Ring.rotG (signed g) x) := by
  rw [rot, mono_signed, scale_mulG, Base.Ring.rotG_apply]

set_option linter.constructorNameAsVariable false in
theorem isChallenge_of {c : Fin 256 → ℤ} (h : c ∈ Ball) : Base.Rounding.IsChallenge c := by
  rw [Ball, mem_filter, Fintype.mem_piFinset] at h
  refine ⟨fun k => ?_, by convert h.2; rfl⟩
  have := h.1 k
  rwa [mem_insert, mem_insert, mem_singleton] at this

theorem each_apply {β : Type} : ∀ (m : ℕ) (p : Fin m → PMF β) (v : Fin m → β), each m p v = ∏ i, p i (v i)
  | 0, p, v => by
    rw [each, Fin.prod_univ_zero]
    exact (PMF.pure_apply _ _).trans (if_pos (Subsingleton.elim _ _))
  | m + 1, p, v => by
    rw [each, Fin.prod_univ_succ, ← each_apply m (fun i => p i.succ) fun i => v i.succ]
    change ((p 0).bind fun a => (each m fun i => p i.succ).bind fun u => PMF.pure (Fin.cons a u)) v = _
    rw [PMF.bind_apply, tsum_eq_single (v 0)]
    · rw [PMF.bind_apply, tsum_eq_single fun i => v i.succ]
      · rw [PMF.pure_apply, if_pos (show v = Fin.cons (v 0) fun i => v i.succ from (Fin.cons_self_tail v).symm), mul_one]
      · intro u hu
        rw [PMF.pure_apply, if_neg, mul_zero]
        exact fun e => hu (funext fun i => (congrFun e i.succ).symm)
    · intro a ha
      rw [PMF.bind_apply, ENNReal.tsum_eq_zero.2, mul_zero]
      intro u
      rw [PMF.pure_apply, if_neg, mul_zero]
      rintro rfl; exact ha rfl

theorem prod_flat {n : ℕ} (g : ℤ → ℝ≥0∞) (v : Vec n ℤ) : ∏ p, g (unflat v p) = ∏ c, g (v c) :=
  Fintype.prod_equiv finProdFinEquiv _ _ fun _ => rfl

theorem gauss_apply {s : ℝ} (hs : 0 < s) (j : ℤ) : gauss s 0 j = ENNReal.ofReal (AdaptiveHints.Proof.dpm s 0 j) := by
  have hsum := AdaptiveHints.Proof.summable_rho hs 0
  have hpos := AdaptiveHints.Proof.theta_pos hs 0
  have e : (∑' x : ℤ, ENNReal.ofReal (Real.exp (-((x : ℝ) - 0) ^ 2 / (2 * s ^ 2)))) =
      ENNReal.ofReal (AdaptiveHints.Proof.theta s 0) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hsum).symm
  unfold gauss
  rw [dif_pos ⟨by rw [e]; simpa using hpos, by rw [e]; exact ENNReal.ofReal_ne_top⟩, PMF.normalize_apply, e,
    AdaptiveHints.Proof.dpm, ENNReal.ofReal_div_of_pos hpos, div_eq_mul_inv]
  rfl

theorem gauss₂_eq {s1 s2 : ℝ} (h1 : 0 < s1) (h2 : 0 < s2) : gauss₂ s1 s2 = (Base.Ring.Dpmf s1 s2 h1 h2).map toPair := by
  ext s
  have hl : gauss₂ s1 s2 s = each _ (fun _ => gauss s1) s.1 * each _ (fun _ => gauss s2) s.2 := by
    change ((each _ fun _ => gauss s1).bind fun a => (each _ fun _ => gauss s2).bind fun u => PMF.pure (a, u)) s = _
    rw [PMF.bind_apply, tsum_eq_single s.1]
    · rw [PMF.bind_apply, tsum_eq_single s.2]
      · rw [PMF.pure_apply, if_pos rfl, mul_one]
      · intro u hu
        rw [PMF.pure_apply, if_neg, mul_zero]
        exact fun e => hu (congrArg Prod.snd e).symm
    · intro a ha
      rw [PMF.bind_apply, ENNReal.tsum_eq_zero.2, mul_zero]
      intro u
      rw [PMF.pure_apply, if_neg, mul_zero]
      rintro rfl; exact ha rfl
  rw [hl, PMF.map_apply, tsum_eq_single (ofPair s), if_pos (toPair_ofPair s).symm]
  · unfold Base.Ring.Dpmf
    rw [MeasureTheory.Measure.toPMF_apply, AdaptiveHints.Proof.D_singleton,
      ENNReal.ofReal_prod_of_nonneg fun i _ => AdaptiveHints.Proof.dpm_nonneg _ _ _, Fintype.prod_sum_type, each_apply, each_apply]
    rw [← prod_flat (gauss s1 0) s.1, ← prod_flat (gauss s2 0) s.2]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun p _ => gauss_apply h1 _)
      (Finset.prod_congr rfl fun p _ => gauss_apply h2 _)
  · intro x hx
    exact if_neg fun e => hx (by rw [e, ofPair_toPair])

end Whiteout
end
