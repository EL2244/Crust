import Model.Smooth.Laws
set_option linter.unusedSectionVars false
namespace Sm
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo tsum th G eps exp rho DG pm

open Skel (Dist Close RenyiLe)
open Sig.Real (ofRat)

/-- The key-free laws of s_1 − wm and of ⟨cw_j, s_1⟩ + wb_j: independent rational discrete Gaussians of width σ_W. -/
def simW : Dist (Nat → Int) := E2E.draws (ratGauss (1 / (2 * tWq)) (2 ^ 41)) 0 1280
def simB : Dist (Nat → Int) := E2E.draws (ratGauss (1 / (2 * tWq)) (2 ^ 41)) 0 21

theorem dl_prodTo_pow {R : Type} [CommRing R] (n : Nat) (f : Nat → R) (m : Nat) :
    prodTo n f ^ m = prodTo n (fun i => f i ^ m) := by
  induction n with
  | zero => rw [prodTo_zero, prodTo_zero, Semiring.one_pow]
  | succ n ih => rw [prodTo_succ, prodTo_succ, CommSemiring.mul_pow, ih]

theorem dl_prodTo_div (n : Nat) (f g : Nat → ℝ) : prodTo n f / prodTo n g = prodTo n (fun i => f i / g i) := by
  induction n with
  | zero => rw [prodTo_zero, prodTo_zero, prodTo_zero]; grind
  | succ n ih =>
    rw [prodTo_succ, prodTo_succ, prodTo_succ, ← ih]
    simp only [Field.div_eq_mul_inv, Field.inv_mul]
    generalize (prodTo n g)⁻¹ = a
    generalize (g n)⁻¹ = b
    grind

theorem dl_pm_map_coord (d : Dist Int) (n : Nat) (g ginv : Nat → Int → Int) (hg : ∀ i w, ginv i (g i w) = w)
    (y : Nat → Int) :
    pm ((E2E.draws d 0 n).map fun w i => if i < n then g i (w i) else 0) y ≤ prodTo n (fun i => pm d (ginv i (y i))) := by
  have e : prodTo n (fun i => pm d (ginv i (y i))) = pm (E2E.draws d 0 n) (cut n fun i => ginv i (y i)) := by
    unfold E2E.draws
    rw [pm_prodF _ _ _ (supp_cut n _)]
    exact prodTo_congr (fun i hi => by rw [cut_lt _ hi])
  rw [e]
  refine (pm_map _ _ y).least _ ((hasSum_single (f := pm (E2E.draws d 0 n)) _ (pm_nonneg _ _)).ub.of_supp (fun w hw => ?_))
  by_cases hs : Supp n w
  · left
    refine hs.ext (supp_cut n _) (fun i hi => ?_)
    have := congrFun hw i
    simp only [if_pos hi] at this
    rw [cut_lt _ hi, ← this, hg]
  · right
    unfold E2E.draws
    rw [pm_prodF_zero _ _ _ hs]; exact Std.le_refl _

theorem dl_supp_map_coord {d : Dist Int} {n : Nat} {g ginv : Nat → Int → Int} (hg : ∀ i w, ginv i (g i w) = w)
    {y : Nat → Int} (h : ((E2E.draws d 0 n).map fun w i => if i < n then g i (w i) else 0).Supp y) :
    Supp n y ∧ ∀ i, i < n → d.Supp (ginv i (y i)) := by
  refine ⟨?_, fun i hi => ?_⟩
  · obtain ⟨w, _, rfl⟩ := Dist.supp_map h
    intro i hi
    exact if_neg (by omega)
  · apply Classical.byContradiction; intro hn
    have a := pm_pos h
    have b := dl_pm_map_coord d n g ginv hg y
    rw [prodTo_eq_zero (f := fun i => pm d (ginv i (y i))) hi (pm_eq_zero hn)] at b
    grind

def xW : Rat := 1 / (2 * tWq)
def cW (n m : Nat) : Rat := (n : Rat) * (2 / (3 * 2 ^ 99) + xW * xW + (m : Rat) * (m : Rat) * xW)

theorem dl_xW_facts : 0 < xW ∧ 2 * xW ≤ 1 ∧ 2 * tWq * xW = 1 := by decide +kernel
theorem dl_cW_facts : 9 / 8 * cW 1280 4 ≤ 1 / 2 ^ 60 ∧ 9 / 8 * cW 21 655360 ≤ 1 / 2 ^ 31 := by decide +kernel

theorem dl_tW_x : 2 * tW * ofRat xW = 1 := by
  have := congrArg ofRat dl_xW_facts.2.2
  rwa [Real.ofRat_mul, Real.ofRat_mul] at this

theorem dl_exp_small {y : ℝ} (h0 : 0 ≤ y) (h1 : 9 * y ≤ 1) : exp y ≤ 1 + 9 / 8 * y := by
  have u := isExp.up y
  have a := Noise.mul_nonneg' h0 (show 0 ≤ 1 - 9 * y by grind)
  apply Noise.le_of_mul_le (c := 1 - y) (by grind)
  grind

theorem dl_pow_le_exp {x : ℝ} (h0 : 0 ≤ x) (n : Nat) : (1 + x) ^ n ≤ exp ((n : ℝ) * x) := by
  rw [exp_nat_mul]; exact pow_le_pow_left' (by grind) (add_one_le_exp x) n

theorem dl_coord_bound (b m : Nat) (a : Int) (ha : a.natAbs ≤ m) :
    ofRat FW ^ (b + 1) * ofRat (1 + xW * xW) ^ b * exp (((b : ℝ) + 1) * b * ((a : ℝ) * a) / (2 * tW))
      ≤ exp (((b : ℝ) + 1) * ((b : ℝ) + 1) * ofRat (2 / (3 * 2 ^ 99) + xW * xW + (m : Rat) * (m : Rat) * xW)) := by
  have X0 : (0 : ℝ) < ofRat xW := Real.ofRat_lt.2 dl_xW_facts.1
  have d0 : (0 : ℝ) ≤ ofRat (2 / (3 * 2 ^ 99)) := Real.ofRat_le.2 (by decide +kernel)
  have e1 : ofRat FW = 1 + ofRat (2 / (3 * 2 ^ 99)) := by unfold FW; rw [Real.ofRat_add]; rfl
  have e2 : ofRat (1 + xW * xW) = 1 + ofRat xW * ofRat xW := by rw [Real.ofRat_add, Real.ofRat_mul]; rfl
  have e3 : ofRat (2 / (3 * 2 ^ 99) + xW * xW + (m : Rat) * (m : Rat) * xW)
      = ofRat (2 / (3 * 2 ^ 99)) + ofRat xW * ofRat xW + (m : ℝ) * (m : ℝ) * ofRat xW := by
    rw [Real.ofRat_add, Real.ofRat_add, Real.ofRat_mul, Real.ofRat_mul, Real.ofRat_mul]; rfl
  have i : (2 * tW)⁻¹ = ofRat xW := (Field.eq_inv_of_mul_eq_one (by rw [CommSemiring.mul_comm]; exact dl_tW_x)).symm
  have am : (a : ℝ) * a ≤ (m : ℝ) * (m : ℝ) := by
    rw [← Ring.intCast_mul, ← Int.natAbs_mul_self, Ring.intCast_natCast, ← Noise.cast_mul]
    exact Noise.cast_le (Nat.mul_le_mul ha ha)
  have a0 : 0 ≤ (a : ℝ) * a := by have := OrderedRing.sq_nonneg (a := (a : ℝ)); grind
  have b0 : (0 : ℝ) ≤ (b : ℝ) := Noise.cast_nonneg b
  rw [e1, e2, e3, Field.div_eq_mul_inv _ (2 * tW), i]
  generalize ofRat (2 / (3 * 2 ^ 99)) = δ at *
  generalize ofRat xW = X at *
  have XX := Noise.mul_pos' X0 X0
  have p1 := dl_pow_le_exp d0 (b + 1)
  have p2 := dl_pow_le_exp (Std.le_of_lt XX) b
  rw [Noise.cast_add, Noise.cast_one] at p1
  have p3 := Noise.mul_le_mul4 (pow_nonneg' (by grind) _) p1 (pow_nonneg' (by grind) _) p2
  have p4 := Noise.mul_le_right (c := exp (((b : ℝ) + 1) * b * ((a : ℝ) * a) * X)) (Std.le_of_lt (exp_pos _)) p3
  rw [← exp_add, ← exp_add] at p4
  refine Std.le_trans p4 (exp_le_exp ?_)
  generalize (a : ℝ) * a = A at *
  generalize (m : ℝ) * (m : ℝ) = M at *
  generalize (b : ℝ) = B at *
  have q1 := Noise.mul_nonneg' (Noise.mul_nonneg' (show 0 ≤ B + 1 by grind) b0) d0
  have q2 := Noise.mul_nonneg' (show 0 ≤ B * B + B + 1 by have := Noise.mul_nonneg' b0 b0; grind) (Std.le_of_lt XX)
  have q3 := Noise.mul_nonneg' (Noise.mul_nonneg' (Noise.mul_nonneg' (show 0 ≤ B + 1 by grind) b0)
    (show 0 ≤ M - A by grind)) (Std.le_of_lt X0)
  have q4 := Noise.mul_nonneg' (Noise.mul_nonneg' (show 0 ≤ B + 1 by grind) (show 0 ≤ M by grind)) (Std.le_of_lt X0)
  grind

theorem renyi_masks (b n m : Nat) (P : Dist (Nat → Int)) (a : Nat → Int) (ha : ∀ i, i < n → (a i).natAbs ≤ m)
    (hm : m ≤ 2 ^ 20) (hs : ∀ y, P.Supp y → Supp n y ∧ ∀ i, i < n → (y i - a i).natAbs ≤ 1702482805115)
    (hp : ∀ y, pm P y ≤ prodTo n (fun i => ofRat FW * DG tW 0 (y i - a i))) {R : Rat}
    (hR : exp (((b : ℝ) + 1) * ((b : ℝ) + 1) * ofRat (cW n m)) ≤ ofRat R) :
    RenyiLe b P (E2E.draws (ratGauss xW (2 ^ 41)) 0 n) R := by
  have t0 := tW_pos
  have c0 : (0 : ℝ) < ofRat (1 + xW * xW) := Real.ofRat_lt.2 (by have := Rat.mul_pos dl_xW_facts.1 dl_xW_facts.1; grind)
  have F0 : (0 : ℝ) ≤ ofRat FW := Real.ofRat_le.2 (by decide +kernel)
  refine renyi_of_pm (q := fun y => prodTo n (fun i => DG tW 0 (y i) / ofRat (1 + xW * xW))) hp (fun y hy => ?_) ?_
  · obtain ⟨s1, s2⟩ := hs y hy
    refine ⟨prodTo_pos (fun i _ => kn_div_pos (DG_pos t0 0 _) c0), ?_⟩
    unfold E2E.draws
    rw [pm_prodF _ _ _ s1]
    refine prodTo_le (fun i _ => Std.le_of_lt (kn_div_pos (DG_pos t0 0 _) c0)) (fun i hi => ?_)
    have h1 := DG_le_ratGauss dl_xW_facts.1 dl_xW_facts.2.1 dl_tW_x (2 ^ 41) (k := y i)
      (by have := s2 i hi; have := ha i hi; omega)
    have h2 := kn_div_le (a := DG tW 0 (y i)) (c := pm (ratGauss xW (2 ^ 41)) (y i)) (d := 1) c0 (by grind) (by grind)
    rwa [show pm (ratGauss xW (2 ^ 41)) (y i) / 1 = pm (ratGauss xW (2 ^ 41)) (y i) by grind] at h2
  · have C0 : (0 : ℝ) ≤ ofRat FW ^ (b + 1) * ofRat (1 + xW * xW) ^ b :=
      Noise.mul_nonneg' (pow_nonneg' F0 _) (pow_nonneg' (Std.le_of_lt c0) _)
    have H := hasSum_prodTo n (S := fun _ => All) (fun i (_ : i < n) => (DG_renyi t0 b (a i)).mul_left C0)
    have B : prodTo n (fun i => ofRat FW ^ (b + 1) * ofRat (1 + xW * xW) ^ b
        * exp (((b : ℝ) + 1) * b * ((a i : ℝ) * a i) / (2 * tW))) ≤ ofRat R := by
      refine Std.le_trans (prodTo_le (fun i _ => Noise.mul_nonneg' C0 (Std.le_of_lt (exp_pos _)))
        (fun i hi => dl_coord_bound b m (a i) (ha i hi))) ?_
      rw [prodTo_const, ← exp_nat_mul]
      refine Std.le_trans (Std.le_of_eq ?_) hR
      unfold cW
      rw [Real.ofRat_mul, Real.ofRat_natCast]; congr 1; grind
    refine (H.ub.trans B).mono (fun y hy => ⟨(hs y hy).1, fun _ _ => trivial⟩) (fun y _ => Std.le_of_eq ?_)
    rw [dl_prodTo_pow, dl_prodTo_pow, dl_prodTo_div]
    refine prodTo_congr (fun i _ => ?_)
    have d0 := Noise.pow_pos' (DG_pos t0 0 (y i)) b
    have d1 := Noise.pow_pos' c0 b
    have e := Noise.pow_mul_inv_pow (a := ofRat (1 + xW * xW)) (by grind) b
    rw [Field.div_eq_mul_inv (DG tW 0 (y i)), CommSemiring.mul_pow, CommSemiring.mul_pow]
    apply kn_div_eq
    · have := Noise.mul_pos' d0 (Noise.pow_pos' (Noise.inv_pos' c0) b); grind
    · have f := Field.div_mul_cancel (x := DG tW 0 (y i - a i) ^ (b + 1)) (y := DG tW 0 (y i) ^ b) (by grind)
      generalize DG tW 0 (y i - a i) ^ (b + 1) / DG tW 0 (y i) ^ b = u at *
      generalize (ofRat (1 + xW * xW))⁻¹ ^ b = j at *
      generalize ofRat (1 + xW * xW) ^ b = c at *
      generalize ofRat FW ^ (b + 1) = F at *
      generalize DG tW 0 (y i) ^ b = v at *
      rw [← f]
      have : F * c * u * (v * j) = F * (u * v) * (c * j) := by grind
      rw [this, e, Semiring.mul_one]

theorem dl_exp_budget (b n m k : Nat) (hb : b ≤ 1024) (hk : 31 ≤ k) (h : 9 / 8 * cW n m ≤ 1 / 2 ^ k) :
    exp (((b : ℝ) + 1) * ((b : ℝ) + 1) * ofRat (cW n m)) ≤ ofRat (1 + ((b + 1) * (b + 1) : Nat) / 2 ^ k) := by
  have c0 : 0 ≤ cW n m := by
    have x := dl_xW_facts.1
    have a : (0 : Rat) ≤ 2 / (3 * 2 ^ 99) := by decide +kernel
    have b := Rat.mul_pos x x
    have c := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := m)) (Rat.natCast_nonneg (a := m))) (Rat.le_of_lt x)
    exact Rat.mul_nonneg Rat.natCast_nonneg (by grind)
  have N0 : (0 : Rat) ≤ (((b + 1) * (b + 1) : Nat) : Rat) := Rat.natCast_nonneg
  have N1 : (((b + 1) * (b + 1) : Nat) : Rat) ≤ ((1025 * 1025 : Nat) : Rat) :=
    Rat.natCast_le_natCast.2 (Nat.mul_le_mul (by omega) (by omega))
  have k1 : (1 : Rat) / 2 ^ k ≤ 1 / 2 ^ 31 := by
    have a := Skel.pow_le_pow_right (a := 2) (by decide) hk
    have p1 : (0 : Rat) < 2 ^ 31 := by decide +kernel
    have p2 : (0 : Rat) < 2 ^ k := by grind
    have b := Noise.mul_le_left (c := 1 / 2 ^ k * (1 / 2 ^ 31))
      (Rat.mul_nonneg (Skel.div_nonneg' (by decide) (Rat.le_of_lt p2)) (Skel.div_nonneg' (by decide) (Rat.le_of_lt p1))) a
    have n1 : (2 : Rat) ^ 31 ≠ 0 := by grind
    have n2 : (2 : Rat) ^ k ≠ 0 := by grind
    generalize (2 : Rat) ^ k = u at *
    generalize (2 : Rat) ^ 31 = v at *
    have e1 : 1 / u * (1 / v) * v = 1 / u := by grind
    have e2 : 1 / u * (1 / v) * u = 1 / v := by grind
    rwa [e1, e2] at b
  have y1 : 9 * ((((b + 1) * (b + 1) : Nat) : Rat) * cW n m) ≤ 1 := by
    have a := Skel.mul_le_mul' N1 (Rat.le_trans h k1) N0 (by grind)
    have c : ((1025 * 1025 : Nat) : Rat) * (1 / 2 ^ 31) ≤ 1 / 8 := by decide +kernel
    grind
  have y2 : 1 + 9 / 8 * ((((b + 1) * (b + 1) : Nat) : Rat) * cW n m) ≤ 1 + ((b + 1) * (b + 1) : Nat) / 2 ^ k := by
    have a := Rat.mul_le_mul_of_nonneg_left h N0
    rw [Rat.div_def _ (2 ^ k)]
    rw [Rat.div_def 1 (2 ^ k)] at a
    grind
  have e : ((b : ℝ) + 1) * ((b : ℝ) + 1) * ofRat (cW n m) = ofRat ((((b + 1) * (b + 1) : Nat) : Rat) * cW n m) := by
    rw [Real.ofRat_mul, Real.ofRat_natCast, Noise.cast_mul, Noise.cast_add, Noise.cast_one]
  rw [e]
  have z0 := Real.ofRat_le.2 (Rat.mul_nonneg N0 c0)
  have z1 := Real.ofRat_le.2 y1
  have z2 := Real.ofRat_le.2 y2
  rw [Real.ofRat_mul] at z1
  rw [Real.ofRat_add, Real.ofRat_mul (9 / 8), Real.ofRat_div 9 8] at z2
  exact Std.le_trans (dl_exp_small z0 z1) z2

/-- specs/moulin-signing.md, section 8, step 2, and the rule of section 9 that wide masks follow Chain(13), stay secret and
serve once: for every key in range and all weights, the masked values have power sums of order b + 1 at most
1 + (b + 1)²/2^60 and 1 + (b + 1)²/2^31 against key-free laws.  Left out: how the masks of N parties reduce to one honest
mask, and the streams behind the draws. -/
theorem convert (b : Nat) (hb : b ≤ 1024) :
    E2E.ConvertLemma b 0 0 (1 + ((b + 1) * (b + 1) : Nat) / 2 ^ 60) (1 + ((b + 1) * (b + 1) : Nat) / 2 ^ 31) simW simB := by
  refine ⟨fun s hs => ⟨_, Close.refl _, ?_⟩, fun y hy => ⟨_, Close.refl _, ?_⟩⟩
  · have hg : ∀ (i : Nat) (w : Int), s i - (s i - w) = w := fun i w => by omega
    refine renyi_masks b 1280 4 _ s (fun i hi => by have := hs i hi; omega) (by decide) (fun z hz => ?_) (fun z => ?_)
      (dl_exp_budget b 1280 4 60 hb (by omega) dl_cW_facts.1)
    · have h := dl_supp_map_coord (g := fun i w => s i - w) (ginv := fun i w => s i - w) hg hz
      exact ⟨h.1, fun i hi => by have := wideLaw_supp (h.2 i hi); omega⟩
    · refine Std.le_trans (dl_pm_map_coord E2E.wideLaw 1280 (fun i w => s i - w) (fun i w => s i - w) hg z)
        (prodTo_le (fun _ _ => pm_nonneg _ _) (fun i _ => ?_))
      rw [← kn_DG_neg tW (z i - s i), show -(z i - s i) = s i - z i by omega]
      exact wideLaw_le _
  · have hg : ∀ (i : Nat) (w : Int), y i + w - y i = w := fun i w => by omega
    refine renyi_masks b 21 655360 _ y (fun i hi => by have := hy i hi; omega) (by decide) (fun z hz => ?_) (fun z => ?_)
      (dl_exp_budget b 21 655360 31 hb (by omega) dl_cW_facts.2)
    · have h := dl_supp_map_coord (g := fun i w => y i + w) (ginv := fun i w => w - y i) hg hz
      exact ⟨h.1, fun i hi => wideLaw_supp (h.2 i hi)⟩
    · exact Std.le_trans (dl_pm_map_coord E2E.wideLaw 21 (fun i w => y i + w) (fun i w => w - y i) hg z)
        (prodTo_le (fun _ _ => pm_nonneg _ _) (fun i _ => wideLaw_le _))

end Sm
