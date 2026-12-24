import LowerBounds.Aggregate.Sharp.Proof.Grid
import LowerBounds.Aggregate.Proof.Good
/-! # The pass rate from the joint view of an attempt

All that an attempt reads of `y` and `A y` is near what it would read of `y` and a uniform `w`. For a uniform `w` in the box the
hints are independent, so more than 55 of them have chance at most `0.341 V`, where `V` is the load of the challenge. -/
noncomputable section
namespace LowerBounds.Aggregate.Sharp
open Classical Function Finset Common Common.Regularity LowerBounds.Aggregate.MLDSA
open scoped BigOperators
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 7000

theorem Pr_indep {X Y : Type} [Fintype X] [Fintype Y] (P : X → Prop) (Q : Y → Prop) :
    (Pr fun p : X × Y => P p.1 ∧ Q p.2) = Pr P * Pr Q := by
  rw [Pr_prod, Pr_eq_Ex P, ← Ex_mul_const]
  congr 1; funext x
  by_cases h : P x <;> simp [h, Pr_false]

variable (k : Key) (ct : Seed) (x : W1)

/-- For a uniform `w`, the test on low bits passes in the cells `x` with at most 55 hints. -/
theorem few_hints : (523383 / q : ℝ) ^ 1536 * (1 - 0.341 * load k.t (k.ball ct)) ≤
    Pr fun w : Vec 6 Fq => (∀ i, w i ∈ lowSet k ct x i) ∧ (count fun i => w i ∈ hintSet k ct x i) < 56 := by
  let p : Fin (6 * 256) → ℝ := fun i => |(ct0 k.t (k.ball ct) i : ℝ)| / 523383
  have p0 : ∀ i, 0 ≤ p i := fun i => div_nonneg (abs_nonneg _) (by norm_num)
  have p1 : ∀ i, p i ≤ 0.3835 := fun i => by
    have : |(ct0 k.t (k.ball ct) i : ℝ)| ≤ 200704 := by exact_mod_cast abs_scale_low (k.ball ct) k.t i
    exact (div_le_div_of_nonneg_right this (by norm_num)).trans (by norm_num)
  have h := count_below (lowSet k ct x) (hintSet k ct x) (fun i => p i + 0.7 * p i ^ 2)
    (fun i s hs => mem_marked.2 ⟨(mem_marked.1 hs).1, by rw [(mem_marked.1 hs).2]; simp⟩)
    (fun i => add_nonneg (p0 i) (mul_nonneg (by norm_num) (sq_nonneg _))) (fun i => by
      have a : (#(hintSet k ct x i) : ℝ) ≤ |(ct0 k.t (k.ball ct) i : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast card_hintSet k ct x i
      rw [card_lowSet, Nat.cast_ofNat]
      exact a.trans (((div_mul_cancel₀ _ (by norm_num)).symm.trans_le
        (mul_le_mul_of_nonneg_right (bit_le (p0 i) (p1 i)) (by norm_num))))) 56
  have v : ∑ i, p i ^ 2 = load k.t (k.ball ct) := by simp only [p, load, div_pow, sq_abs]
  have v0 := load_nonneg k.t (k.ball ct)
  have cs : ∑ i, p i ≤ √(1536 * load k.t (k.ball ct)) := Real.le_sqrt_of_sq_le (by
    have := sq_sum_le_card_mul_sum_sq (s := univ) (f := p)
    rwa [v, card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat,
      show (6 : ℝ) * 256 = 1536 by norm_num] at this)
  have t := tail (Real.sqrt_nonneg (1536 * load k.t (k.ball ct)))
  rw [Real.sq_sqrt (mul_nonneg (by norm_num) v0), mul_div_cancel_left₀ _ (by norm_num)] at t
  simp only [card_lowSet, Nat.cast_ofNat, ZMod.card] at h
  rw [← pow_eq_prod, sum_add_distrib, ← mul_sum, v] at h
  refine le_trans (mul_le_mul_of_nonneg_left (t.trans (below_anti 56 ?_ (add_le_add_left cs _))) ?_) h
  · exact add_nonneg (sum_nonneg fun i _ => p0 i) (mul_nonneg (by norm_num) v0)
  · exact pow_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _)) _

theorem Pr_zSet : (Pr fun y : Nonce => ∀ i, y.val i ∈ zSet k ct i) = (1048183 / 1048576) ^ 1280 := by
  rw [Pr_image MLDSA.val_injective (Fintype.piFinset (zSet k ct)) _ (fun y => by rw [Fintype.mem_piFinset]) fun v hv => by
    rw [Fintype.mem_piFinset] at hv; exact val_onto fun i => (mem_marked.1 (hv i)).1, Fintype.card_piFinset, Fintype.card_fun]
  simp only [card_zSet, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, div_pow]

theorem expect_image {Y V : Type} [Fintype Y] {val : Y → V} (hinj : Injective val) (S : Finset V) (h : ∀ y, val y ∈ S)
    (honto : ∀ v ∈ S, ∃ y, val y = v) (F : V → ℝ) : 𝔼 v ∈ S, F v = Ex fun y => F (val y) := by
  rw [Ex, ← Fintype.expect_eq_sum_div_card]
  exact (expect_bij (fun y _ => val y) (fun y _ => h y) (fun _ _ => rfl) (fun _ _ _ _ e => hinj e) fun v hv => by
    obtain ⟨y, e⟩ := honto v hv; exact ⟨y, mem_univ _, e⟩).symm

theorem expect_nonce (F : Vec 5 Fq → ℝ) : 𝔼 y ∈ Fintype.piFinset fun _ => range20, F y = Ex fun y : Nonce => F y.val :=
  expect_image MLDSA.val_injective _ (fun y => by rw [Fintype.mem_piFinset]; exact val_mem y)
    (fun v hv => by rw [Fintype.mem_piFinset] at hv; exact val_onto hv) F

/-- The marks of an attempt pass all tests. -/
def Marks (v : W1 × Vec 5 Bool × Vec 6 (Option Bool)) : Prop :=
  (∀ i, v.2.1 i = true) ∧ (∀ i, v.2.2 i ≠ none) ∧ (count fun i => v.2.2 i = some true) < 56

/-- The marks on `y` and on `w`, for the challenge that the cells `a` give. -/
def onY (h : W1 → Seed) (a : W1) : Vec 5 (Fq → Bool) := fun i => zMark (e1 k (h a) i)
def onW (h : W1 → Seed) (a : W1) : Vec 6 (Fq → Option Bool) := fun i => lowMark (e2 k (h a) i) (e3 k (h a) i)

theorem marks_iff (h : W1 → Seed) (y : Nonce) (w : Vec 6 Fq) {x : W1} (hx : (fun i => hi (w i)) = x) :
    Marks (view hi (onY k h) (onW k h) y.val w) ↔ (∀ i, y.val i ∈ zSet k (h x) i) ∧ (∀ i, w i ∈ lowSet k (h x) x i) ∧
      (count fun i => w i ∈ hintSet k (h x) x i) < 56 := by
  subst hx
  simp only [Marks, view, onY, onW, zSet, lowSet, hintSet, mem_marked, mem_cell', val_mem, true_and]

/-- The rate, against the rate for a uniform `w`. -/
theorem rate_ge_sum (h : W1 → Seed) :
    ∑ x, boxShare * (1 - 0.341 * load k.t (k.ball (h x))) - fine k.A / 2 ≤ signer.rate k h := by
  have P := (abs_le.1 (Main.pieces _ _ _ k.A range20 hi (onY k h) (onW k h) psiY psiF (fun v => if Marks v then 1 else 0)
    (card_pos.1 (by rw [card_span _ (by norm_num [q])]; norm_num)) (fun a i => z_envelope Main.envY (small1 k _ i))
    (fun a i => low_envelope (a := a i) Main.envF (fun s => by simp) (small2 k _ i) (small3 k _ i))
    fun v => by split_ifs <;> norm_num)).1
  rw [expect_nonce, expect_nonce] at P
  have real : (Ex fun y : Nonce => if Marks (view hi (onY k h) (onW k h) y.val (k.A.app y.val)) then (1 : ℝ) else 0) ≤
      signer.rate k h := by
    rw [← Pr_eq_Ex]
    refine Pr_mono fun y hy => ?_
    obtain ⟨h1, h2, h3⟩ := (marks_iff k h y _ (x := commit k y) (funext fun i => (highBits_apply _ i).symm)).1 hy
    rw [Signer.attempt, signer_commit, signer_respond]
    exact ((pass_iff k (h (commit k y)) (commit k y) y).2 ⟨⟨h1, h2⟩, Nat.lt_succ_iff.1 h3⟩).2
  have ideal : ∑ x, boxShare * (1 - 0.341 * load k.t (k.ball (h x))) ≤
      Ex fun y : Nonce => 𝔼 w, if Marks (view hi (onY k h) (onW k h) y.val w) then (1 : ℝ) else 0 := by
    have e : (Ex fun y : Nonce => 𝔼 w, if Marks (view hi (onY k h) (onW k h) y.val w) then (1 : ℝ) else 0) =
        Pr fun p : Nonce × Vec 6 Fq => Marks (view hi (onY k h) (onW k h) p.1.val p.2) := by
      rw [Pr_prod]
      exact congrArg Ex (funext fun y => by rw [Pr_eq_Ex, Ex, Fintype.expect_eq_sum_div_card])
    rw [e, Pr_eq_sum (fun p : Nonce × Vec 6 Fq => (fun i => hi (p.2 i) : W1))
      fun _ p => Marks (view hi (onY k h) (onW k h) p.1.val p.2)]
    refine sum_le_sum fun x _ => ?_
    rw [boxShare, mul_assoc, ← Pr_zSet k (h x)]
    refine (mul_le_mul_of_nonneg_left (few_hints k (h x) x) (Pr_nonneg _)).trans ?_
    rw [← Pr_indep]
    refine Pr_mono fun p hp => ?_
    have hx : (fun i => hi (p.2 i) : W1) = x := funext fun i => mem_cell'.1 (mem_marked.1 (hp.2.1 i)).1
    exact ⟨hx, (marks_iff k h p.1 p.2 hx).2 hp⟩
  have : bound psiY psiF k.A = fine k.A := rfl
  linarith

variable {k} {h : W1 → Seed}

theorem rate_ge (g : Good k h) : 2 ^ 6144 * boxShare * 0.359 ≤ signer.rate k h := by
  have s := rate_ge_sum k h
  have a : ∑ x, load k.t (k.ball (h x)) ≤ 1879 / 1000 * 2 ^ 6144 := by
    rw [← card_W1]; exact (div_le_iff₀ (by rw [card_W1]; exact pow_pos two_pos _)).1 g.2
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, card_W1] at s
  have b := boxShare_pos
  have c := boxShare_ge
  have d := g.1
  generalize (2 : ℝ) ^ 6144 = n at *
  generalize ∑ x, load k.t (k.ball (h x)) = σ at *
  have h1 := mul_le_mul_of_nonneg_left a b.le
  refine le_trans ?_ s
  norm_num at d ⊢
  nlinarith

theorem rate_ge_15 (g : Good k h) : 1 / 15 ≤ signer.rate k h :=
  le_trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_right boxShare_ge (show (0 : ℝ) ≤ 0.359 by norm_num))) (rate_ge g)

theorem half_bit : (2 : ℝ) ^ (6142.5 : ℝ) = 2 ^ 6142 * √2 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add two_pos]; norm_num

theorem returns_le (g : Good k h) (L : ℕ) (x : W1) : signer.returns L k h x ≤ 1 / 2 ^ (6142.5 : ℝ) := by
  obtain ⟨e0, e1⟩ := err_bounds g.1
  have b := boxShare_pos
  have p : (0 : ℝ) < 2 ^ 6142 := pow_pos two_pos _
  have hα : 0 < 2 ^ 6144 * boxShare * 0.359 := mul_pos (mul_pos (pow_pos two_pos _) b) (by norm_num)
  have one : (Pr fun y => ∃ s, signer.attempt k h y = some s ∧ signer.point (signer.pub k) s = x) ≤
      boxShare + cellShare * fine k.A := by
    have := Signer.Pr_gives signer k h x
    rw [signer_commit, signer_respond] at this
    exact this.trans (pass_bounds k (h x) x e0).2
  have r0 : 0 < √2 := Real.sqrt_pos.2 two_pos
  have r1 : √2 ≤ 1.42 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  refine (signer.Pr_sign k h _ hα (rate_ge g) one L).trans ?_
  rw [half_bit, div_le_div_iff₀ hα (mul_pos p r0),
    show (2 : ℝ) ^ 6144 = 2 ^ 6142 * 4 by rw [show 6144 = 6142 + 2 from rfl, pow_add]; norm_num]
  generalize (2 : ℝ) ^ 6142 = n at *
  generalize cellShare * fine k.A = ε at *
  have h2 := mul_le_mul (add_le_add_right e1 boxShare) (mul_le_mul_of_nonneg_left r1 p.le) (mul_pos p r0).le
    (by positivity)
  have h3 := mul_pos p b
  refine h2.trans ?_
  norm_num
  nlinarith
end LowerBounds.Aggregate.Sharp
