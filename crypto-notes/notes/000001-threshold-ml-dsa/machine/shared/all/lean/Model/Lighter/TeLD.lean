import Model.Lighter.TeLC
/-! The chance that both bits are set. -/
namespace Lighter.TeL
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' avg avgVec)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub Noise.avg Noise.avgVec exp Row.top Row.off
variable {R : Row} {Ku Kl : Rat}
theorem binom (a b : ℝ) (k : Nat) : (a + b) ^ k = sumTo (k + 1) fun i => (choose k i : ℝ) * (a ^ i * b ^ (k - i)) := by
  have f : ∀ n, ((fact n : Nat) : ℝ) * ((fact n : Nat) : ℝ)⁻¹ = 1 := fun n => Field.mul_inv_cancel (Noise.cast_ne (fact_pos n))
  have e : (a + b) ^ k = ((fact k : Nat) : ℝ) * term (a + b) k := by
    unfold term; rw [Field.div_eq_mul_inv]; have := f k; grind
  rw [e, term_add, ← sumTo_mul_left]
  refine sumTo_congr fun i hi => ?_
  unfold term
  rw [← WordsAux.choose_fact (m := k) (d := i) (by omega), Semiring.natCast_mul, Semiring.natCast_mul, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  have a1 := f i; have a2 := f (k - i)
  generalize ((fact i : Nat) : ℝ)⁻¹ = I at *
  generalize ((fact (k - i) : Nat) : ℝ)⁻¹ = J at *
  generalize ((fact i : Nat) : ℝ) = F at *
  generalize ((fact (k - i) : Nat) : ℝ) = G at *
  have : (choose k i : ℝ) * F * G * (a ^ i * I * (b ^ (k - i) * J)) = (choose k i : ℝ) * (a ^ i * b ^ (k - i)) * ((F * I) * (G * J)) := by grind
  rw [this, a1, a2]; grind
theorem avg_lt {N a : Nat} (h : a ≤ N) : avg N (fun u => (iv (u < a) : ℝ)) = (a : ℝ) / (N : ℝ) := by
  have := Noise.avg_threshold (K := ℝ) h 1 0
  rw [Semiring.mul_one, Semiring.mul_zero, AddCommMonoid.add_zero] at this
  exact this
theorem count {N a b : Nat} (hN : 0 < N) (ha : a ≤ N) (hb : b ≤ N) {c : ℝ} (h0 : 0 ≤ c) (h : (a : ℝ) / (N : ℝ) + (b : ℝ) / (N : ℝ) - 1 ≤ c) :
    avg N (fun u => (iv (u < a ∧ N - 1 - u < b) : ℝ)) ≤ c := by
  by_cases k : N - b ≤ a
  · have : avg N (fun u => (iv (u < a ∧ N - 1 - u < b) : ℝ)) ≤ avg N fun u => (iv (u < a) : ℝ) - iv (u < N - b) := Noise.avg_le fun u hu => by
      by_cases c1 : u < a ∧ N - 1 - u < b
      · rw [iv_t c1, iv_t c1.1, iv_f (by omega)]; grind
      · have := iv_le (p := u < N - b) (q := u < a) (by omega)
        rw [iv_f c1]; grind
    rw [Noise.avg_sub, avg_lt ha, avg_lt (by omega), Noise.cast_sub hb] at this
    have i : (N : ℝ) * (N : ℝ)⁻¹ = 1 := Field.mul_inv_cancel (Noise.cast_ne hN)
    simp only [Field.div_eq_mul_inv] at this h
    grind
  · have : avg N (fun u => (iv (u < a ∧ N - 1 - u < b) : ℝ)) ≤ avg N fun _ => (0 : ℝ) := Noise.avg_le fun u hu => by
      rw [iv_f (by omega)]; exact Std.le_refl _
    rw [Noise.avg_const hN] at this; grind
/-- The level that a set bit needs. -/
def need (R : Row) (t : Int) (v d : Nat) : Nat := (-(-(R.wlo - t + ((R.off v : Int) - d)) / 134217728)).toNat
theorem bit_need (h : R.Ok) (t : Int) (u d v : Nat) (k : R.bit' t (R.level u d) v = true) : u < R.F.getD (need R t v d) 0 := by
  have a := bit_up t _ v k
  cases e : R.level u d with
  | none => rw [e] at a; cases a
  | some n =>
    rw [e] at a
    have a : R.wlo + R.off v - t ≤ n := of_decide_eq_true a
    have b := level_some e
    exact lt_of_above _ h.tables.1 u _ (by unfold need; omega)
theorem F_le (h : R.Ok) (m : Nat) : R.F.getD m 0 ≤ 𝐔 := by
  by_cases c : m < R.F.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem c]
    exact Nat.le_of_lt (h.tables.2.2.2.2.2 _ (List.mem_append_left _ (List.getElem_mem c))).2
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _
theorem c0_nn (R : Row) : 0 ≤ ofRat R.c0 := ofRat_nonneg (Skel.div_nonneg' Rat.natCast_nonneg (by decide +kernel))
noncomputable def yy (R : Row) (t : Int) (v d : Nat) : ℝ := R.pw ((rr (R.wlo - t) ((R.off v : Int) - d) + (t - R.wlo) : Int) : ℝ)
theorem need_le (h : R.Ok) (hT : R.Tail Ku Kl) (t : Int) (v d : Nat) :
    ((R.F.getD (need R t v d) 0 : Nat) : ℝ) / ((𝐔 : Nat) : ℝ) ≤ ofRat R.c0 * yy R t v d + 1 / 2 ^ 51 := by
  have n := mul_nonneg' (c0_nn R) (pw_nn R ((rr (R.wlo - t) ((R.off v : Int) - d) + (t - R.wlo) : Int) : ℝ))
  unfold yy
  by_cases c : need R t v d ≤ R.nhi
  · have a := hT.tab _ c
    rw [← Ring.intCast_natCast (need R t v d * 𝐠), ← Ring.intCast_neg] at a
    have b := mul_le_left (c0_nn R) (pwI_le h (a := -((need R t v d * 𝐠 : Nat) : Int))
      (b := rr (R.wlo - t) ((R.off v : Int) - d) + (t - R.wlo)) (by unfold need rr; omega))
    rw [show ((𝐔 : Nat) : ℝ) = 2 ^ 50 by rw [Noise.cast_lit]; grind]
    grind
  · have := h.tables.2.2.2.1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by unfold Row.nhi at c; omega)]
    show ((0 : Nat) : ℝ) / _ ≤ _
    rw [Semiring.natCast_zero, Field.div_eq_mul_inv, Semiring.zero_mul]; grind
theorem pow_nn {a : ℝ} (h : 0 ≤ a) (n : Nat) : 0 ≤ a ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind
  | succ n ih => rw [Semiring.pow_succ]; exact mul_nonneg' ih h
theorem fin_le {A B Y Y' C : ℝ} (a : A ≤ Y + 1 / 2 ^ 51) (b : B ≤ Y' + 1 / 2 ^ 51) (z : (1 + 1 / 2 ^ 49) * (Y + Y') - 1 ≤ C) (c : 0 ≤ C) :
    A + B - 1 ≤ C := by
  by_cases k : 1 / 2 ≤ Y + Y'
  · grind
  · grind
theorem both_le (h : R.Ok) (hT : R.Tail Ku Kl) {x : Nat} (hx : 2 ≤ x) (t t' : Int) (v : Nat × Nat) (d d' : Nat) :
    avg 𝐔 (fun u => (iv (R.bit' t (R.level u d) v.1 = true ∧ R.bit' t' (R.level (𝐔 - 1 - u) d') v.2 = true) : ℝ))
      ≤ ofRat (Cx x * ((1 + 1 / 2 ^ 49) * R.c0) ^ x) * (yy R t v.1 d + yy R t' v.2 d') ^ x := by
  refine Std.le_trans (Noise.avg_le fun u _ => iv_le fun k => And.intro (bit_need h _ _ _ _ k.1) (bit_need h _ _ _ _ k.2)) ?_
  have a := need_le h hT t v.1 d
  have b := need_le h hT t' v.2 d'
  have y1 : 0 ≤ yy R t v.1 d := pw_nn _ _
  have y2 : 0 ≤ yy R t' v.2 d' := pw_nn _ _
  have c0 := c0_nn R
  have yn := mul_nonneg' c0 (show 0 ≤ yy R t v.1 d + yy R t' v.2 d' by grind)
  have zn : 0 ≤ (1 + 1 / 2 ^ 49) * ofRat R.c0 * (yy R t v.1 d + yy R t' v.2 d') := by grind
  have z := cx_le hx zn
  have e : ofRat (Cx x * ((1 + 1 / 2 ^ 49) * R.c0) ^ x) * (yy R t v.1 d + yy R t' v.2 d') ^ x
      = ofRat (Cx x) * ((1 + 1 / 2 ^ 49) * ofRat R.c0 * (yy R t v.1 d + yy R t' v.2 d')) ^ x := by
    rw [Real.ofRat_mul, Real.ofRat_pow, Real.ofRat_mul, Real.ofRat_add, Real.ofRat_div, Real.ofRat_pow, Real.ofRat_one,
      CommSemiring.mul_pow _ (yy R t v.1 d + yy R t' v.2 d'), Semiring.mul_assoc]
    rfl
  have cn := mul_nonneg' (ofRat_nonneg (cx_nn x)) (pow_nn zn x)
  rw [e]
  refine count (by decide) (F_le h _) (F_le h _) cn ?_
  have s : ofRat R.c0 * (yy R t v.1 d + yy R t' v.2 d') = ofRat R.c0 * yy R t v.1 d + ofRat R.c0 * yy R t' v.2 d' := Semiring.left_distrib _ _ _
  exact fin_le a b (by rw [← s, ← Semiring.mul_assoc]; exact z) cn
/-- One factor of a term. -/
noncomputable def ff (R : Row) (t : Int) (v i d : Nat) : ℝ := R.pw ((i : ℝ) * ((rr (R.wlo - t) ((R.off v : Int) - d) : Int) : ℝ))
theorem yy_pow (R : Row) (t t' : Int) (v v' d d' : Nat) {x i : Nat} (hi : i ≤ x) : yy R t v d ^ i * yy R t' v' d' ^ (x - i)
    = R.pw ((-(x * R.wlo) : Int) : ℝ) * R.pw ((i * t + (x - i : Nat) * t' : Int) : ℝ) * (ff R t v i d * ff R t' v' (x - i) d') := by
  unfold yy ff
  rw [← pw_nat, ← pw_nat, ← pw_add, ← pw_add, ← pw_add, ← pw_add]
  congr 1
  obtain ⟨j, rfl⟩ : ∃ j, x = i + j := ⟨x - i, by omega⟩
  rw [Nat.add_sub_cancel_left]
  generalize rr (R.wlo - t) ((R.off v : Int) - d) = a
  generalize rr (R.wlo - t') ((R.off v' : Int) - d') = b
  simp only [Ring.intCast_add, Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_neg, Ring.intCast_natCast, Int.natCast_add]
  grind
noncomputable def kk (R : Row) (x : Nat) : ℝ := ofRat (Cx x * ((1 + 1 / 2 ^ 49) * R.c0) ^ x) * R.pw ((-(x * R.wlo) : Int) : ℝ)
theorem cc_nn (R : Row) (x : Nat) : 0 ≤ ofRat (Cx x * ((1 + 1 / 2 ^ 49) * R.c0) ^ x) :=
  ofRat_nonneg (Rat.mul_nonneg (cx_nn x) (Rat.pow_nonneg (Rat.mul_nonneg (by decide +kernel) (Skel.div_nonneg' Rat.natCast_nonneg (by decide +kernel)))))
theorem kk_nn (R : Row) (x : Nat) : 0 ≤ kk R x := mul_nonneg' (cc_nn R x) (pw_nn _ _)
theorem core (h : R.Ok) (hT : R.Tail Ku Kl) {x : Nat} (hx : 2 ≤ x) (t t' : Int) (v : Nat × Nat) :
    R.p12 t t' v ≤ kk R x * sumTo (x + 1) fun i => (choose x i : ℝ) * R.pw ((i * t + (x - i : Nat) * t' : Int) : ℝ) *
      (R.fineR (ff R t v.1 i) * R.fineR (ff R t' v.2 (x - i))) := by
  have e : R.p12 t t' v = R.fineR fun d => R.fineR fun d' => avg 𝐔 fun u =>
      (iv (R.bit' t (R.level u d) v.1 = true ∧ R.bit' t' (R.level (𝐔 - 1 - u) d') v.2 = true) : ℝ) := by
    unfold Row.p12 Row.noiseR
    rw [← fine_avg]; congr 1; funext d; rw [← fine_avg]
  have g : ∀ d d', ofRat (Cx x * ((1 + 1 / 2 ^ 49) * R.c0) ^ x) * (yy R t v.1 d + yy R t' v.2 d') ^ x = kk R x * sumTo (x + 1) fun i =>
      (choose x i : ℝ) * R.pw ((i * t + (x - i : Nat) * t' : Int) : ℝ) * (ff R t v.1 i d * ff R t' v.2 (x - i) d') := fun d d' => by
    unfold kk
    rw [binom, Semiring.mul_assoc, ← sumTo_mul_left (x + 1) (R.pw ((-(x * R.wlo) : Int) : ℝ))]
    congr 1
    exact sumTo_congr fun i hi => by rw [yy_pow R t t' _ _ _ _ (by omega)]; grind
  rw [e]
  refine Std.le_trans (fine_le fun d _ => fine_le fun d' _ => g d d' ▸ both_le h hT hx t t' v d d') (Std.le_of_eq ?_)
  have L := lin_fine R
  have i1 : ∀ d, (R.fineR fun d' => kk R x * sumTo (x + 1) fun i => (choose x i : ℝ) * R.pw ((i * t + (x - i : Nat) * t' : Int) : ℝ) *
      (ff R t v.1 i d * ff R t' v.2 (x - i) d')) = kk R x * sumTo (x + 1) fun i => (choose x i : ℝ) * R.pw ((i * t + (x - i : Nat) * t' : Int) : ℝ) *
      (ff R t v.1 i d * R.fineR (ff R t' v.2 (x - i))) := fun d => by
    rw [L.smul, lin_sumTo L]; congr 1
    exact sumTo_congr fun i _ => by rw [L.smul, L.smul]
  rw [funext i1, L.smul, lin_sumTo L]; congr 1
  exact sumTo_congr fun i _ => by rw [L.smul, lin_mul_right L]
theorem finish {θ : Nat → Rat} {x : Nat} {t t' : Int} {P : ℝ} {A B : Nat → ℝ} (hA : ∀ i, i ≤ x → 0 ≤ A i ∧ A i ≤ ofRat (θ i))
    (hB : ∀ i, i ≤ x → 0 ≤ B i ∧ B i ≤ ofRat (θ i))
    (h : P ≤ kk R x * sumTo (x + 1) fun i => (choose x i : ℝ) * R.pw ((i * t + (x - i : Nat) * t' : Int) : ℝ) * (A i * B (x - i))) :
    P ≤ R.bino θ x t t' := by
  refine Std.le_trans h (mul_le_left (kk_nn R x) (sumTo_le fun i hi => ?_))
  have a := hA i (by omega); have b := hB (x - i) (by omega)
  have c := mul_le_left (mul_nonneg' (Noise.cast_nonneg (K := ℝ) (choose x i)) (pw_nn R ((i * t + (x - i : Nat) * t' : Int) : ℝ)))
    (Noise.mul_le_mul4 a.1 a.2 b.1 b.2)
  grind
theorem ff_nn (R : Row) (t : Int) (v i : Nat) : 0 ≤ R.fineR (ff R t v i) := fine_nn fun _ => pw_nn _ _
theorem ff_le (h : R.Ok) {θ : Nat → Rat} {x : Nat} (hθ : R.Theta0 θ x) (t : Int) (v : Nat) {i : Nat} (hi : i ≤ x) :
    R.fineR (ff R t v i) ≤ ofRat (θ i) :=
  Std.le_trans (fine_le fun d _ => pw_le h (mul_le_left (Noise.cast_nonneg i) (icast_le (by unfold rr; omega)))) (hθ i hi (R.wlo - t))
theorem p12_le (h : R.Ok) (hT : R.Tail Ku Kl) {θ : Nat → Rat} {x : Nat} (hx : 2 ≤ x) (hθ : R.Theta0 θ x) (t t' : Int) (v : Nat × Nat) :
    R.p12 t t' v ≤ R.bino θ x t t' :=
  finish (fun i hi => ⟨ff_nn R t v.1 i, ff_le h hθ t _ hi⟩) (fun i hi => ⟨ff_nn R t' v.2 i, ff_le h hθ t' _ hi⟩) (core h hT hx t t' v)
theorem avg_prod (N n : Nat) (k : ℝ) (c : Nat → ℝ) (A B : Nat → Nat → ℝ) :
    avg N (fun v => avg N fun v' => k * sumTo n fun i => c i * (A i v * B i v')) = k * sumTo n fun i => c i * (avg N (A i) * avg N (B i)) := by
  have L := lin_avg N
  have i1 : ∀ v, (avg N fun v' => k * sumTo n fun i => c i * (A i v * B i v')) = k * sumTo n fun i => c i * (A i v * avg N (B i)) := fun v => by
    rw [Noise.avg_mul_left, Noise.avg_sumTo]; congr 1
    exact sumTo_congr fun i _ => by rw [Noise.avg_mul_left, Noise.avg_mul_left]
  rw [funext i1, Noise.avg_mul_left, Noise.avg_sumTo]; congr 1
  exact sumTo_congr fun i _ => by rw [Noise.avg_mul_left, Noise.avg_mul_right]
theorem p12_mean (h : R.Ok) (hT : R.Tail Ku Kl) {θ : Nat → Rat} {x : Nat} (hx : 2 ≤ x) (hθ : R.Theta θ x) (t t' : Int) :
    avg2 (R.p12 t t') ≤ R.bino θ x t t' := by
  refine finish (A := fun i => avg 𝐩ₙ fun v => R.fineR (ff R t v i)) (B := fun i => avg 𝐩ₙ fun v => R.fineR (ff R t' v i))
    (fun i hi => ⟨avg_nn (by decide) fun v _ => ff_nn R t v i, hθ i hi _⟩) (fun i hi => ⟨avg_nn (by decide) fun v _ => ff_nn R t' v i, hθ i hi _⟩) ?_
  rw [← avg_prod 𝐩ₙ (x + 1) (kk R x) _ (fun i v => R.fineR (ff R t v i)) fun i v => R.fineR (ff R t' v (x - i))]
  exact Noise.avg_le fun v _ => Noise.avg_le fun v' _ => core h hT hx t t' (v, v')
end Lighter.TeL
