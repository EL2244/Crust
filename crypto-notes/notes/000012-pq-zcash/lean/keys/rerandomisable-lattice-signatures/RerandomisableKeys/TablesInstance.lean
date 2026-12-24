import RerandomisableKeys.TablesMask
import RerandomisableKeys.FiniteCoinSigner
/-! The signer of Section 7 and Appendix B as an instance of Theorem 1. -/
namespace EitherOrderSigning.ManyMessageSet.Tables
open Real Finset NegacyclicNorm Classical DecisionTreeGames
open scoped ENNReal
theorem tsum_pi {Q : Type} [Fintype Q] (f : Q → ℤ → ℝ≥0∞) : ∑' w : Q → ℤ, ∏ q, f q (w q) = ∏ q, ∑' j, f q j := by
  have : ∀ n (f : Fin n → ℤ → ℝ≥0∞), ∑' w : Fin n → ℤ, ∏ q, f q (w q) = ∏ q, ∑' j, f q j := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro f; rw [← (Fin.consEquiv fun _ => ℤ).tsum_eq, ENNReal.tsum_prod', Fin.prod_univ_succ, ← ih]
      simp [Fin.prod_univ_succ, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, Fin.consEquiv]
  let e := (Fintype.equivFin Q).symm
  rw [← e.prod_comp, ← this, ← (e.arrowCongr (.refl ℤ)).tsum_eq]
  exact tsum_congr fun w => by rw [← e.prod_comp]; simp
theorem eav_pi {I Ω : Type} [Fintype I] [Fintype Ω] [Nonempty Ω] (f : I → Ω → ℝ≥0∞) : eav (fun u : I → Ω => ∏ i, f i (u i)) = ∏ i, eav (f i) := by
  simp only [eav, prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]
/-- coins with w j cells for the value j -/
abbrev Cell (s : Finset ℤ) (w : ℤ → ℕ) := Σ j : s, Fin (w j)
theorem eav_cell {s : Finset ℤ} {w : ℤ → ℕ} {T : ℕ} (h : ∑ j ∈ s, w j = T) (z : ∀ j ∉ s, w j = 0) (v : ℤ) :
    eav (fun b : Cell s w => if b.1.1 = v then 1 else 0) = w v / T := by
  rw [eav, ← mul_sum, Fintype.card_sigma, Fintype.sum_sigma, mul_comm, div_eq_mul_inv]
  congr 1; swap; · simp only [Fintype.card_fin, sum_coe_sort s w, h]
  have : ∀ j : s, (∑ y : Fin (w j), if (⟨j, y⟩ : Cell s w).1.1 = v then (1 : ℝ≥0∞) else 0) = (w j : ℝ≥0∞) * if j.1 = v then 1 else 0 := fun j => by
    split_ifs <;> simp
  rw [sum_congr rfl fun j _ => this j, sum_coe_sort s fun j => (w j : ℝ≥0∞) * if j = v then 1 else 0]
  by_cases m : v ∈ s <;> simp [m, z v]
def pick (w : ℤ → ℕ) : List ℤ → ℕ → Option ℤ
  | [], _ => none
  | j :: l, U => if U < w j then some j else pick w l (U - w j)
theorem pick_count (w v) : ∀ (l : List ℤ) (M : ℕ), l.Nodup → (l.map w).sum ≤ M →
    ∑ U ∈ range M, (if pick w l U = some v then 1 else 0 : ℕ) = if v ∈ l then w v else 0
  | [], _, _, _ => by simp [pick]
  | j :: l, M, n, s => by
    rw [List.nodup_cons] at n; rw [List.map_cons, List.sum_cons] at s
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans s)
    rw [sum_range_add, sum_congr rfl (g := fun _ => if j = v then 1 else 0) fun U m => by simp [pick, mem_range.1 m]]
    simp only [pick, add_lt_iff_neg_left, not_lt_zero, if_false, add_tsub_cancel_left, pick_count w v l M n.2 (by omega)]
    by_cases e : j = v
    · subst e; simp [n.1]
    · simp [e, Ne.symm e]
/-- a test on a 192-bit coin -/
noncomputable def coinTest (x : ℝ≥0∞) (U : Fin (2 ^ 192)) : Bool := (U.val + 1 : ℝ≥0∞) ≤ x * 2 ^ 192
theorem coinTest_near (x) : let q := eav fun c => if coinTest x c then 1 else 0; q ≤ x ∧ (x ≤ 1 → x ≤ q + 1 / 2 ^ 192) := by
  have k : ∀ (M : ℕ), M ≠ 0 → let q := eav fun c : Fin M => if (c.val + 1 : ℝ≥0∞) ≤ x * M then 1 else 0; q ≤ x ∧ (x ≤ 1 → x ≤ q + 1 / M) := by
    intro M M0 q
    have M1 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast M0
    have M2 := ENNReal.natCast_ne_top M
    have c : ∀ m : ℕ, let n := ∑ U ∈ range m, if (U + 1 : ℝ≥0∞) ≤ x * M then (1 : ℝ≥0∞) else 0; n ≤ x * M ∧ n ≤ m ∧ (n = m ∨ x * M ≤ n + 1) := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        obtain ⟨a, b, c⟩ := ih
        simp only [sum_range_succ, Nat.cast_succ]; split_ifs with h
        · refine ⟨(add_le_add_left b 1).trans h, add_le_add_left b 1, c.imp (congrArg (· + 1)) fun c => c.trans le_self_add⟩
        · rw [add_zero]; exact ⟨a, b.trans le_self_add, .inr (c.elim (fun c => c ▸ (not_le.1 h).le) id)⟩
    obtain ⟨a, -, c⟩ := c M
    have e : q = (∑ U ∈ range M, if (U + 1 : ℝ≥0∞) ≤ x * M then (1 : ℝ≥0∞) else 0) / M := by
      simp only [q, eav, ← mul_sum, Fintype.card_fin]; rw [mul_comm, div_eq_mul_inv, ← Fin.sum_univ_eq_sum_range]
    rw [e, ← ENNReal.add_div, ENNReal.le_div_iff_mul_le (.inl M1) (.inl M2)]
    exact ⟨ENNReal.div_le_of_le_mul a, fun x1 => c.elim (fun c => by rw [c]; exact (mul_le_of_le_one_left zero_le x1).trans le_self_add) id⟩
  have := k (2 ^ 192) (by positivity)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at this
  simp only [coinTest, decide_eq_true_eq]; exact this

variable {K : Type} [CommRing K] [Algebra ℝ K]
section
variable {d : ℕ} [NeZero d] (N : Neg d K)
theorem int_repr (z : N.R) (i) : ∃ n : ℤ, N.b.repr z i = n := by
  have p : ∀ k, ∃ n : ℤ, N.b.repr (N.X ^ k) i = n := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases lt_or_ge k d with h | h
      · rw [← N.hb ⟨k, h⟩, N.b.repr_self, Finsupp.single_apply]; split; exact ⟨1, by simp⟩; exact ⟨0, by simp⟩
      · obtain ⟨n, e⟩ := ih (k - d) (by have := NeZero.pos d; omega)
        exact ⟨-n, by rw [← Nat.sub_add_cancel h, pow_add, N.hX]; simp [e]⟩
  choose n hn using p
  obtain ⟨f, e⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℤ N.X).le z.2
  refine ⟨∑ k ∈ range (f.natDegree + 1), f.coeff k * n k, ?_⟩
  rw [← e, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_eq_sum_range]; simp [hn, ← Int.cast_smul_eq_zsmul ℝ]
noncomputable def cf (z : N.R) (i : Fin d) : ℤ := ⌊N.b.repr z i⌋
theorem cf_cast (z i) : (cf N z i : ℝ) = N.b.repr z i := by obtain ⟨n, e⟩ := int_repr N z i; rw [cf, e, Int.floor_intCast]
noncomputable def ofCf (a : Fin d → ℤ) : N.R := ∑ i, a i • (⟨N.X, Algebra.self_mem_adjoin_singleton ℤ _⟩ : N.R) ^ i.val
theorem ofCf_repr (a i) : N.b.repr (ofCf N a) i = a i := by
  have : (ofCf N a : K) = ∑ i, (a i : ℝ) • N.b i := by simp [ofCf, N.hb, Int.cast_smul_eq_zsmul]
  rw [this, N.b.repr_sum_self]
theorem cf_ofCf (a) : cf N (ofCf N a) = a := funext fun i => Int.cast_injective (α := ℝ) (by rw [cf_cast, ofCf_repr])
theorem ofCf_cf (z) : ofCf N (cf N z) = z := Subtype.ext (N.b.repr.injective (Finsupp.ext fun i => by rw [ofCf_repr, cf_cast]))
end
variable (N : Neg 256 K)
abbrev Ix := Option (Fin 10 ⊕ Fin 6) × Fin 256
abbrev Y := Zt N (Fin 10) (Fin 6)
noncomputable def coords : Y N ≃ (Ix → ℤ) where
  toFun y q := cf N (q.1.elim y.1 y.2) q.2
  invFun w := (ofCf N fun i => w (none, i), fun j => ofCf N fun i => w (some j, i))
  left_inv y := Prod.ext (ofCf_cf N _) (funext fun _ => ofCf_cf N _)
  right_inv w := funext fun ⟨o, i⟩ => by cases o <;> simp [cf_ofCf]
/-- the first block, or the others -/
def by2 {α} (a b : α) (q : Ix) : α := q.1.elim a fun _ => b
theorem by2_none {α} (a b : α) (i) : by2 a b (none, i) = a := (rfl)
theorem by2_some {α} (a b : α) (j i) : by2 a b (some j, i) = b := (rfl)
theorem prod_by2 {α β} [CommMonoid β] (f : α → β) (a b : α) : ∏ q, f (by2 a b q) = f a ^ 256 * f b ^ 4096 := by
  simp only [by2, Fintype.prod_prod_type, Fintype.prod_option, Option.elim, prod_const, card_univ, Fintype.card_fin, Fintype.card_sum, ← pow_mul]
noncomputable def gauss1 (c : ℝ) (j : ℤ) : ℝ≥0∞ := .ofReal (exp (-c * j ^ 2) / mass c)
noncomputable def Z : ℝ := mass c0 ^ 256 * mass c1 ^ 4096
theorem c_pos : 0 < c0 ∧ 0 < c1 := by have := ln2.1; unfold c0 c1; constructor <;> linarith
theorem mass_pos (q) : 1 ≤ mass (by2 c0 c1 q) := by rcases q with ⟨_ | _, _⟩; exact mass0.1; exact le_trans (by norm_num) mass1.1
theorem D_eq (y : Y N) : ENNReal.ofReal (exp (-‖emb c0 c1 y‖ ^ 2) / Z) = ∏ q, gauss1 (by2 c0 c1 q) (coords N y q) := by
  rw [Z, ← prod_by2 mass]
  simp only [gauss1]
  rw [← ENNReal.ofReal_prod_of_nonneg fun q _ => div_nonneg (exp_pos _).le (zero_le_one.trans (mass_pos q)), prod_div_distrib, ← exp_sum,
    EuclideanSpace.norm_sq_eq, ← sum_neg_distrib]
  congr 3; refine sum_congr rfl fun ⟨o, i⟩ _ => ?_
  cases o <;> simp [emb, by2, coords, cf_cast, mul_pow, sq_sqrt c_pos.1.le, sq_sqrt c_pos.2.le]
theorem gauss1_sum {c} (h : 0 < c) (m : 1 ≤ mass c) (S : ℤ → Prop) :
    ∑' j, (if S j then gauss1 c j else 0) = .ofReal ((∑' j : ℤ, if S j then exp (-c * j ^ 2) else 0) / mass c) := by
  rw [← tsum_div_const, ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
    (.div_const (.of_nonneg_of_le (fun j => by positivity) (fun j => by split <;> simp [(exp_pos _).le]) (sm0 h)) _)]
  exact tsum_congr fun j => by split <;> simp [gauss1]
theorem gauss1_one (q) : ∑' j, gauss1 (by2 c0 c1 q) j = 1 := by
  have := gauss1_sum (c := by2 c0 c1 q) (by rcases q with ⟨_ | _, _⟩; exact c_pos.1; exact c_pos.2) (mass_pos q) fun _ => True
  simp only [if_true] at this; rw [this, ← mass, div_self (by linarith [mass_pos q]), ENNReal.ofReal_one]
theorem off1 (j) (m : j ∉ Ioo (-2 ^ 18 : ℤ) (2 ^ 18)) : wt1 j = 0 := wt1_zero (by rw [mem_Ioo] at m; omega)
noncomputable def mask1 (q : Ix) (j : ℤ) : ℝ≥0∞ := by2 wt0 wt1 q j / by2 (2 ^ 32) tot1 q
theorem mask1_one (q) : ∑' j, mask1 q j = 1 := by
  simp only [mask1, div_eq_mul_inv, ENNReal.tsum_mul_right]
  have k : ∀ {s : Finset ℤ} {w : ℤ → ℕ} {T : ℕ}, ∑ j ∈ s, w j = T → (∀ j ∉ s, w j = 0) → T ≠ 0 → (∑' j, (w j : ℝ≥0∞)) * (T : ℝ≥0∞)⁻¹ = 1 := fun h z T0 => by
    rw [tsum_eq_sum fun j m => by rw [z j m, Nat.cast_zero], ← Nat.cast_sum, h]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 T0) (ENNReal.natCast_ne_top _)
  rcases q with ⟨_ | _, _⟩ <;> simp only [by2_none, by2_some]
  · exact k wt0_sum (fun _ => wt0_zero) (by norm_num)
  · exact k wt1_sum off1 (by norm_num [tot1])
noncomputable def ν1 (q : Ix) : ℝ := (by2 (2 ^ 32) tot1 q : ℕ) / (mass (by2 c0 c1 q) * (by2 μ0 μ1 q : ℕ))
theorem ν1_ge (q) : 1 ≤ ν1 q := by
  have := mass_pos q
  rcases q with ⟨_ | _, _⟩ <;> simp only [ν1, by2_none, by2_some] at * <;>
    refine (one_le_div (mul_pos (by linarith) (by norm_num [μ0, μ1]))).2 ?_ <;> rw [mul_comm]
  · exact mass0.2.trans_eq (by norm_num)
  · exact mass1.2
theorem dom1 (q j) (h : mask1 q j ≠ 0) : gauss1 (by2 c0 c1 q) j ≤ .ofReal (ν1 q) * mask1 q j := by
  have m := mass_pos q
  have w : (by2 μ0 μ1 q : ℕ) * exp (-by2 c0 c1 q * j ^ 2) ≤ (by2 wt0 wt1 q j : ℕ) := by
    have h : by2 wt0 wt1 q j ≠ 0 := fun z => h (by rw [mask1, z, Nat.cast_zero, ENNReal.zero_div])
    rcases q with ⟨_ | _, _⟩ <;> simp only [by2_none, by2_some] at *
    · exact wt0_ge (byContradiction fun m => h (wt0_zero m))
    · exact wt1_ge (byContradiction fun m => h (wt1_zero (not_lt.1 m)))
  have T : (0 : ℝ) < (by2 (2 ^ 32) tot1 q : ℕ) := by rcases q with ⟨_ | _, _⟩ <;> norm_num [by2_none, by2_some, tot1]
  have μ : (0 : ℝ) < (by2 μ0 μ1 q : ℕ) := by rcases q with ⟨_ | _, _⟩ <;> norm_num [by2_none, by2_some, μ0, μ1]
  rw [mask1, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (by2 _ tot1 q), ← ENNReal.ofReal_div_of_pos T,
    ← ENNReal.ofReal_mul (zero_le_one.trans (ν1_ge q))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [ν1, div_mul_div_comm, mul_comm (mass _ * _), mul_div_mul_left _ _ T.ne', div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left w (show 0 ≤ mass (by2 c0 c1 q) by linarith)]
/-- W0 as the constant of the exact test defines it -/
noncomputable def W0 : ℝ := (2 ^ 32) ^ 256 * tot1 ^ 4096 / Z * (1 - 1 / 2 ^ 168) / testConst
theorem Z_pos : 0 < Z := by have := mass0.1; have := mass1.1; unfold Z; positivity
theorem const_pos : (0 : ℝ) < testConst := Nat.cast_pos.2 (by decide +kernel)
theorem W0_ge : (∏ q, ν1 q) * (ηa * (2 ^ 31 / 4278571057)) ^ 256 ≤ W0 := by
  have k : (testConst : ℝ) * ((10 ^ 8 + 305) * 2 ^ 31) ^ 256 * 2 ^ 168 ≤ μ1 ^ 4096 * μ0 ^ 256 * (10 ^ 8 * 4278571057) ^ 256 * (2 ^ 168 - 1) := by
    have := (Nat.cast_le (α := ℝ)).2 const_bounds.1
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_pred (Nat.two_pow_pos 168)] at this; exact this
  have z := Z_pos
  have t := const_pos
  have m0 : (0 : ℝ) < μ0 ^ 256 := by unfold μ0; positivity
  have m1 : (0 : ℝ) < μ1 ^ 4096 := by unfold μ1; positivity
  have e : (ηa * (2 ^ 31 / 4278571057) : ℝ) = (10 ^ 8 + 305) * 2 ^ 31 / (10 ^ 8 * 4278571057) := by norm_num [ηa]
  have s : (0 : ℝ) < (10 ^ 8 * 4278571057) ^ 256 := by positivity
  simp only [ν1, prod_div_distrib, prod_mul_distrib, prod_by2 (fun n : ℕ => (n : ℝ)), prod_by2 mass]
  rw [← Z, W0, e, div_pow, Nat.cast_pow, Nat.cast_ofNat]
  have T : (0 : ℝ) ≤ (2 ^ 32) ^ 256 * tot1 ^ 4096 := mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (Nat.cast_nonneg _) _)
  generalize ((2 : ℝ) ^ 32) ^ 256 * tot1 ^ 4096 = A at *; generalize (μ0 : ℝ) ^ 256 = a0 at *; generalize (μ1 : ℝ) ^ 4096 = a1 at *
  generalize ((10 : ℝ) ^ 8 * 4278571057) ^ 256 = b at *; generalize (((10 : ℝ) ^ 8 + 305) * 2 ^ 31) ^ 256 = r at *
  have g : (0 : ℝ) < 2 ^ 168 := by positivity
  generalize (2 : ℝ) ^ 168 = γ at *
  rw [show A / (Z * (a0 * a1)) * (r / b) = A / Z * (r / (a1 * a0 * b)) by field_simp, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ (by positivity) t, one_sub_div g.ne', div_mul_eq_mul_div, le_div_iff₀ g]; linarith
def Jl (c : Bool) : List ℤ := if c then [-7, -5, -3, -1, 1, 3, 5, 7] else [-8, -6, -4, -2, 0, 2, 4, 6]
theorem mem_Jl (c j) : j ∈ Jl c ↔ j ∈ Icc (-8 : ℤ) 7 ∧ j % 2 = if c then 1 else 0 := by cases c <;> simp [Jl] <;> omega
/-- the public data of Section 7 -/
noncomputable def pub : Pub (Y N) (Fin 256) where
  l := List.finRange 256
  nd := List.nodup_finRange _
  co i := .mk' (fun y => cf N y.1 i) fun y z => Int.cast_injective (α := ℝ) (by simp [cf_cast])
  J c := {j | j ∈ Icc (-8 : ℤ) 7 ∧ j % 2 = if c then 1 else 0}
  D y := .ofReal (exp (-‖emb c0 c1 y‖ ^ 2) / Z)
  «π» y := ∏ q, mask1 q (coords N y q)
  «π1» := ((coords N).tsum_eq fun w => ∏ q, mask1 q (w q)).trans (by simp only [tsum_pi, mask1_one, prod_const_one])
  a := .ofReal ηa
  b := .ofReal (4278571057 / 2 ^ 31)
  e := .ofReal (2 ^ 31 / 4278571057)
  ν := .ofReal (∏ q, ν1 q)
  W0 := .ofReal W0
  ηs := 33 / 2 ^ 173
  dom y h := by
    rw [D_eq, ENNReal.ofReal_prod_of_nonneg fun q _ => zero_le_one.trans (ν1_ge q), ← prod_mul_distrib]
    exact prod_le_prod' fun q _ => dom1 q _ (prod_ne_zero_iff.1 h q (mem_univ _))
  b0 := ⟨by norm_num, ENNReal.ofReal_ne_top⟩
  W1 := by
    have a : (0 : ℝ) < ηa := by norm_num [ηa]
    have n : 1 ≤ ∏ q, ν1 q := one_le_prod₀ fun q _ => ν1_ge q
    have p : (0 : ℝ) < (ηa * (2 ^ 31 / 4278571057)) ^ 256 := by positivity
    have w := (le_mul_of_one_le_left p.le n).trans W0_ge
    rw [List.length_finRange, ← ENNReal.ofReal_div_of_pos (by norm_num), div_div_eq_mul_div, mul_div_assoc, ← ENNReal.ofReal_mul a.le,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (zero_le_one.trans n)]
    exact ⟨ENNReal.ofReal_le_ofReal W0_ge, ENNReal.ofReal_le_ofReal w, (ENNReal.ofReal_pos.2 (p.trans_le w)).ne', ENNReal.ofReal_ne_top⟩
end EitherOrderSigning.ManyMessageSet.Tables
