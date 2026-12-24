import Mathlib
import Assets
import TiedForms
import UniformKey
import Fields
/-! The seven parameter sets of Section F: they meet the conditions of Sections A to C, with δ_A ≤ 2^-131,
δ₂ ≤ 2^-132 and δ_op ≤ 2^-938, by exact rational arithmetic in the kernel; and the classical balance bounds of the opening theorem. -/
open Finset Real MeasureTheory

namespace FieldChallenge
open OneWordPerRow SlopeRowCount RingModQ OpeningExtraction Fields Certificates

section count
/-- x^(2^k) mod m, by squaring -/
def sqs (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x % m
  | k + 1, x => sqs m k (x * x % m)
theorem sqs_eq (m : ℕ) : ∀ k x, sqs m k x = x ^ 2 ^ k % m
  | 0, x => by simp [sqs]
  | k + 1, x => by rw [sqs, sqs_eq m k, ← Nat.pow_mod, ← sq, ← pow_mul, ← pow_succ']

/-- the number of points of [-s, s]^(2^k) with squared norm at most T: the sum of the first T + 1 digits, in base
Y, of (∑ Y^(j²))^(2^k) -/
def count (k T s Y : ℕ) : ℕ := sqs (Y ^ (T + 1)) k (∑ j ∈ Icc (-s : ℤ) s, Y ^ j.natAbs ^ 2) % (Y - 1)

theorem count_eq (k T s Y : ℕ) (hY : (2 * s + 1) ^ 2 ^ k < Y - 1) :
    #{c ∈ Fintype.piFinset fun _ : Fin (2 ^ k) => Icc (-s : ℤ) s | ∑ i, (c i).natAbs ^ 2 ≤ T} = count k T s Y := by
  have e : (∑ j ∈ Icc (-s : ℤ) s, Y ^ j.natAbs ^ 2) ^ 2 ^ k =
      ∑ c ∈ Fintype.piFinset fun _ : Fin (2 ^ k) => Icc (-s : ℤ) s, Y ^ ∑ i, (c i).natAbs ^ 2 := by
    simp only [← prod_pow_eq_pow_sum]
    rw [← prod_univ_sum (fun _ : Fin (2 ^ k) => Icc (-s : ℤ) s) fun _ j => Y ^ j.natAbs ^ 2]; simp
  have hc : #(Fintype.piFinset fun _ : Fin (2 ^ k) => Icc (-s : ℤ) s) < Y - 1 := by
    simpa [show ((s : ℤ) + 1 + s).toNat = 2 * s + 1 by omega] using hY
  rw [count, sqs_eq, e]
  generalize (Fintype.piFinset fun _ : Fin (2 ^ k) => Icc (-s : ℤ) s) = B at *
  have hle := (card_filter_le B fun c => ∑ i, (c i).natAbs ^ 2 ≤ T).trans_lt hc
  rw [← sum_filter_add_sum_filter_not B fun c => ∑ i, (c i).natAbs ^ 2 ≤ T]
  obtain ⟨t, ht⟩ : Y ^ (T + 1) ∣ ∑ c ∈ B with ¬ ∑ i, (c i).natAbs ^ 2 ≤ T, Y ^ ∑ i, (c i).natAbs ^ 2 :=
    dvd_sum fun c hc => pow_dvd_pow _ (not_le.1 (mem_filter.1 hc).2)
  have Y0 : 0 < Y := by omega
  rw [ht, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (a := ∑ c ∈ _, _) ((sum_le_card_nsmul _ _ (Y ^ T) fun c hc =>
    Nat.pow_le_pow_right Y0 (mem_filter.1 hc).2).trans_lt (by
      rw [smul_eq_mul, pow_succ']; exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity))),
    ← Nat.mod_eq_of_lt hle, card_eq_sum_ones]
  refine Nat.ModEq.sum fun c _ => ?_
  simpa using (((Nat.modEq_iff_dvd' Y0).2 dvd_rfl).pow (∑ i, (c i).natAbs ^ 2))

variable {K : Type*} [CommRing K] [Algebra ℝ K]
theorem nc_le (k T s Y : ℕ) (P : Neg (2 ^ k) K) (hY : (2 * s + 1) ^ 2 ^ k < Y - 1) (t : ℝ) (h1 : t < T + 1)
    (h2 : T < (s + 1) ^ 2) : nc P √t ≤ count k T s Y := by
  rw [← count_eq k T s Y hY, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (bZ P).equivFun (fun c hc => ?_) (bZ P).equivFun.injective.injOn
  have a : ∑ i, P.b.repr c i ^ 2 < T + 1 := by
    rcases le_total t 0 with t0 | t0
    · have := sqrt_eq_zero'.1 (le_antisymm (le_trans hc (sqrt_eq_zero'.2 t0).le) (sqrt_nonneg _))
      exact this.trans_lt (by positivity)
    · exact ((sqrt_le_sqrt_iff t0).1 hc).trans_lt h1
  simp only [← bZ_cast] at a
  have b : ∑ i, ((bZ P).repr c i).natAbs ^ 2 < T + 1 := by
    zify; simp only [sq_abs]; exact_mod_cast a
  refine mem_coe.2 (mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, Nat.le_of_lt_succ b⟩)
  have := (single_le_sum (f := fun i => ((bZ P).repr c i).natAbs ^ 2) (fun _ _ => Nat.zero_le _)
    (mem_univ i)).trans_lt (b.trans_le h2)
  have := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) this
  simp only [Module.Basis.equivFun_apply, mem_Icc]; omega
end count

theorem oneAddE_le {b : ℝ} (h0 : 0 < b) (h1 : b ≤ 1) : oneAddE b ≤ 1 + 1 / 2 ^ 20 := by
  refine (oneAddE_mono h0 h1).trans ?_
  have hx : exp (-(2 * π ^ 2 / 1 ^ 2)) ≤ 1 / 2 ^ 22 := by
    have : exp (-(2 * π ^ 2 / 1 ^ 2)) ≤ exp (-((18 : ℕ) * 1)) := exp_le_exp.2 (by push_cast; nlinarith [pi_gt_three])
    rw [exp_neg, exp_neg, exp_nat_mul] at this
    rw [exp_neg]
    refine this.trans ((inv_le_comm₀ (by positivity) (by positivity)).2 ?_)
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 18)
  have c0 : (0 : ℝ) < 2 * π ^ 2 / 1 ^ 2 := by positivity
  unfold oneAddE
  generalize 2 * π ^ 2 / 1 ^ 2 = c at *
  have g : HasSum (fun n : ℕ => (1 / 2 ^ 22 : ℝ) * (1 / 2) ^ n) (1 / 2 ^ 22 * 2) := hasSum_geometric_two.mul_left _
  have le : ∀ n : ℕ, exp (-c * ((n : ℝ) + 1) ^ 2) ≤ 1 / 2 ^ 22 * (1 / 2) ^ n := fun n => by
    have : exp (-c * ((n : ℝ) + 1) ^ 2) ≤ exp (-c) * exp (-c) ^ n := by
      rw [← exp_nat_mul, ← exp_add]; refine exp_le_exp.2 ?_
      have : (0 : ℝ) ≤ n := by positivity
      nlinarith [mul_nonneg c0.le this, mul_nonneg (mul_nonneg c0.le this) this]
    exact this.trans (by gcongr; exact hx.trans (by norm_num))
  have s : Summable fun n : ℕ => exp (-c * ((n : ℝ) + 1) ^ 2) :=
    .of_nonneg_of_le (fun _ => (exp_pos _).le) le g.summable
  have b := s.tsum_le_tsum le g.summable
  rw [g.tsum_eq] at b
  rw [tsum_of_add_one_of_neg_add_one (by simpa using s) (by simpa [neg_sq, -neg_add_rev] using s)]
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_neg, neg_sq]
  norm_num at b ⊢; linarith

/-- a type of row as in the table: D, m and 10⁴ times the bound -/
abbrev Entry := ℕ+ × ℕ+ × ℚ
def Entry.β (e : Entry) : ℚ := e.2.2 / 10 ^ 4
def Entry.ty (e : Entry) (word : Bool) : RowType := ⟨word, false, e.1, e.2.1, e.β⟩

/-- a line of the tables of Section F.1. The block t₂ has the word rows for v and w and the rows more. -/
structure Table where
  cls : ℕ
  n : ℕ
  M : ℕ
  nstar : ℕ
  sz : ℚ
  τ2 : ℚ
  B2 : ℚ
  key : Entry
  word : Entry
  more : List (Bool × Entry)
  edge : Entry

def Table.t2 (t : Table) : List (Bool × Entry) := (true, t.word) :: (true, t.word) :: t.more
def Table.T (t : Table) : ℚ := (if t.nstar = 17 then 4 else 8 / 3) * t.τ2
def Table.Bq (t : Table) : ℚ := (if t.nstar = 17 then 17 / 8 else 9 / 4) * t.B2

variable {d : ℕ} {K : Type} [CommRing K] [Algebra ℝ K] {F : Type} [Field F]
noncomputable def Table.scheme (t : Table) {P : Neg d K} (g : P.R) (φ : P.R →+* F) : Scheme P F where
  q := q
  lift := Function.surjInv Ideal.Quotient.mk_surjective
  g := g
  φ := φ
  n := t.n
  M := t.M
  key := t.key.ty false
  sz := t.sz
  τ := √t.τ2
  B := √t.B2
  nstar := t.nstar
  τ' := if t.nstar = 17 then 2 * √t.τ2 else Rk 4 * √t.τ2
  B' := if t.nstar = 17 then Rk 17 * √t.B2 else Rk 9 * √t.B2
  M2 := t.more.length + 2
  ty i := (t.t2.get i).2.ty (t.t2.get i).1
  iv := 0
  iw := 1
  edge := t.edge.ty true
  cls := t.cls

/-- rational bounds on δ⁰ and δ' -/
def Table.r0 (t : Table) (k : ℕ) : ℚ :=
  (4 * 3.1415926536 * 2.7182818286 * t.Bq / ((t.n + t.M) * 2 ^ (k + 1))) ^ ((t.n + t.M) * 2 ^ k) *
    t.sz ^ (t.n * 2 ^ (k + 1)) * t.key.β ^ (t.M * 2 ^ (k + 1)) * (1 + 1 / 2 ^ 20) ^ ((t.n + t.M) * 2 ^ (k + 1))
def Table.r1 (t : Table) (k : ℕ) (b : ℚ) : ℚ :=
  2 * (1 + 2.8285 / 13453.25 * (b * t.sz)) ^ (t.n * 2 ^ (k + 1)) *
    (1 + 2.8285 * 13453.26 * b * t.key.β) ^ (t.M * 2 ^ (k + 1)) / 13453.25 ^ (t.M * 2 ^ (k + 1))

/-- the rational inequalities, with a ≥ τ', b ≥ B', m ≥ √M, the box [-s, s], 13453.25 < √q < 13453.26, √8 < 2.8285,
π < 3.1415926536 and e < 2.7182818286 -/
def Table.check (t : Table) (k : ℕ) (a b m : ℚ) (s : ℕ) : Bool :=
  let d := 2 ^ (k + 1); let d0 := (t.n + t.M) * d; let sf := t.key.β
  decide ((t.nstar = 17 ∨ t.nstar = 165) ∧ 0 < t.n ∧ 0 < t.sz ∧ 0 < sf ∧ 0 < t.B2 ∧ 1 ≤ t.T ∧ t.T < q ∧
    2 * t.Bq * sf ^ 2 < 1 ∧ 4 * t.T * t.Bq * t.sz ^ 2 < q ^ 2 ∧ (∀ e ∈ t.t2, 0 < e.2.β) ∧ 0 < t.edge.β ∧
    4 * a * t.word.β < 1 ∧ 4 * a * t.edge.β < 1 ∧ t.cls ≤ 2 ^ 11 ∧ 0 < a ∧ t.T ≤ a ^ 2 ∧ 0 < b ∧ t.Bq ≤ b ^ 2 ∧
    d0 ≤ t.Bq * min t.sz (q * sf) ^ 2 ∧ ⌊t.T⌋₊ < (s + 1) ^ 2 ∧ (2 * s + 1) ^ d < 2 ^ (7 * d) - 1 ∧
    t.r0 k + t.r1 k b ≤ 1 / 2 ^ 131 ∧
    (count (k + 1) ⌊t.T⌋₊ s (2 ^ (7 * d)) * (d0 + 1) / (2 * d) : ℚ) ^ 2 * ∏ i : Fin (t.more.length + 2),
      3.1415926536 ^ 2 ^ k / (2 ^ k).factorial * (4 * a * (t.t2.get i).2.β + d / (2 * 13453.25)) ^ d ≤ 1 / 2 ^ 132 ∧
    0 < t.M ∧ 0 < m ∧ t.M ≤ m ^ 2 ∧ t.M * d ≤ 60 ^ 2 ∧ count (k + 1) ⌊t.T⌋₊ s (2 ^ (7 * d)) *
      ((1 / 2) ^ ((t.n + t.M) * 2 ^ k) * t.r0 k + t.r1 k b + 3.1415926536 ^ (t.M * 2 ^ k) / (t.M * 2 ^ k).factorial *
        (b * sf + d * a * m / (2 * (t.key.1 : ℕ)) + 60 / (2 * q)) ^ (t.M * d)) ≤ 1 / 2 ^ 938)

theorem Table.sound (t : Table) (k : ℕ) (a b m : ℚ) (s : ℕ) (h : t.check k a b m s = true) {P : Neg (2 ^ (k + 1)) K}
    {g : P.R} {φ : P.R →+* F} (hφ : IsQuot P g φ) (p : ℕ) [CharP F p] (h1 : p.Coprime q) (h2 : 2 ^ 64 < p) :
    (t.scheme g φ).Valid ∧ (t.scheme g φ).δA ≤ 1 / 2 ^ 131 ∧ (t.scheme g φ).δ2 (t.scheme g φ).ty ≤ 1 / 2 ^ 132 ∧
    (0 < t.M ∧ (t.scheme g φ).δop ≤ 1 / 2 ^ 938) ∧ nc P (t.scheme g φ).τ' ≤ count (k + 1) ⌊t.T⌋₊ s (2 ^ (7 * 2 ^ (k + 1))) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23,
    c24, c25, c26, c27, c28⟩ := of_decide_eq_true h
  have eτ : (t.scheme g φ).τ' = √t.T := by
    simp only [scheme, Table.T, Rk]
    split_ifs <;> push_cast <;> rw [sqrt_mul (by norm_num)] <;> congr 1
    · rw [eq_comm, sqrt_eq_iff_eq_sq] <;> norm_num
    · norm_num
  have eB : (t.scheme g φ).B' = √t.Bq := by
    simp only [scheme, Table.Bq, Rk]
    split_ifs <;> push_cast <;> rw [sqrt_mul (by norm_num)] <;> congr 2 <;> norm_num
  have Bq0 : 0 < t.Bq := by unfold Table.Bq; split_ifs <;> positivity
  rify at c3 c4 c6 c7 c8 c9 c11 c12 c13 c15 c16 c17 c18 c19 c22 c23 c25 c26 c27 c28 Bq0
  have ha : √(t.T : ℝ) ≤ a := sqrt_le_iff.2 ⟨c15.le, c16⟩
  have hb : √(t.Bq : ℝ) ≤ b := sqrt_le_iff.2 ⟨c17.le, c18⟩
  have q1 : 13453.25 ≤ √(180990077 : ℝ) := le_sqrt_of_sq_le (by norm_num)
  have q2 : √(180990077 : ℝ) ≤ 13453.26 := sqrt_le_iff.2 (by norm_num)
  have q3 : √(8 : ℝ) ≤ 2.8285 := sqrt_le_iff.2 (by norm_num)
  have hπ : π ≤ 3.1415926536 := pi_lt_d20.le.trans (by norm_num)
  have pos : ∀ i, (0 : ℝ) < (t.t2.get i).2.β := fun i => by exact_mod_cast c10 _ (List.get_mem _ i)
  have w0 : (0 : ℝ) < t.word.β := pos ⟨0, by simp [t2]⟩
  have hn : (nc P √t.T : ℝ) ≤ count (k + 1) ⌊t.T⌋₊ s (2 ^ (7 * 2 ^ (k + 1))) := by
    exact_mod_cast nc_le _ _ _ _ P c21 _ (by exact_mod_cast Nat.lt_floor_add_one t.T) c20
  have hv : ∀ n, 0 < n → vol (n * 2 ^ (k + 1)) = π ^ (n * 2 ^ k) / (n * 2 ^ k).factorial := fun n n0 => by
    have : Nonempty (Fin (n * 2 ^ (k + 1))) := ⟨⟨0, by positivity⟩⟩
    rw [vol, InnerProductSpace.volume_closedBall_of_dim_even (k := n * 2 ^ k) (by simp [pow_succ']; ring)]
    simp [ENNReal.toReal_ofReal, show 0 ≤ π ^ (n * 2 ^ k) / (n * 2 ^ k).factorial by positivity]
  have E0 : ∀ b, 0 ≤ oneAddE b := fun b => tsum_nonneg fun _ => (exp_pos _).le
  have h0 : (t.scheme g φ).δ0 ≤ t.r0 k := by
    have D0 : (0 : ℝ) < (t.n + t.M) * 2 ^ (k + 1) := by positivity
    have m0 : (0 : ℝ) < min (t.sz : ℝ) (q * t.key.β) := by positivity
    rw [Params.δ0, eB, r0]
    change √(_ / ((t.n + t.M) * 2 ^ (k + 1) : ℕ)) ^ ((t.n + t.M) * 2 ^ (k + 1)) * (t.sz : ℝ) ^ (t.n * _) *
      (t.key.β : ℝ) ^ (t.M * _) * oneAddE (1 / (_ * min (t.sz : ℝ) (q * t.key.β) / √((t.n + t.M) * 2 ^ (k + 1) : ℕ))) ^
      ((t.n + t.M) * 2 ^ (k + 1)) ≤ _
    push_cast
    have E := oneAddE_le (b := 1 / (√t.Bq * min (t.sz : ℝ) (q * t.key.β) / √((t.n + t.M) * 2 ^ (k + 1))))
      (by positivity) (by
        rw [div_le_one (by positivity), one_le_div (by positivity)]
        refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [mul_pow, sq_sqrt Bq0.le]; exact c19)
    rw [sq_sqrt Bq0.le, show (t.n + t.M) * 2 ^ (k + 1) = 2 * ((t.n + t.M) * 2 ^ k) by ring, pow_mul (√_),
      sq_sqrt (by positivity)]
    have := exp_one_lt_d9.le
    gcongr
    exacts [pow_nonneg (E0 _) _, E0 _, E]
  have h1' : (t.scheme g φ).δ' ≤ t.r1 k b := by
    rw [Params.δ', eB, r1]
    change 2 * (1 + √(8 / q) * (_ * t.sz)) ^ (t.n * _) * (1 + √(8 * q) * _ * t.key.β) ^ (t.M * _) / √q ^ (t.M * _) ≤ _
    push_cast
    rw [sqrt_div (x := 8) (by norm_num), sqrt_mul (x := 8) (by norm_num)]
    gcongr
  refine ⟨⟨⟨⟨k, rfl⟩, primes.1, sizes.1, Function.surjInv_eq _, hφ, fun z => ?_, rfl, c2, ?_, c3, c4, ?_, ?_, ?_, ?_, ?_⟩,
    fun i => ⟨rfl, pos i⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, c14, by rwa [ringChar.eq F p]⟩, ?_, ?_, ⟨c24, ?_⟩,
    by rw [eτ]; exact_mod_cast hn⟩
  · have := h1.eq_one_of_dvd ((CharP.cast_eq_zero_iff F p q).1 z)
    omega
  · rcases c1 with c | c <;> simp [scheme, c]
  · rw [eB]; positivity
  · rw [eB]
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [mul_pow, mul_pow, sq_sqrt (by norm_num), sq_sqrt Bq0.le, one_pow]; exact c8
  · rw [eτ]; exact one_le_sqrt.2 c6
  · rw [eτ]; exact sqrt_lt_sqrt (by linarith) c7
  · rw [eτ, eB]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt (by linarith), sq_sqrt Bq0.le, ← mul_assoc]
    exact lt_of_eq_of_lt (by norm_num; exact .inl rfl) c9
  · rw [eτ]; exact lt_of_le_of_lt (show 4 * _ * (t.word.β : ℝ) ≤ _ by gcongr) c12
  · rw [eτ]; exact lt_of_le_of_lt (show 4 * _ * (t.word.β : ℝ) ≤ _ by gcongr) c12
  · rw [eτ]; exact lt_of_le_of_lt (show 4 * _ * (t.edge.β : ℝ) ≤ _ by gcongr) c13
  · exact (add_le_add h0 h1').trans c22
  · refine le_trans ?_ c23
    have hv := hv 1 one_pos
    simp only [one_mul] at hv
    rw [Params.δ2, Params.n1, eτ, hv]
    change (_ * ((t.n + t.M : ℝ) * _ + 1) / _) ^ 2 * ∏ i : Fin (t.more.length + 2),
      _ * (4 * _ * ((t.t2.get i).2.β : ℝ) + _ / (2 * √q)) ^ _ ≤ _
    push_cast
    have le : ∀ β : ℝ, 0 < β → 0 ≤ π ^ 2 ^ k / (2 ^ k).factorial * (4 * √t.T * β + 2 ^ (k + 1) / (2 * √180990077)) ^ 2 ^ (k + 1) ∧
        π ^ 2 ^ k / (2 ^ k).factorial * (4 * √t.T * β + 2 ^ (k + 1) / (2 * √180990077)) ^ 2 ^ (k + 1) ≤
        3.1415926536 ^ 2 ^ k / (2 ^ k).factorial * (4 * a * β + 2 ^ (k + 1) / (2 * 13453.25)) ^ 2 ^ (k + 1) :=
      fun β _ => ⟨by positivity, by gcongr⟩
    exact mul_le_mul (by gcongr) (prod_le_prod₀ (fun i _ => (le _ (pos i)).1) fun i _ => (le _ (pos i)).2)
      (prod_nonneg fun i _ => (le _ (pos i)).1) (by positivity)
  · refine le_trans ?_ c28
    have hm : √(t.M : ℝ) ≤ m := sqrt_le_iff.2 ⟨c25.le, c26⟩
    have hm' : √(t.M * 2 ^ (k + 1) : ℝ) ≤ 60 := sqrt_le_iff.2 ⟨by norm_num, c27⟩
    have d0 : 0 ≤ (t.scheme g φ).δ0 := by
      have := E0; rw [Params.δ0]; exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg c3.le _))
        (pow_nonneg c4.le _)) (pow_nonneg (E0 _) _)
    have d1 : 0 ≤ (t.scheme g φ).δ' := by
      rw [Params.δ', eB]
      change 0 ≤ 2 * (1 + _ * (_ * (t.sz : ℝ))) ^ _ * (1 + _ * _ * (t.key.β : ℝ)) ^ _ / _
      positivity
    rw [Params.δop, eτ, eB]
    change _ * (√(1 / 2) ^ ((t.n + t.M) * 2 ^ (k + 1)) * _ + _ + vol (t.M * _) * (_ * (t.key.β : ℝ) +
      _ * _ * √(t.M : ℝ) / (2 * (t.key.1 : ℕ)) + √(t.M * _) / (2 * q)) ^ (t.M * _)) ≤ _
    rw [hv _ c24, show (t.n + t.M) * 2 ^ (k + 1) = 2 * ((t.n + t.M) * 2 ^ k) by ring, pow_mul (√_),
      sq_sqrt (by norm_num)]
    push_cast
    gcongr

def set2 : Table := ⟨2, 9, 11, 165, 2299.5, 492, 2715, (333062, 16856, 0.30476), (129387, 5733, 9.935), [],
  (15268, 829, 68.74)⟩
def set3 : Table := ⟨3, 9, 12, 165, 2427.8, 331, 2851, (137760, 7888, 0.57934), (67683, 3947, 14.84), [],
  (10229, 699, 83.78)⟩
def set5 : Table := ⟨5, 18, 27, 17, 5081.7, 594, 3055, (123953, 5588, 0.85957), (158388, 4472, 11.78),
  [(false, 670943, 18940, 2.780)], (17165, 1031, 51.09)⟩
def set8 : Table := ⟨8, 18, 27, 17, 4986.6, 594, 3055, (122861, 5531, 0.87047), (141874, 4478, 11.78),
  [(false, 600990, 18966, 2.782)], (16266, 1033, 51.11)⟩
def set16 : Table := ⟨16, 18, 27, 17, 6150.8, 543, 3055, (138016, 6499, 0.75685), (128299, 4690, 12.71),
  [(false, 545068, 19922, 2.992)], (14399, 1116, 53.45)⟩
def set2a : Table := ⟨2, 9, 12, 165, 2535.3, 348, 2849, (142643, 8085, 0.56115), (25980, 1467, 36.07),
  [(true, 25980, 1467, 36.07)], (11173, 630, 81.72)⟩
def set5a : Table := ⟨5, 18, 27, 17, 4995.9, 629, 3055, (126274, 5456, 0.86936), (61217, 2651, 19.65),
  [(true, 61217, 2651, 19.65), (false, 265739, 11508, 4.494)], (19851, 856, 49.64)⟩

/-- the set meets the conditions of Sections A to C, δ_A ≤ 2^-131, δ₂ ≤ 2^-132, δ_op ≤ 2^-938 and n_c ≤ 2^b -/
def Good [NeZero d] {P : Neg d K} (sp : Scheme P F) (b : ℕ) : Prop :=
  sp.Valid ∧ sp.δA ≤ 1 / 2 ^ 131 ∧ sp.δ2 sp.ty ≤ 1 / 2 ^ 132 ∧ (0 < sp.M ∧ sp.δop ≤ 1 / 2 ^ 938) ∧
    nc P sp.τ' ≤ 2 ^ b

theorem Table.good (t : Table) (k : ℕ) (a b m : ℚ) (s n : ℕ) (h : t.check k a b m s = true)
    (hn : count (k + 1) ⌊t.T⌋₊ s (2 ^ (7 * 2 ^ (k + 1))) ≤ 2 ^ n) {P : Neg (2 ^ (k + 1)) K} {g : P.R} {φ : P.R →+* F}
    (hφ : IsQuot P g φ) (p : ℕ) [CharP F p] (h1 : p.Coprime q) (h2 : 2 ^ 64 < p) : Good (t.scheme g φ) n :=
  let ⟨x, y, z, u, w⟩ := t.sound k a b m s h hφ p h1 h2
  ⟨x, y, z, u, w.trans hn⟩

theorem sets128 {P : Neg 128 K} {φ : P.R →+* ZMod pA} (h : IsQuot P (gA P) φ) :
    Good (set2.scheme (gA P) φ) 473 ∧ Good (set3.scheme (gA P) φ) 436 ∧ Good (set2a.scheme (gA P) φ) 441 :=
  ⟨set2.good 6 36.221542 78.158494 3.3167 36 _ (by decide +kernel) (by decide +kernel) h pA sizes.2.1.1 sizes.2.2.1.1,
   set3.good 6 29.709707 80.092135 3.4642 29 _ (by decide +kernel) (by decide +kernel) h pA sizes.2.1.1 sizes.2.2.1.1,
   set2a.good 6 30.463093 80.064038 3.4642 30 _ (by decide +kernel) (by decide +kernel) h pA sizes.2.1.1 sizes.2.2.1.1⟩
theorem sets64 {P : Neg 64 K} {φ : P.R →+* ZMod pB} (h : IsQuot P (gB P) φ) :
    Good (set5.scheme (gB P) φ) 295 ∧ Good (set8.scheme (gB P) φ) 295 ∧ Good (set5a.scheme (gB P) φ) 297 :=
  ⟨set5.good 5 48.744231 80.572173 5.1962 48 _ (by decide +kernel) (by decide +kernel) h pB sizes.2.1.2.1 sizes.2.2.1.2.1,
   set8.good 5 48.744231 80.572173 5.1962 48 _ (by decide +kernel) (by decide +kernel) h pB sizes.2.1.2.1 sizes.2.2.1.2.1,
   set5a.good 5 50.159745 80.572173 5.1962 50 _ (by decide +kernel) (by decide +kernel) h pB sizes.2.1.2.1 sizes.2.2.1.2.1⟩
theorem set64sq {P : Neg 64 K} {φ : P.R →+* FC} (h : IsQuot P (gC P) φ) : Good (set16.scheme (gC P) φ) 290 :=
  set16.good 5 46.604721 80.572173 5.1962 46 _ (by decide +kernel) (by decide +kernel) h pC sizes.2.1.2.2 sizes.2.2.1.2.2

section bounds
variable [NeZero d] [Finite F] {P : Neg d K}

theorem le_two_rpow (n : ℕ) {x : ℝ} (hx : x ^ 5 * 2 ^ n ≤ 1) : x ≤ 2 ^ (-(n / 5) : ℝ) := by
  refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_
  rw [← rpow_natCast (2 ^ _), ← rpow_mul (by norm_num), show -(n / 5 : ℝ) * (5 : ℕ) = -n by push_cast; ring,
    rpow_neg (by norm_num), rpow_natCast, ← one_div, le_div_iff₀ (by positivity)]
  exact hx
theorem ratio_le (n a : ℕ) (h : a ^ 5 * 2 ^ n ≤ Nat.card F ^ 5) : (a / Nat.card F : ℝ) ≤ 2 ^ (-(n / 5) : ℝ) := by
  have c0 : (0 : ℝ) < Nat.card F := by exact_mod_cast Nat.card_pos
  refine le_two_rpow n ?_
  rw [div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]; exact_mod_cast h
theorem pow_le (n a : ℕ) (h : n ≤ 5 * a) : (1 / 2 ^ a : ℝ) ≤ 2 ^ (-(n / 5) : ℝ) := by
  refine le_two_rpow n ?_
  rw [one_div_pow, ← pow_mul, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
  exact pow_le_pow_right₀ (by norm_num) (by omega)
omit [Finite F] in
theorem Good.setup {sp : Scheme P F} {b} (h : Good sp b) : 1 / 2 ^ 133 + sp.δA ≤ 2 ^ (-130 : ℝ) := by
  rw [rpow_neg (by norm_num), show (130 : ℝ) = (130 : ℕ) by norm_num, rpow_natCast]
  have := h.2.1; norm_num at this ⊢; linarith
theorem Good.ε {sp : Scheme P F} {b} (h : Good sp b) (a : ℕ) (ha : sp.nstar = a + 1)
    (hN : a ^ 5 * 2 ^ 646 ≤ Nat.card F ^ 5) : sp.ε ≤ 2 ^ (-129.2 : ℝ) := by
  rw [show (-129.2 : ℝ) = -((646 : ℕ) / 5) by norm_num]
  exact max_le (h.2.2.1.trans (pow_le _ _ (by norm_num))) (by simpa [ha] using ratio_le 646 a hN)

/-- every attacker on the scheme of Section C.2 with Q classical queries wins with probability at most β Q -/
def Bound (sp : Scheme P F) (β : ℕ → ℝ) : Prop :=
  ∀ (Dg Msg : Type) [Finite Dg] (nw : ℕ) (G : Generator F (Set.Ico (-2 ^ 51 : ℤ) (2 ^ 51)) 52 nw)
    (H0 : Oracle sp (Bits 568) Dg Msg) (Dom : Finset (Query sp (Bits 568) Dg Msg)) (Q : ℕ)
    (T : Setup sp 52 nw → Alg _ _ (Output sp (Bits 568) Dg Msg)), (∀ s, (T s).Within Dom Q (Output.Reads s.1)) →
    dens {p : Setup sp 52 nw × Oracles H0 Dom | ((T p.1).run p.2.1).Wins p.1.1 (G.Commits p.1.2) p.2.1} ≤ β Q

/-- the same with hidden assets -/
def BoundAssets (sp : Assets.AScheme P F) (β : ℕ → ℝ) : Prop :=
  ∀ (Dg Msg : Type) [Finite Dg] (nw : ℕ) (G : Generator F Assets.range 84 nw)
    (H0 : Assets.OracleA sp (Bits 600) Dg Msg) (Dom : Finset (Assets.QueryA sp (Bits 600) Dg Msg)) (Q : ℕ)
    (T : Setup sp.toScheme 84 nw → Alg _ _ (Assets.Output sp (Bits 600) Dg Msg)),
    (∀ s, (T s).Within Dom Q (Assets.Output.Reads s.1)) →
    dens {p : Setup sp.toScheme 84 nw × Oracles H0 Dom |
      ((T p.1).run p.2.1).Wins p.1.1 (G.Commits p.1.2) p.2.1} ≤ β Q

open Tied in
/-- the same with 256-bit digests and a further form of close, given by Ver's queries and the winning event -/
def BoundTied {k0 : Type} [Field k0] [Algebra k0 F] (sp : TScheme P F k0) (Msg : Type) {α : Type}
    (Reads : (Fin sp.M → sp.Vec) → OracleT sp (Bits 568) (Bits 256) Msg → α → QueryT sp (Bits 568) (Bits 256) Msg → Prop)
    (Wins : (Fin sp.M → sp.Vec) → (Bits 568 → ℤ → F → Prop) → OracleT sp (Bits 568) (Bits 256) Msg → α → Prop)
    (β : ℕ → ℝ) : Prop :=
  ∀ (nw : ℕ) (G : Generator F (Set.Ico (-2 ^ 51 : ℤ) (2 ^ 51)) 52 nw) (H0 : OracleT sp (Bits 568) (Bits 256) Msg)
    (Dom : Finset (QueryT sp (Bits 568) (Bits 256) Msg)) (Q : ℕ) (T : Setup sp.toScheme 52 nw → Alg _ _ _),
    (∀ s, (T s).Within Dom Q (orReads Reads s.1)) →
    dens {p : Setup sp.toScheme 52 nw × Oracles H0 Dom |
      orWins Wins p.1.1 (G.Commits p.1.2) p.2.1 ((T p.1).run p.2.1)} ≤ β Q

theorem Good.bound {sp : Scheme P F} {b} (h : Good sp b) (a : ℕ) (ha : sp.nstar = a + 1)
    (hN : a ^ 5 * 2 ^ 646 ≤ Nat.card F ^ 5) : Bound sp fun Q => 2 ^ (-130 : ℝ) + Q * 2 ^ (-129.2 : ℝ) :=
  fun _ _ _ _ G H0 Dom Q T hT => (balance h.1 G H0 Dom Q T hT).trans
    (add_le_add h.setup (mul_le_mul_of_nonneg_left (h.ε a ha hN) (by positivity)))

theorem Good.boundAssets {sp : Assets.AScheme P F} {b} (h : Good sp.toScheme b) (hv : sp.Valid) (a : ℕ)
    (ha : max (2 * sp.nstar - 2 : ℝ) (sp.cls + sp.nA - 1) = a) (hN : a ^ 5 * 2 ^ 641 ≤ Nat.card F ^ 5) :
    BoundAssets sp fun Q => 2 ^ (-130 : ℝ) + Q * 2 ^ (-128.2 : ℝ) :=
  fun _ _ _ _ G H0 Dom Q T hT => (Assets.balance hv G H0 Dom Q T hT).trans
    (add_le_add h.setup (mul_le_mul_of_nonneg_left (by
      rw [show (-128.2 : ℝ) = -((641 : ℕ) / 5) by norm_num]
      exact max_le (h.2.2.1.trans (pow_le _ _ (by norm_num))) (ha ▸ ratio_le 641 a hN)) (by positivity)))

/-- the ties' term n_L³/(6 N⁸) is below 2^-200, and so below the maximum -/
theorem Good.tied {k0 : Type} [Field k0] [Algebra k0 F] {sp : Tied.TScheme P F k0} {b} (h : Good sp.toScheme b)
    (h1 : sp.nstar = 16 + 1) (h2 : sp.T0 = 4) (hN : 16 ^ 5 * 2 ^ 646 ≤ Nat.card F ^ 5)
    (ht : (2 ^ b) ^ 3 * 2 ^ 200 ≤ (2 * d) ^ 3 * (6 * Nat.card F ^ 8)) (Q : ℕ) :
    1 / 2 ^ 133 + sp.δA + (Q * sp.ε + Q ^ 2 / Nat.card (Bits 256)) ≤
      2 ^ (-130 : ℝ) + Q * 2 ^ (-129.2 : ℝ) + Q ^ 2 / 2 ^ 256 := by
  have c0 : (0 : ℝ) < Nat.card F := by exact_mod_cast Nat.card_pos
  have d0 : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have e : ∀ n, (Nat.card (Bits n) : ℝ) = 2 ^ n := fun n => by simp
  have : sp.ε ≤ 2 ^ (-129.2 : ℝ) := max_le (h.ε 16 h1 hN) (by
    rw [show (-129.2 : ℝ) = -((646 : ℕ) / 5) by norm_num]
    refine le_trans ?_ (pow_le _ 200 (by norm_num))
    rw [Params.nL, h2, div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h.2.2.2.2 3)).trans ht)
  have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg Q)
  have := h.setup
  rw [e]; linarith
end bounds

/-- Theorem 1 at the sets of classes 2, 3 and 5, in ℝ[X]/(X^d+1) with the page's g, q and F -/
theorem balance_2_3_5 :
    (∃ φ : _ →+* ZMod pA, IsQuot (std 128) (gA _) φ ∧
      Bound (set2.scheme (gA _) φ) (fun Q => 2 ^ (-130 : ℝ) + Q * 2 ^ (-129.2 : ℝ)) ∧
      Bound (set3.scheme (gA _) φ) fun Q => 2 ^ (-130 : ℝ) + Q * 2 ^ (-129.2 : ℝ)) ∧
    ∃ φ : _ →+* ZMod pB, IsQuot (std 64) (gB _) φ ∧
      Bound (set5.scheme (gB _) φ) fun Q => 2 ^ (-130 : ℝ) + Q * 2 ^ (-129.2 : ℝ) :=
  ⟨(fieldA _).imp fun _ h => ⟨h, (sets128 h).1.bound 164 rfl (by rw [Nat.card_zmod]; decide +kernel),
      (sets128 h).2.1.bound 164 rfl (by rw [Nat.card_zmod]; decide +kernel)⟩,
    (fieldB _).imp fun _ h => ⟨h, (sets64 h).1.bound 16 rfl (by rw [Nat.card_zmod]; decide +kernel)⟩⟩

/-- Theorem 4 at the two sets with assets, whose third row of t₂ holds α, for n_A = 16 -/
theorem balance_assets :
    (∃ φ : _ →+* ZMod pA, IsQuot (std 128) (gA _) φ ∧ BoundAssets ⟨set2a.scheme (gA _) φ, (2 : Fin 3), 16⟩
      fun Q => 2 ^ (-130 : ℝ) + Q * 2 ^ (-128.2 : ℝ)) ∧
    ∃ φ : _ →+* ZMod pB, IsQuot (std 64) (gB _) φ ∧ BoundAssets ⟨set5a.scheme (gB _) φ, (2 : Fin 4), 16⟩
      fun Q => 2 ^ (-130 : ℝ) + Q * 2 ^ (-128.2 : ℝ) :=
  ⟨(fieldA _).imp fun _ h => ⟨h, (sets128 h).2.2.boundAssets ⟨(sets128 h).2.2.1, (sets128 h).2.2.1.v⟩ 328
      (by norm_num [Table.scheme, set2a]) (by rw [Nat.card_zmod]; decide +kernel)⟩,
    (fieldB _).imp fun _ h => ⟨h, (sets64 h).2.2.boundAssets ⟨(sets64 h).2.2.1, (sets64 h).2.2.1.v⟩ 32
      (by norm_num [Table.scheme, set5a]) (by rw [Nat.card_zmod]; decide +kernel)⟩⟩

/-- the type of the list rows in classes 8 and 16 -/
noncomputable def listType : RowType := ⟨true, true, 128, 5, 0.2499⟩

open Tied in
/-- Theorems 5 and 6 at the sets of classes 8 and 16, with T₀ = 4, for every layout of pads and blinders on the
list rows -/
theorem balance_8_16 (Msg : Type) :
    (∃ φ : _ →+* ZMod pB, IsQuot (std 64) (gB _) φ ∧ ∀ rows name pad blinder,
      BoundTied ⟨set8.scheme (gB _) φ, listType, 4, rows, name, pad, blinder⟩ Msg readsT winsT
        fun Q => 2 ^ (-130 : ℝ) + Q * 2 ^ (-129.2 : ℝ) + Q ^ 2 / 2 ^ 256) ∧
    ∃ φ : _ →+* FC, IsQuot (std 64) (gC _) φ ∧ ∀ rows name pad blinder,
      BoundTied ⟨set16.scheme (gC _) φ, listType, 4, rows, name, pad, blinder⟩ Msg
        (readsD (QuadraticAlgebra.basis _ _)) (winsD (QuadraticAlgebra.basis _ _))
        fun Q => 2 ^ (-130 : ℝ) + Q * 2 ^ (-129.2 : ℝ) + Q ^ 2 / 2 ^ 256 :=
  have l : listType.list = true ∧ listType.β < 1 / 4 := ⟨rfl, by norm_num [listType]⟩
  have c : Nat.card FC = pC ^ 2 := by rw [Nat.card_eq_fintype_card, card_FC]
  ⟨(fieldB _).imp fun _ h => ⟨h, fun _ _ _ _ _ G H0 Dom Q T hT =>
      (balance_ties ⟨(sets64 h).2.1.1, l⟩ G H0 Dom Q T hT).trans (Good.tied (sets64 h).2.1 rfl rfl
        (by rw [Nat.card_zmod]; decide +kernel) (by rw [Nat.card_zmod]; decide +kernel) Q)⟩,
    (fieldC _).imp fun _ h => ⟨h, fun _ _ _ _ _ G H0 Dom Q T hT =>
      (balance_digits _ ⟨(set64sq h).1, l⟩ (by ext <;> simp) G H0 Dom Q T hT).trans (Good.tied (set64sq h) rfl rfl
        (by rw [c]; decide +kernel) (by rw [c]; decide +kernel) Q)⟩⟩

#print axioms sets128
#print axioms sets64
#print axioms set64sq
#print axioms balance_2_3_5
#print axioms balance_assets
#print axioms balance_8_16
end FieldChallenge
