import Refine.GraupelFhe.Proof.Hom
/-! # The constants of the weights, and the size of short weights -/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Finset Graupel graupel_fhe Rust Result ControlFlow

/-- A pair of numbers as a + b θ. -/
def toPair (x : ℕ × ℕ) : PairRing := ⟨x.1, x.2⟩
def pairMul (x y : ℕ × ℕ) : ℕ × ℕ := ((x.1 * y.1 + 7 * (x.2 * y.2)) % 349707832321, (x.1 * y.2 + x.2 * y.1) % 349707832321)
theorem P4_eq : P4 = 349707832321 := by norm_num
theorem cast_mod (a : ℕ) : ((a % 349707832321 : ℕ) : ZMod P4) = a := by rw [← P4_eq, ZMod.natCast_mod]
theorem toPair_mul (x y : ℕ × ℕ) : toPair (pairMul x y) = toPair x * toPair y := by
  ext <;> simp only [toPair, pairMul, cast_mod, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> push_cast <;> ring
/-- A power by squaring, on the n low bits of the exponent. -/
def pairPow : ℕ → ℕ × ℕ → ℕ → ℕ × ℕ
  | 0, _, _ => (1, 0)
  | n + 1, x, e => if e % 2 = 0 then pairPow n (pairMul x x) (e / 2) else pairMul x (pairPow n (pairMul x x) (e / 2))
theorem toPair_pow (n : ℕ) (x : ℕ × ℕ) (e : ℕ) (h : e < 2 ^ n) : toPair (pairPow n x e) = toPair x ^ e := by
  induction n generalizing x e with
  | zero =>
    obtain rfl : e = 0 := by simpa using h
    ext <;> simp [pairPow, toPair, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  | succ n ih =>
    have h2 : e / 2 < 2 ^ n := by rw [pow_succ] at h; omega
    rw [pairPow]
    split_ifs with c
    · rw [ih _ _ h2, toPair_mul, ← pow_two, ← pow_mul]; congr 1; omega
    · rw [toPair_mul, ih _ _ h2, toPair_mul, ← pow_two, ← pow_mul, ← pow_succ']; congr 1; omega
def baseRoot : ℕ × ℕ := pairPow 80 (7, 1) (3 * 769 ^ 6 * 512)
theorem pairRoot_eq (e : ℕ) (h : e < 2 ^ 10) : pairRoot e = toPair (pairPow 10 baseRoot e) := by
  rw [toPair_pow _ _ _ h, baseRoot, toPair_pow _ _ _ (by norm_num)]
  rfl

theorem tp_four : fourthPower tp = ![-529061, -806786, -529061, -806786] := by decide +kernel
theorem tpBar_four : fourthPower tpBar = ![-806786, -529061, -806786, -529061] := by decide +kernel
theorem pairDelta_eq : pairDelta = 340837298064 := by
  rw [pairDelta, sum_congr rfl fun i _ => by rw [pairRoot_eq _ (by omega)]]
  decide +kernel
theorem cofactor_eq : keyRowCofactor = 1335847 := by
  rw [keyRowCofactor, sum_congr rfl fun i _ => by rw [pairRoot_eq _ (by omega)], tpBar_four]
  decide +kernel
theorem factor_eq : keyRowFactor = 117630092161 := by
  rw [keyRowFactor, ZMod.inv_eq_of_mul_eq_one _ _ (335202973561 : ZMod P4) (by decide +kernel)]
  decide +kernel
/-- The factor that the weights of a polynomial carry. -/
theorem over_inverse (c : ℕ) (h : c < 2) : (keyRowCofactor * keyRowFactor * pairDelta ^ c)⁻¹ =
    ((if c = 0 then 59973516873 else 238260624809 : ℕ) : ZMod P4) := by
  rw [cofactor_eq, factor_eq, pairDelta_eq]
  refine ZMod.inv_eq_of_mul_eq_one _ _ _ ?_
  interval_cases c <;> decide +kernel

/-! ## Short weights -/
def piRows : Fin 4 → Fin 4 → ℤ :=
  ![![529061, 0, -277725, -277725], ![277725, 806786, 0, 277725], ![-277725, -277725, 529061, 0], ![0, 277725, 277725, 806786]]
def cofactorRows : Fin 4 → Fin 4 → ℤ :=
  ![![806786, 0, 277725, 277725], ![-277725, 529061, 0, -277725], ![277725, 277725, 806786, 0], ![0, -277725, -277725, 529061]]
theorem across_tp (x : Zeta5) (a : Fin 4) : acrossMul (fourthPower tp) x a = ∑ i, piRows a i * x i := by
  have : ∀ a i, zeta5Mul (fourthPower tp) (Pi.single a 1) i = piRows a i := by rw [tp_four]; decide +kernel
  simp only [acrossMul, this]
theorem across_tpBar (x : Zeta5) (a : Fin 4) : acrossMul (fourthPower tpBar) x a = ∑ i, cofactorRows a i * x i := by
  have : ∀ a i, zeta5Mul (fourthPower tpBar) (Pi.single a 1) i = cofactorRows a i := by rw [tpBar_four]; decide +kernel
  simp only [acrossMul, this]
/-- Four weights, reduced modulo the fourth power of tp. -/
def shortOf (y : Zeta5) : Zeta5 := y - acrossMul (fourthPower tp) fun a => nearestP4 (acrossMul (fourthPower tpBar) y a)
theorem nearest_bounds (y : ℤ) : 2 * 349707832321 * nearestP4 y ≤ 2 * y + 349707832321 ∧
    2 * y + 349707832321 < 2 * 349707832321 * nearestP4 y + 2 * 349707832321 := by
  have : nearestP4 y = (2 * y + 349707832321) / (2 * 349707832321) := by rw [nearestP4, P4_eq]; rfl
  omega
theorem shortOf_bound (y : Zeta5) (a : Fin 4) : -2 ^ 21 ≤ shortOf y a ∧ shortOf y a ≤ 2 ^ 21 := by
  have h0 := nearest_bounds (acrossMul (fourthPower tpBar) y 0)
  have h1 := nearest_bounds (acrossMul (fourthPower tpBar) y 1)
  have h2 := nearest_bounds (acrossMul (fourthPower tpBar) y 2)
  have h3 := nearest_bounds (acrossMul (fourthPower tpBar) y 3)
  simp only [shortOf, Pi.sub_apply, across_tp, Fin.sum_univ_four]
  generalize nearestP4 (acrossMul (fourthPower tpBar) y 0) = n0 at *
  generalize nearestP4 (acrossMul (fourthPower tpBar) y 1) = n1 at *
  generalize nearestP4 (acrossMul (fourthPower tpBar) y 2) = n2 at *
  generalize nearestP4 (acrossMul (fourthPower tpBar) y 3) = n3 at *
  simp only [across_tpBar, Fin.sum_univ_four] at h0 h1 h2 h3
  simp only [cofactorRows, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2 h3
  fin_cases a <;> simp only [piRows, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] <;> constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-! ## The inverse transform along one odd prime -/
variable {p : ℕ} [Fact p.Prime]
theorem sum_of_image {r : ℕ} {ω : ZMod p} (hω : IsPrimitiveRoot ω r) (hr : 1 < r) (e : ℕ → ℕ)
    (h : (range (r - 1)).val.map (fun j => e j % r) = (Ico 1 r).val) : ∑ j ∈ range (r - 1), ω ^ e j = -1 := by
  have h1 : ∑ j ∈ range (r - 1), ω ^ e j = ∑ x ∈ Ico 1 r, ω ^ x := by
    rw [Finset.sum, Finset.sum, ← h, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun j _ => pow_eq_pow_mod _ hω.pow_eq_one)
  have h2 := hω.geom_sum_eq_zero hr
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)] at h2
  rw [h1]
  linear_combination h2
theorem axis_facts : ∀ r ∈ [5, 7, 11], ∀ k' < r - 1,
    (range (r - 1)).val.map (fun j => generator r ^ (j + k') % r) = (Ico 1 r).val ∧ ∀ k < r - 1,
      if k = k' then ∀ j < r - 1, (r - generator r ^ (j + k) % r + generator r ^ (j + k')) % r = 0 else
      (range (r - 1)).val.map (fun j => (r - generator r ^ (j + k) % r + generator r ^ (j + k')) % r) = (Ico 1 r).val := by
  decide +kernel
theorem axis_dual {r : ℕ} (hr : r ∈ [5, 7, 11]) (hp : 11 < p) {ω : ZMod p} (hω : IsPrimitiveRoot ω r) {k k' : ℕ} (hk : k < r - 1)
    (hk' : k' < r - 1) : ∑ j ∈ range (r - 1), inverseAxis r ω j k * ω ^ generator r ^ (j + k') = if k = k' then 1 else 0 := by
  have h1 : 1 < r ∧ r ≤ 11 := (by decide : ∀ r ∈ [5, 7, 11], 1 < r ∧ r ≤ 11) r hr
  have hu : (r : ZMod p) ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h); omega
  obtain ⟨f1, f2⟩ := axis_facts r hr k' hk'
  have f3 := f2 k hk
  have e (j : ℕ) : inverseAxis r ω j k * ω ^ generator r ^ (j + k') =
      (ω ^ (r - generator r ^ (j + k) % r + generator r ^ (j + k')) - ω ^ generator r ^ (j + k')) * (r : ZMod p)⁻¹ := by
    rw [inverseAxis, pow_add]; ring
  simp only [e]
  rw [← sum_mul, sum_sub_distrib, sum_of_image hω h1.1 _ f1]
  split_ifs at f3 ⊢ with c
  · rw [sum_congr rfl fun j hj => by rw [pow_eq_pow_mod _ hω.pow_eq_one, f3 j (mem_range.1 hj), pow_zero]]
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub h1.1.le, mul_one, Nat.cast_one, sub_neg_eq_add, sub_add_cancel,
      mul_inv_cancel₀ hu]
  · rw [sum_of_image hω h1.1 _ f3, sub_self, zero_mul]
theorem axis_collapse {r : ℕ} (hr : r ∈ [5, 7, 11]) (hp : 11 < p) {ω : ZMod p} (hω : IsPrimitiveRoot ω r) (g : ℕ → ZMod p) {k' : ℕ}
    (hk' : k' < r - 1) :
    ∑ j ∈ range (r - 1), (∑ k ∈ range (r - 1), inverseAxis r ω j k * g k) * ω ^ generator r ^ (j + k') = g k' := by
  simp only [sum_mul]
  rw [sum_comm, sum_congr rfl fun k hk => (show _ = g k * if k = k' then 1 else 0 by
    rw [← axis_dual hr hp hω (mem_range.1 hk) hk', mul_sum]; exact sum_congr rfl fun j _ => by ring)]
  simp [hk']

/-- The image of x under the matrix M of d rows, on the axis whose entries lie stride places apart. -/
def alongAxis {S : Type} [CommRing S] (M : ℕ → ℕ → S) (d stride : ℕ) (x : ℕ → S) (i : ℕ) : S :=
  ∑ k ∈ range d, M (i / stride % d) k * x (i - i / stride % d * stride + k * stride)
theorem three_axes (hp : 11 < p) {a b c : ZMod p} (ha : IsPrimitiveRoot a 5) (hb : IsPrimitiveRoot b 7) (hc : IsPrimitiveRoot c 11)
    (x : ℕ → ZMod p) (r : ℕ) (hr : r < 240) :
    ∑ s ∈ range 240, alongAxis (inverseAxis 11 c) 10 1 (alongAxis (inverseAxis 7 b) 6 10 (alongAxis (inverseAxis 5 a) 4 60 x)) s *
      (a ^ 2 ^ (s / 60 + r / 60) * b ^ 3 ^ (s / 10 % 6 + r / 10 % 6) * c ^ 2 ^ (s % 10 + r % 10)) = x r := by
  set x1 := alongAxis (inverseAxis 5 a) 4 60 x
  set x2 := alongAxis (inverseAxis 7 b) 6 10 x1
  have s3 (n : ℕ) : ∑ l ∈ range 10, alongAxis (inverseAxis 11 c) 10 1 x2 (10 * n + l) * c ^ 2 ^ (l + r % 10) = x2 (10 * n + r % 10) := by
    rw [← axis_collapse (r := 11) (by simp) hp hc (fun k => x2 (10 * n + k)) (k' := r % 10) (by omega)]
    refine sum_congr rfl fun l hl => ?_
    have := mem_range.1 hl
    rw [alongAxis, show (10 * n + l) / 1 % 10 = l by omega]
    congr 1
    exact sum_congr rfl fun k _ => by rw [show 10 * n + l - l * 1 + k * 1 = 10 * n + k by omega]
  have s2 (n : ℕ) : ∑ l ∈ range 6, x2 (60 * n + 10 * l + r % 10) * b ^ 3 ^ (l + r / 10 % 6) = x1 (60 * n + r % 60) := by
    rw [show 60 * n + r % 60 = 60 * n + 10 * (r / 10 % 6) + r % 10 by omega,
      ← axis_collapse (r := 7) (by simp) hp hb (fun k => x1 (60 * n + 10 * k + r % 10)) (k' := r / 10 % 6) (by omega)]
    refine sum_congr rfl fun l hl => ?_
    have := mem_range.1 hl
    simp only [x2]
    rw [alongAxis, show (60 * n + 10 * l + r % 10) / 10 % 6 = l by omega]
    congr 1
    exact sum_congr rfl fun k _ => by
      rw [show 60 * n + 10 * l + r % 10 - l * 10 + k * 10 = 60 * n + 10 * k + r % 10 by omega]
  have s1 : ∑ l ∈ range 4, x1 (60 * l + r % 60) * a ^ 2 ^ (l + r / 60) = x r := by
    rw [show x r = x (60 * (r / 60) + r % 60) by rw [Nat.div_add_mod],
      ← axis_collapse (r := 5) (by simp) hp ha (fun k => x (60 * k + r % 60)) (k' := r / 60) (by omega)]
    refine sum_congr rfl fun l hl => ?_
    have := mem_range.1 hl
    simp only [x1]
    rw [alongAxis, show (60 * l + r % 60) / 60 % 4 = l by omega]
    congr 1
    exact sum_congr rfl fun k _ => by rw [show 60 * l + r % 60 - l * 60 + k * 60 = 60 * k + r % 60 by omega]
  rw [← s1, show 240 = 4 * 60 from rfl, sum_range_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [← s2, show 60 = 6 * 10 from rfl, sum_range_mul, sum_mul]
  refine sum_congr rfl fun m hm => ?_
  have := mem_range.1 hm
  rw [show 6 * 10 * l + 10 * m + r % 10 = 10 * (6 * l + m) + r % 10 by omega, ← s3, sum_mul, sum_mul]
  refine sum_congr rfl fun n hn => ?_
  have := mem_range.1 hn
  rw [show (6 * 10 * l + (10 * m + n)) / (6 * 10) = l by omega, show (6 * 10 * l + (10 * m + n)) / 10 % 6 = m by omega,
    show (6 * 10 * l + (10 * m + n)) % 10 = n by omega, show 6 * 10 * l + (10 * m + n) = 10 * (6 * l + m) + n by omega]
  ring

end Refine.GraupelFhe
