import NistP.Scalar.WindowInstance
import NistP.Scalar.WindowLoops
import NistP.Protocol.ShellFormulas

/-!
# Exceptional scalars at the parameters of the curves, and conditions that cannot be dropped
-/
set_option exponentiation.threshold 600
set_option maxRecDepth 4000

namespace NistP

/-- STATUS: Two sums over disjoint nonempty sets of bit positions whose sizes add up to less than `n` are finite
and neither equal nor opposite modulo `n`. -/
theorem addOkZ_sval_of_sizes {n M₁ M₂ : ℕ} (H : ℕ) (hd : M₁ &&& M₂ = 0) (h₁ : M₁ ≠ 0) (h₂ : M₂ ≠ 0)
    (h : |sval H M₁| + |sval H M₂| < n) : AddOkZ n (sval H M₁) (sval H M₂) := by
  have big := addOkZ_sval_of_disjoint (n := M₁ + M₂ + 1) H hd h₁ h₂ (by omega)
  refine addOkZ_of_small (sval_ne_zero H h₁) (sval_ne_zero H h₂) (fun e => big.2.2.1 ?_)
    (fun e => big.2.2.2 ?_) h
  · rw [e]; simp
  · rw [e]; simp

/-! ## Windows -/

/-- STATUS: The closed form gives `n - 102` for six bits on P-384 and `n - 18` for ten bits on P-521.  The condition
`2 ^ L ≤ 3 n` holds for 384 bit positions on P-384, and up to 522 on P-521. -/
theorem closed_form_curves : params384.n ^^^ 2 * span 0 6 = params384.n - 102 ∧
    params521.n ^^^ 2 * span 0 10 = params521.n - 18 ∧
    2 ^ 384 ≤ 3 * params384.n ∧ 2 ^ 522 ≤ 3 * params521.n ∧ 3 * params521.n < 2 ^ 523 := by decide +kernel

/-- STATUS: On P-384, six-bit windows on the odd one of `k` and `n - k`, with no scalar replaced, meet an
exceptional step exactly for `k = 102` and `k = n - 102`, among `1 ≤ k < n`. -/
theorem six_bits_384_iff {k : ℕ} (h0 : 0 < k) (hk : k < params384.n) :
    ChainOk params384.n (oddPrefix (makeOdd params384.n k).1 378)
      (oddOps (makeOdd params384.n k).1 (List.replicate 62 6 ++ [6])) ↔
      k ≠ 102 ∧ k ≠ params384.n - 102 := by
  have hn : params384.n % 2 = 1 := by decide +kernel
  have h102 : 102 < params384.n := by decide +kernel
  obtain ⟨a, b, c, -⟩ := makeOdd_spec hn hk
  have := oddOps_ok_iff hn a b 6 (List.replicate 62 6) (by decide +kernel)
  rw [show (List.replicate 62 6 ++ [6] : List ℕ).sum = 378 by decide] at this
  rw [this, badScalar_384.2.2.2.2.1]
  generalize params384.n = n at *
  unfold makeOdd at *
  split <;> simp only at * <;> omega

/-- STATUS: For `K = n - 102` the operands of the last addition are the same point, for every finite point of
P-384. -/
theorem six_bits_384_equal (P : P384.Point) (hP : P ≠ 0) :
    ((2 : ℤ) ^ 6 * oddPrefix (params384.n - 102) 6) • P = oddDigit (params384.n - 102) 0 6 • P :=
  zsmul_congr (n := params384.n) (P384.addOrderOf_eq hP) (by decide +kernel)

/-- STATUS: The Jacobian addition of a finite point to itself represents no finite point. -/
theorem Curve.Jac.add_self_not_fin {C : Curve} {s t : C.Jac} {A B : C.Point} (hs : s.Fin A) (ht : t.Fin A)
    (hA : A ≠ 0) : ¬ (s.add t).Fin B := by
  have := (C.jacJoin.addRaw_flag (s := s) (t := t) (.inr hs) (.inr ht) hA hA).2 rfl
  simp only [Curve.jacJoin, decide_eq_true_eq] at this
  rintro ⟨x, y, -, h, -⟩
  exact h this.2

/-! ## The scalar zero, and two multiples joined -/

namespace Curve
variable {C : Curve}

variable (C) in
/-- The steps of `jacChain`, on an accumulator in which `Z = 0` is the point at infinity. -/
def jacChainAny : PointChain C.Point C.Jac C.Jac :=
  { C.jacChain with
    Rep := Jac.Any
    dbl_rep hs hA := .inr (C.jacChain.dbl_rep (hs.fin hA) hA)
    add_rep hs ht h := .inr (C.jacChain.add_rep (hs.fin h.left_ne) ht h)
    dblAdd_rep hs ht h := .inr (C.jacChain.dblAdd_rep (hs.fin h.left_ne) ht h) }

/-- The Jacobian addition of opposite finite points gives `Z = 0`. -/
theorem Jac.add_opposite {s t : C.Jac} {A : C.Point} (hs : s.Any A) (ht : t.Fin (-A)) (hA : A ≠ 0) :
    (s.add t).Any 0 :=
  add_neg_cancel A ▸ C.jacJoin.addRaw_rep hs (.inr ht) hA (neg_ne_zero.2 hA) fun e => by
    obtain ⟨x, y, h⟩ := exists_isAff hA
    exact mul_ne_zero C.two_ne_zero_F (y_ne_zero h) (by linear_combination (h.unique (e.symm ▸ h.neg :)).2)

theorem jacChainAny_dress (ent : Bool → ℤ → C.Jac) : ∀ (os : List (Op ℤ)) (τ : Bool),
    C.jacChainAny.dress ent τ os = C.jacChain.dress ent τ os
  | [], _ => rfl
  | o :: os, _ => by cases o <;> exact congrArg (List.cons _) (jacChainAny_dress ent os _)

theorem jacMul_zero (s : OddScheme C.n) (hw : ∀ w ∈ s.ws ++ [s.w], 1 ≤ w ∧ w ≤ 6) (ht : s.top ≤ 6)
    (hK : (s.choose 0).1 = C.n) (hB : C.n ≤ s.bound) {P : C.Point} {x y : C.F} (h : IsAff P x y) :
    (jacMul s 0 x y).2.2 = 0 := by
  have e : s.start 0 = oddPrefix C.n (s.ws ++ [s.w]).sum := by rw [OddScheme.start, hK]
  have hs : s.start 0 < 64 :=
    e ▸ (oddPrefix_lt s.top_pos (hB.trans_lt s.bound_lt)).trans_le (Nat.pow_le_pow_right two_pos ht)
  have := C.jacChainAny.mul_windows_zero (C.addOrderOf_eq h.ne_zero) s.n_odd Jac.add_opposite hB s.ws s.fit
    (C.jacChainAny.follows_dress (ent := fun τ d => jacEntry (jacTable x y) (sgn τ * d)) _ false
      (fun τ d hd => have := mem_oddOps hw (.inl hd)
        jacEntry_fin h (by cases τ <;> simp [sgn] <;> omega) (by cases τ <;> simpa [sgn] using this.2))
      fun _ _ hd => (not_mem_oddOps hd).elim)
    (s₀ := jacEntry (jacTable x y) (s.start 0)) (.inr (by
      rw [← e, show sgn false * (s.start 0 : ℤ) = s.start 0 from one_mul _]
      exact jacEntry_fin h (by exact_mod_cast oddPrefix_odd _ _) (by rw [Nat.abs_cast]; omega)))
  have z := (Jac.Any.inf_iff this).2 rfl
  rw [jacChainAny_dress, show C.jacChainAny.step = C.jacChain.step from by funext _ o; cases o <;> rfl] at z
  simp only [jacMul, Jac.negIf, OddScheme.ops, hK]
  split <;> exact z

/-- STATUS: The program `jacMul` with the six-bit windows of P-521 and of P-384 ends with `Z = 0` for `k = 0` and
every finite `P`. -/
theorem jacMul_six_zero :
    (∀ {P : P521.Point} {x y}, IsAff P x y → (jacMul (C := P521) p521Six 0 x y).2.2 = 0) ∧
    ∀ {P : P384.Point} {x y}, IsAff P x y → (jacMul (C := P384) p384Six 0 x y).2.2 = 0 :=
  ⟨jacMul_zero (C := P521) p521Six (by decide) (by decide) (by decide +kernel) (by decide +kernel),
    jacMul_zero (C := P384) p384Six (by decide) (by decide) (by decide +kernel) (by decide +kernel)⟩

/-- Jacobian coordinates of a finite point, with a flag that stands for the point at infinity. -/
def Flagged (s : C.F × C.F × C.F × Bool) (A : C.Point) : Prop :=
  if s.2.2.2 then A = 0 else IsJac A s.1 s.2.1 s.2.2.1

theorem Flagged.addUnified {s t : C.F × C.F × C.F × Bool} {A B : C.Point} (hs : Flagged s A)
    (ht : Flagged t B) (hA : A ≠ 0) (hB : B ≠ 0) :
    Flagged (addUnified s.1 s.2.1 s.2.2.1 t.1 t.2.1 t.2.2.1) (A + B) := by
  unfold Flagged at *
  split_ifs at hs ht <;> try contradiction
  obtain ⟨-, f, h, -⟩ := addUnified_spec hs ht
  split_ifs with e
  exacts [f.1 e, h fun z => e (f.2 z)]

/-- `a G + b P` by two runs of `jacMul` on stand-ins, the unified addition and masks. -/
def jacMul2 (s : OddScheme C.n) (a b : ℕ) (x y : C.F) : C.F × C.F × C.F × Bool :=
  let flag (r : C.Jac) := (r.1, r.2.1, r.2.2, false)
  joinMasked (fun u v => addUnified u.1 u.2.1 u.2.2.1 v.1 v.2.1 v.2.2.1) (1, 1, 1, true) (a = 0) (b = 0)
    (flag (jacMul s (standIn a) C.gx C.gy)) (flag (jacMul s (standIn b) x y))

theorem jacMul2_flagged {s : OddScheme C.n}
    (hs : ∀ {P : C.Point} {x y}, IsAff P x y → ∀ k, 0 < k → k < C.n → (jacMul s k x y).Fin (k • P))
    {P : C.Point} {x y : C.F} (h : IsAff P x y) {a b : ℕ} (ha : a < C.n) (hb : b < C.n) :
    Flagged (jacMul2 s a b x y) (a • C.G + b • P) := by
  have fin {Q : C.Point} {x y} (h : IsAff Q x y) (k) (h0 : 1 ≤ k) (hk : k < C.n) :
      Flagged ((jacMul s k x y).1, (jacMul s k x y).2.1, (jacMul s k x y).2.2, false) (k • Q) :=
    have ⟨x, y, a, z, e⟩ := hs h k h0 hk
    ⟨z, x, y, a, e⟩
  simpa [jacMul2] using double_base_standIn (Rep := Flagged) (zero := (1, 1, 1, true)) (noP := false) rfl
    Flagged.addUnified C.n_prime.one_lt (C.addOrderOf_eq C.G_ne_zero) (C.addOrderOf_eq h.ne_zero) rfl
    (fin C.G_isAff) (fin h) ha hb

/-- STATUS: On P-521 and P-384, two runs of `jacMul` with six-bit windows and 1 in place of a zero scalar, the
unified addition with its flag for opposite points, and selections give `a G + b P` for all `a, b < n` and every
finite `P`: Jacobian coordinates, or a flag if it is the point at infinity. -/
theorem jacMul2_six :
    (∀ {P : P521.Point} {x y}, IsAff P x y → ∀ a < P521.n, ∀ b < P521.n,
      Flagged (jacMul2 (C := P521) p521Six a b x y) (a • P521.G + b • P)) ∧
    ∀ {P : P384.Point} {x y}, IsAff P x y → ∀ a < P384.n, ∀ b < P384.n,
      Flagged (jacMul2 (C := P384) p384Six a b x y) (a • P384.G + b • P) :=
  ⟨fun h _ ha _ hb => jacMul2_flagged jacMul_six.1 h ha hb,
    fun h _ ha _ hb => jacMul2_flagged jacMul_six.2 h ha hb⟩

end Curve

/-! ## Columns -/

/-- STATUS: P-384 in four parts of 96 bits: `bad384x4` is odd and below `n`, and among the odd `K < n` it alone has
an exceptional line. -/
theorem prog384x4_iff : (bad384x4 % 2 = 1 ∧ bad384x4 < params384.n) ∧ ∀ K, K % 2 = 1 → K < params384.n →
    (SplitOk params384.n (signBits 384 K) [] prog384x4 ↔ K ≠ bad384x4) := by
  refine ⟨by decide +kernel, fun K hK h => ?_⟩
  have := (splitCheck_spec check384x4 (by decide +kernel) hK
    (lt_trans h (by decide +kernel : params384.n < 2 ^ 384))).2
  rw [prog384x4, this]; simp; omega

/-- The mask of `t` teeth, `c` bit positions apart. -/
def spacedMask (c t : ℕ) : ℕ := ((List.range t).map fun u => 2 ^ (c * u)).sum

/-- STATUS: Eight lanes that end in an ordinary addition.  With 49 teeth on P-384 the candidate `m n ⊕ 2 M` is
above `n` for `m = 1` and below it for `m = 3`.  With 66 teeth on P-521 no candidate with odd `m` and
`m n < 2 ^ 528` is below `n`. -/
theorem eight_lanes_candidates :
    (params384.n < params384.n ^^^ 2 * spacedMask 8 49 ∧
      (3 * params384.n) ^^^ 2 * spacedMask 8 49 < params384.n) ∧
    2 ^ 528 < 129 * params521.n ∧
      ∀ m < 129, m % 2 = 1 → params521.n < (m * params521.n) ^^^ 2 * spacedMask 8 66 := by decide +kernel

/-- STATUS: A comb with one table on P-521: for each number `t` of teeth from 2 to 10, with `⌈521 / t⌉` columns,
`n ⊕ 2 M` is below `n`, although `n ≡ 1` modulo 4. -/
theorem one_table_521 : params521.n % 4 = 1 ∧ ∀ t ∈ List.range' 2 9,
    params521.n ^^^ 2 * spacedMask ((520 + t) / t) t < params521.n := by decide +kernel

/-- STATUS: For `n = 337 ≡ 1` modulo 4, two teeth and five columns, `K = 275` ends with `306 + (-31)`, and these
are equal modulo `n`. -/
theorem comb_337 : 337 % 4 = 1 ∧ splitBad 337 5 1 2 = 275 ∧ 2 * partsVal (275 + 2 ^ 10) 5 1 4 2 = 306 ∧
    partsVal (275 + 2 ^ 10) 5 0 1 2 = -31 ∧ ¬ AddOkZ 337 306 (-31) := by decide +kernel

/-- STATUS: The size condition of `columnOpsFused_ok` is needed: for `n = 137`, two parts and digits of two bits,
`K = 133` ends with `R = 90` and `T = -47`, and the chain has an exceptional step. -/
theorem fused_137 : 2 * partsVal (133 + 2 ^ 8) 4 2 2 2 = 90 ∧ partsVal (133 + 2 ^ 8) 4 0 2 2 = -47 ∧
    ¬ ChainOk 137 (partsVal (133 + 2 ^ 8) 4 2 2 2) (columnOpsFused (133 + 2 ^ 8) 4 2 2 1) := by
  decide +kernel

/-! ## Conditions that cannot be dropped -/

private instance (n H : ℕ) (r : List ℤ) (l : SplitLine) : Decidable (l.Ok n H r) := by
  cases l <;> unfold SplitLine.Ok <;> infer_instance

private instance decSplitOk (n H : ℕ) : ∀ (ls : List SplitLine) (r : List ℤ), Decidable (SplitOk n H r ls)
  | [], _ => isTrue trivial
  | l :: ls, r => have := decSplitOk n H ls (r ++ [l.val H r]); by unfold SplitOk; infer_instance

/-- `last_addition` without `2 ^ t ≤ 3 n`, without `2 M < 2 ^ t`, and for even `K`. -/
example : (11 : ℤ) ∣ (35 - sval (signBits 6 35) 1) - sval (signBits 6 35) 1 ∧ 35 ≠ 11 ^^^ 2 * 1 := by decide
example : ∃ K < 16, K % 2 = 1 ∧
    ¬ ((11 : ℤ) ∣ (K - sval (signBits 4 K) 8) - sval (signBits 4 K) 8 ↔ K = 11 ^^^ 2 * 8) := by decide
example : ∃ K < 16, ¬ ((11 : ℤ) ∣ (K - sval (signBits 4 K) 1) - sval (signBits 4 K) 1 ↔ K = 11 ^^^ 2 * 1) := by
  decide

/-- The odd-digit lemma for sets that overlap, and for sums that reach `n`. -/
example : ¬ AddOkZ 101 (sval 0 5) (sval 0 5) ∧ ¬ AddOkZ 11 (sval 8 8) (sval 8 3) := by decide

/-- `oddOps_ok_iff` for scalars that reach `3 n`. -/
example : ∃ K < 400, K % 2 = 1 ∧ K ≠ 101 ∧ K ≠ badScalar 101 3 ∧
    ¬ ChainOk 101 (oddPrefix K 3) (oddOps K [3]) := by decide +kernel

/-- `oddOpsFused_ok_iff` for windows of one bit. -/
example : ∃ K < 101, K % 2 = 1 ∧ ¬ ChainOk 101 (oddPrefix K 2) (oddOpsFused K [1, 1]) := by decide +kernel

/-- `splitCheck_spec` without `2 ^ t ≤ 3 n`. -/
example : ∃ K < 256, K % 2 = 1 ∧ K ≠ 73 ∧ K ≠ splitBad 73 4 2 2 ∧
    ¬ SplitOk 73 (signBits 8 K) [] (columnProg false (splitColumns 4 2 1 2)) := by decide +kernel

/-- The schedules for 520 digits are refused for 521, and the empty schedule is refused. -/
example : splitCheck params521.n 521 (columnProg false (splitColumns 130 5 1 4)) = none ∧
    splitCheck params521.n 521 prog521x8 = none ∧ splitCheck params521.n 521 prog521short = none ∧
    splitCheck params384.n 384 [] = none := by decide +kernel

end NistP
