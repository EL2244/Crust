import NistP.Field.FmaSym

/-!
# The two-level Toeplitz matrix-vector product for P-521 in eleven doubles

In the order of the powers of `t` (`t^11 = 2`, limb `8 q mod 11` is the coefficient of `t^q`) the product is
an 11 × 11 Toeplitz matrix in `b` times `a`. It is cut 6 + 5 and again 3 + 3, 3 + 2, with sums on the side of
`a` and differences on the side of `b`: 75 products of limbs for 121. A row is the difference of two chains
of fused multiply-adds, and each chain begins with products that it shares with other rows. This is a model
of the method. For Toeplitz products see
`NistP.Field.Products` (Fan and Hasan; Ali and Cenk, ePrint 2016/138).
-/
namespace NistP.Limbs
open Finset

/-- A linear form in the limbs. -/
abbrev Lin := List (ℤ × ℕ)

def Lin.eval (x : ℕ → ℤ) (u : Lin) : ℤ := (u.map fun t => t.1 * x t.2).sum
def Lin.neg (u : Lin) : Lin := u.map fun t => (-t.1, t.2)
/-- The product of a form in `a` and a form in `b`. -/
def Lin.mul (p : Lin × Lin) : Form := p.1.flatMap fun s => p.2.map fun t => (s.1 * t.1, s.2, t.2)

/-- The coefficient of `t^q` (0 for `q = 11`) and the diagonal `d` of the matrix of `b`. -/
def vec11 (q : ℕ) : Lin := if q < 11 then [(1, 8 * q % 11)] else []
def diag11 (d : ℤ) : Lin := if 0 ≤ d then [(1, 8 * d.toNat % 11)] else [(2, 8 * (d + 11).toNat % 11)]

/-- The second cut of a block of six: the three products that rows `r` and `r + 3` share. -/
def cutShared (Θ : ℤ → Lin) (x : ℕ → Lin) (r : ℕ) : List (Lin × Lin) :=
  (List.range 3).map fun j => (x j ++ x (3 + j), Θ (r - j))
/-- The products of row `3 J + r` alone; those with a zero factor are left out. -/
def cutOwn (Θ : ℤ → Lin) (x : ℕ → Lin) (J r : ℕ) : List (Lin × Lin) :=
  ((List.range 3).map fun j =>
    if J = 0 then (x (3 + j), Θ (r - j - 3) ++ (Θ (r - j)).neg)
    else (x j, Θ (r - j + 3) ++ (Θ (r - j)).neg)).filter fun p => !p.1.isEmpty

/-- The first cut: the block that rows `q` and `q + 6` share, and the block of half `I`. -/
def sumVec (j : ℕ) : Lin := vec11 j ++ vec11 (6 + j)
def ownDiag (I : ℕ) (d : ℤ) : Lin := diag11 (if I = 0 then d - 6 else d + 6) ++ (diag11 d).neg
def ownVec (I j : ℕ) : Lin := if I = 0 then vec11 (6 + j) else vec11 j

/-- Column `k` is row `q = 7 k mod 11`. Its first chain is a row of the shared block. -/
def toepPlus (k : ℕ) : List (Lin × Lin) :=
  let q := 7 * k % 11
  cutShared diag11 sumVec (q % 3) ++ cutOwn diag11 sumVec (q % 6 / 3) (q % 3)
/-- Its second chain is a row of the half's own block, with the sign turned. -/
def toepMinus (k : ℕ) : List (Lin × Lin) :=
  let q := 7 * k % 11
  let Θ := fun d => (ownDiag (q / 6) d).neg
  cutShared Θ (ownVec (q / 6)) (q % 3) ++ cutOwn Θ (ownVec (q / 6)) (q % 6 / 3) (q % 3)

/-- High and low part of column `k`. -/
def toepCol {α : Type} [Add α] [Sub α] [Mul α] [Pow α ℕ] [IntCast α] [OfNat α 0] [OfNat α 2] [OfNat α 3]
    (rnd : α → α) (a b : ℕ → ℤ) (k : ℕ) : α × α :=
  let chain := fun ps : List (Lin × Lin) =>
    fmaChain rnd (3 * 2 ^ 99) 0 (ps.map fun p => ((p.1.eval a * p.2.eval b : ℤ) : α))
  (rnd ((chain (toepPlus k)).1 - (chain (toepMinus k)).1),
    rnd ((chain (toepPlus k)).2 - (chain (toepMinus k)).2))

theorem Lin.eval_mul (a b : ℕ → ℤ) (p : Lin × Lin) : (Lin.mul p).eval a b = p.1.eval a * p.2.eval b := by
  obtain ⟨u, v⟩ := p
  induction u with
  | nil => simp [Lin.mul, Lin.eval, Form.eval]
  | cons s u ih =>
    simp only [Lin.mul, List.flatMap_cons, Form.eval_append] at ih ⊢
    rw [ih]
    simp only [Lin.eval, Form.eval, List.map_cons, List.sum_cons, List.map_map]
    rw [add_mul, add_left_inj, ← List.sum_map_mul_left]
    exact congrArg _ (List.map_congr_left fun t _ => by simp; ring)

theorem Lin.abs_eval_le {x : ℕ → ℤ} {B : ℤ} (hx : ∀ i < 11, |x i| ≤ B) {u : Lin} (h : ∀ t ∈ u, t.2 < 11) :
    |u.eval x| ≤ (u.map fun t => |t.1|).sum * B := by
  induction u with
  | nil => simp [Lin.eval]
  | cons t u ih =>
    have h1 := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    have h2 := mul_le_mul_of_nonneg_left (hx _ (h t List.mem_cons_self)) (abs_nonneg t.1)
    simp only [Lin.eval, List.map_cons, List.sum_cons, add_mul] at h1 ⊢
    exact (abs_add_le _ _).trans (add_le_add (by rwa [abs_mul]) h1)

/-- The numeric conditions for column `k`; checked one column at a time. -/
def toepfitsAt (k : ℕ) : Prop :=
    ChainFits 11 tight11 3 [] ((toepPlus k).map Lin.mul) 0 0 ∧ (toepPlus k).length ≤ 6 ∧
    ChainFits 11 tight11 3 [] ((toepMinus k).map Lin.mul) 0 0 ∧ (toepMinus k).length ≤ 6 ∧
    (∀ t ∈ colForm k, t.2.1 < 11 ∧ t.2.2 < 11) ∧
    (∀ i < 11, ∀ j < 11, Form.coef ((toepPlus k).map Lin.mul).flatten i j
      - Form.coef ((toepMinus k).map Lin.mul).flatten i j = (colForm k).coef i j) ∧
    (47 ≤ mixWidth 521 11 k ∧ mixWidth 521 11 k ≤ 48) ∧
    3 * (colForm k).bound 11 tight11 + 12 * 2 ^ 47 ≤ 31 * 2 ^ 47 * 2 ^ mixWidth 521 11 k

instance (k : ℕ) : Decidable (toepfitsAt k) := by unfold toepfitsAt; infer_instance

private theorem toepfitsAt_0 : toepfitsAt 0 := by decide +kernel
private theorem toepfitsAt_1 : toepfitsAt 1 := by decide +kernel
private theorem toepfitsAt_2 : toepfitsAt 2 := by decide +kernel
private theorem toepfitsAt_3 : toepfitsAt 3 := by decide +kernel
private theorem toepfitsAt_4 : toepfitsAt 4 := by decide +kernel
private theorem toepfitsAt_5 : toepfitsAt 5 := by decide +kernel
private theorem toepfitsAt_6 : toepfitsAt 6 := by decide +kernel
private theorem toepfitsAt_7 : toepfitsAt 7 := by decide +kernel
private theorem toepfitsAt_8 : toepfitsAt 8 := by decide +kernel
private theorem toepfitsAt_9 : toepfitsAt 9 := by decide +kernel
private theorem toepfitsAt_10 : toepfitsAt 10 := by decide +kernel

theorem toep_fits : ∀ k < 11, toepfitsAt k := by
  intro k hk
  interval_cases k
  exacts [toepfitsAt_0, toepfitsAt_1, toepfitsAt_2, toepfitsAt_3, toepfitsAt_4, toepfitsAt_5, toepfitsAt_6, toepfitsAt_7, toepfitsAt_8, toepfitsAt_9, toepfitsAt_10]

theorem toep_factors : ∀ k < 11, ∀ p ∈ toepPlus k ++ toepMinus k,
    (∀ t ∈ p.1, t.2 < 11) ∧ (∀ t ∈ p.2, t.2 < 11) ∧
    (p.1.map fun t => |t.1|).sum ≤ 8 ∧ (p.2.map fun t => |t.1|).sum ≤ 8 := by decide +kernel

theorem toepCol_spec {rnd : ℚ → ℚ} (hr : Nearest rnd) {a b : ℕ → ℤ}
    (hab : ∀ i < 11, ∀ j < 11, |a i * b j| ≤ 3 * (tight11 i * tight11 j)) {k : ℕ} (hk : k < 11) :
    ∃ h l : ℤ, toepCol rnd a b k = (0 + (h : ℚ) * 2 ^ mixWidth 521 11 k, (l : ℚ)) ∧
      h * 2 ^ mixWidth 521 11 k + l = mixMul 521 11 a b k ∧ |l| ≤ 12 * 2 ^ 47 ∧ |h| ≤ 31 * 2 ^ 47 := by
  obtain ⟨F1, n1, F2, n2, ic, cf, ⟨w1, w2⟩, tb⟩ := toep_fits k hk
  have gK : Grid 48 (3 * 2 ^ 99) := ⟨3 * 2 ^ 51, by norm_num⟩
  obtain ⟨h1, l1, r1, r2, r3⟩ := chain_forms hr hab F1 (H := 3 * 2 ^ 99) (δ := 0) (l₀ := 0)
    (by simp [Form.eval]) gK (by simp) (by simp)
  obtain ⟨h2, l2, s1, s2, s3⟩ := chain_forms hr hab F2 (H := 3 * 2 ^ 99) (δ := 0) (l₀ := 0)
    (by simp [Form.eval]) gK (by simp) (by simp)
  simp only [List.nil_append, add_zero, sub_zero, Int.cast_zero, List.length_map, List.map_map,
    Function.comp_def, Lin.eval_mul] at r1 r2 r3 s1 s2 s3
  have n1' : ((toepPlus k).length : ℤ) ≤ 6 := by exact_mod_cast n1
  have n2' : ((toepMinus k).length : ℤ) ≤ 6 := by exact_mod_cast n2
  have bl : |l1 - l2| ≤ 12 * 2 ^ 47 := (abs_sub _ _).trans (by linarith)
  have ev : (h1 - h2) * 2 ^ 48 + (l1 - l2) = (colForm k).eval a b := by
    rw [show (h1 - h2) * 2 ^ 48 + (l1 - l2) = h1 * 2 ^ 48 + l1 - (h2 * 2 ^ 48 + l2) by ring, r2, s2,
      Form.eval_eq a b (by simpa using F1.1), Form.eval_eq a b (by simpa using F2.1),
      Form.eval_eq a b ic, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j hj => by rw [← cf i (mem_range.1 hi) j (mem_range.1 hj), sub_mul]
  have ec : (colForm k).eval a b = mixMul 521 11 a b k := by
    rw [mixMul, sumTo_eq, colForm, Form.eval, List.map_map]; rfl
  have bc := Form.abs_eval_le ic hab
  have pw : (2 : ℤ) ^ (48 - mixWidth 521 11 k) * 2 ^ mixWidth 521 11 k = 2 ^ 48 := by
    rw [← pow_add]; congr 1; omega
  have pl : (2 : ℤ) ^ mixWidth 521 11 k ≤ 2 ^ 48 := pow_le_pow_right₀ (by norm_num) w2
  rw [← ev] at bc
  have bh : |h1 - h2| ≤ 2 ^ 53 := by simp only [abs_le] at bc bl ⊢; omega
  refine ⟨(h1 - h2) * 2 ^ (48 - mixWidth 521 11 k), l1 - l2, ?_, by rw [mul_assoc, pw, ev, ec], bl, ?_⟩
  · unfold toepCol
    simp only [r1, s1, add_sub_add_left_eq_sub]
    have x1 : rnd (h1 * 2 ^ 48 - h2 * 2 ^ 48) = h1 * 2 ^ 48 - h2 * 2 ^ 48 :=
      hr.faithful.exact ⟨_, 48, bh, by push_cast; norm_num; ring⟩
    rw [x1, ← Int.cast_sub, hr.faithful.exact_int (by linarith), zero_add]
    congr 1
    exact_mod_cast (by rw [mul_assoc, pw]; ring : h1 * 2 ^ 48 - h2 * 2 ^ 48
      = (h1 - h2) * 2 ^ (48 - mixWidth 521 11 k) * 2 ^ mixWidth 521 11 k)
  · apply le_of_mul_le_mul_right _ (show (0 : ℤ) < 2 ^ mixWidth 521 11 k by positivity)
    rw [← abs_of_pos (show (0 : ℤ) < 2 ^ mixWidth 521 11 k by positivity), ← abs_mul,
      abs_of_pos (show (0 : ℤ) < 2 ^ mixWidth 521 11 k by positivity), mul_assoc, pw]
    simp only [abs_le] at bc bl ⊢
    constructor <;> linarith [bc.1, bc.2, bl.1, bl.2]

/-- STATUS: the two-level Toeplitz product for P-521 in eleven double-precision floating-point values has 75 distinct products of
limb sums. For integer limbs of size at most `2^50` whose products are at most three times those of tight
limbs, and an addend of six units, all factors are integers of at most `2^53` in size, and in round to nearest
`a b + e` comes out exact modulo `p` and tight. Four square units need another arrangement, whose
model is `toepMul521_four`. -/
theorem toepMul521 {rnd : ℚ → ℚ} {ri : ℚ → ℤ} (hr : Nearest rnd) (hri : ∀ y, |(ri y : ℚ) - y| ≤ 1 / 2)
    {a b e : ℕ → ℤ} (ha : ∀ i < 11, |a i| ≤ 2 ^ 50) (hb : ∀ i < 11, |b i| ≤ 2 ^ 50)
    (hab : ∀ i < 11, ∀ j < 11, |a i * b j| ≤ 3 * (tight11 i * tight11 j))
    (he : ∀ k < 11, |e k| ≤ 6 * (2 ^ 47 + 2 ^ 6)) :
    ((List.range 11).flatMap fun k => toepPlus k ++ toepMinus k).eraseDups.length = 75 ∧
    (∀ k < 11, ∀ p ∈ toepPlus k ++ toepMinus k, |p.1.eval a| ≤ 2 ^ 53 ∧ |p.2.eval b| ≤ 2 ^ 53) ∧
    ∃ r : ℕ → ℤ, (∀ k < 11, dblTail rnd ri 521 11 0 e (toepCol rnd a b) k = r k ∧ |r k| ≤ tight11 k) ∧
      mixVal 521 11 r ≡ mixVal 521 11 a * mixVal 521 11 b + mixVal 521 11 e [ZMOD 2 ^ 521 - 1] := by
  refine ⟨by decide +kernel, fun k hk p hp => ?_, ?_⟩
  · obtain ⟨f1, f2, f3, f4⟩ := toep_factors k hk p hp
    exact ⟨(Lin.abs_eval_le ha f1).trans (by linarith), (Lin.abs_eval_le hb f2).trans (by linarith)⟩
  choose! h l H using fun k (hk : k < 11) => toepCol_spec hr hab hk
  have C : Columns 521 11 0 (toepCol rnd a b) (mixMul 521 11 a b)
      (fun _ => 6 * (2 ^ 47 + 2 ^ 6)) h l :=
    ⟨by norm_num, by decide, fun k hk => (H k hk).1, fun k hk => (H k hk).2.1, fun k hk => by
      have := (H k hk).2.2.1; have := (H _ (prevLimb_lt hk)).2.2.2; linarith⟩
  obtain ⟨r, h1, h2⟩ := dblTail_spec hr hri C he
  refine ⟨r, fun k hk => ⟨(h1 k hk).1, ?_⟩, h2.trans ((mixVal_mixMul a b).add_right _)⟩
  have : ∀ k < 11, (2 : ℤ) ^ mixWidth 521 11 k + 2 ^ (54 - mixWidth 521 11 (prevLimb 11 k))
      ≤ 2 * tight11 k := by decide +kernel
  have := this k hk
  have := (h1 k hk).2
  omega

/-- Four square units do not pass the check in row 6. (`NistP.Field.FmaToep4` has the form that takes four.) -/
example : ¬ ChainFits 11 tight11 4 [] ((toepMinus 4).map Lin.mul) 0 0 := by decide +kernel

end NistP.Limbs
