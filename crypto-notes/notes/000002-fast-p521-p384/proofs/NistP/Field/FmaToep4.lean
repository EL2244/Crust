import NistP.Field.FmaToep

/-!
# The two-level Toeplitz matrix-vector product in double-precision floating point for four square units

The columns of `t^0` and `t^1` are the largest. Computed at half their weight, as rows 11 and 12 of a
matrix with rows 2 to 12, they leave all partial sums within `1.94` times `2^96` a square unit of the start
`1.5 · 2^100`, so four square units fit one binade. The matrix then has the halves of two limbs among
its diagonals; the forms below are twice the diagonals, and the model halves each product.
-/
namespace NistP.Limbs
open Finset

/-- The side conditions of a chain in the binade of `1.5 · 2^101`: `s` is what the high part holds
before, up to `D`; `Λ` bounds the low part before. -/
def ChainFits' (L : ℕ) (T : ℕ → ℤ) (m : ℤ) (s : Form) (ts : List Form) (D Λ : ℤ) : Prop :=
  (∀ t ∈ s ++ ts.flatten, t.2.1 < L ∧ t.2.2 < L) ∧
  (∀ t ∈ ts, m * t.bound L T + 2 ^ 48 ≤ 2 ^ 102) ∧
  (∀ k ≤ ts.length, m * Form.bound L T (s ++ (ts.take k).flatten) + D + k * 2 ^ 48 ≤ 2 ^ 100) ∧
  Λ + ts.length * 2 ^ 48 ≤ 2 ^ 53

instance (L : ℕ) (T : ℕ → ℤ) (m : ℤ) (s : Form) (ts : List Form) (D Λ : ℤ) :
    Decidable (ChainFits' L T m s ts D Λ) := by unfold ChainFits'; infer_instance

/-- `chain_forms` one binade higher. -/
theorem chain_forms' {rnd : ℚ → ℚ} (hr : Nearest rnd) {L : ℕ} {a b T : ℕ → ℤ} {m D Λ δ l₀ : ℤ}
    (hab : ∀ i < L, ∀ j < L, |a i * b j| ≤ m * (T i * T j)) {s : Form} {ts : List Form}
    (hf : ChainFits' L T m s ts D Λ) {H : ℚ} (hH : H = 3 * 2 ^ 100 + s.eval a b + δ) (gH : Grid 49 H)
    (hδ : |δ| ≤ D) (hl : |l₀| ≤ Λ) :
    ∃ h l : ℤ, fmaChain rnd H l₀ (ts.map fun t => ((t.eval a b : ℤ) : ℚ))
        = (3 * 2 ^ 100 + (h : ℚ) * 2 ^ 49, (l : ℚ)) ∧
      h * 2 ^ 49 + l = Form.eval a b (s ++ ts.flatten) + δ + l₀ ∧ |l - l₀| ≤ ts.length * 2 ^ 48 := by
  obtain ⟨f1, f2, f3, f4⟩ := hf
  have hδ' : |(δ : ℚ)| ≤ D := by exact_mod_cast hδ
  have hl' : |(l₀ : ℚ)| ≤ Λ := by exact_mod_cast hl
  have f4' : (Λ : ℚ) + ts.length * 2 ^ 48 ≤ 2 ^ 53 := by exact_mod_cast f4
  obtain ⟨t1, t2, ⟨l, t3⟩, t4⟩ := fmaChain_spec hr.faithful (f := 0) (g := 49) (by norm_num)
    (T := 2 ^ 53 * 2 ^ (49 : ℤ)) (ε := 2 ^ 48)
    (fun x hx => by have := hr.err hx; norm_num at this ⊢; exact this)
    (ts.map fun t => ((t.eval a b : ℤ) : ℚ)) gH (Grid.int l₀)
    (fun P h => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
      refine ⟨Grid.int _, ?_⟩
      have := Form.abs_eval_le (ms := t)
        (fun u hu => f1 u (List.mem_append_right _ (List.mem_flatten_of_mem ht hu))) hab
      have : |t.eval a b| + 2 ^ 48 ≤ 2 ^ 53 * 2 ^ 49 := by have := f2 t ht; linarith
      rw [zpow_ofNat]; exact_mod_cast this)
    (fun k hk => by
      rw [List.length_map] at hk
      have := Form.abs_eval_le (ms := s ++ (ts.take (k + 1)).flatten) (fun u hu => f1 u (by
        rcases List.mem_append.1 hu with hu | hu
        · exact List.mem_append_left _ hu
        · obtain ⟨t, ht, hu⟩ := List.mem_flatten.1 hu
          exact List.mem_append_right _ (List.mem_flatten_of_mem (List.mem_of_mem_take ht) hu))) hab
      have : |Form.eval a b (s ++ (ts.take (k + 1)).flatten)| + D + k * 2 ^ 48 ≤ 2 ^ 100 := by
        have := f3 (k + 1) hk; push_cast at this; linarith
      rw [Form.eval_append] at this
      have : |((s.eval a b : ℤ) : ℚ) + (Form.eval a b (ts.take (k + 1)).flatten : ℤ)| + D
        + k * 2 ^ 48 ≤ 2 ^ 100 := by exact_mod_cast this
      rw [← List.map_take, Form.sum_eval, hH, zpow_ofNat]
      have p := le_abs_self (((s.eval a b : ℤ) : ℚ) + (Form.eval a b (ts.take (k + 1)).flatten : ℤ))
      have q := neg_abs_le (((s.eval a b : ℤ) : ℚ) + (Form.eval a b (ts.take (k + 1)).flatten : ℤ))
      obtain ⟨_, _⟩ := abs_le.1 hδ'
      constructor <;> linarith)
    (by rw [List.length_map, zpow_zero]; linarith)
  obtain ⟨h, t5⟩ := t2.sub (⟨3 * 2 ^ 51, by norm_num⟩ : Grid 49 (3 * 2 ^ 100))
  rw [zpow_ofNat] at t5
  rw [zpow_zero, mul_one] at t3
  rw [Form.sum_eval, t3] at t1
  rw [t3, List.length_map] at t4
  refine ⟨h, l, Prod.ext (by simp only; linarith) t3, ?_, by exact_mod_cast t4⟩
  have : (h : ℚ) * 2 ^ 49 + l = (s.eval a b : ℤ) + (Form.eval a b ts.flatten : ℤ) + δ + l₀ := by
    linarith
  rw [Form.eval_append]; exact_mod_cast this

/-- Twice the diagonal `d` of the matrix with rows 2 to 12, counted from row 2; diagonals 11 and 12 are
half of the coefficients of `t^0` and `t^1`. -/
def diagLow (d : ℤ) : Lin :=
  if 11 ≤ d + 2 then [(1, 8 * (d + 2 - 11).toNat % 11)] else (diag11 (d + 2)).map fun t => (2 * t.1, t.2)
def ownDiagLow (I : ℕ) (d : ℤ) : Lin := diagLow (if I = 0 then d - 6 else d + 6) ++ (diagLow d).neg

/-- The place of column `k` among the rows 2 to 12. -/
def lowRow (k : ℕ) : ℕ := (7 * k + 9) % 11
def lowPlus (k : ℕ) : List (Lin × Lin) :=
  let q := lowRow k
  cutShared diagLow sumVec (q % 3) ++ cutOwn diagLow sumVec (q % 6 / 3) (q % 3)
def lowMinus (k : ℕ) : List (Lin × Lin) :=
  let q := lowRow k
  let Θ := fun d => (ownDiagLow (q / 6) d).neg
  cutShared Θ (ownVec (q / 6)) (q % 3) ++ cutOwn Θ (ownVec (q / 6)) (q % 6 / 3) (q % 3)

/-- High and low part of column `k`; rows 11 and 12 are doubled at the end. -/
def lowCol {α : Type} [Add α] [Sub α] [Mul α] [Div α] [Pow α ℕ] [IntCast α] [OfNat α 0] [OfNat α 1] [OfNat α 2]
    [OfNat α 3] (rnd : α → α) (a b : ℕ → ℤ) (k : ℕ) : α × α :=
  let chain := fun ps : List (Lin × Lin) =>
    fmaChain rnd (3 * 2 ^ 99) 0 (ps.map fun p => ((p.1.eval a * p.2.eval b : ℤ) : α) / 2)
  let s : α := if lowRow k < 9 then 1 else 2
  (rnd (s * rnd ((chain (lowPlus k)).1 - (chain (lowMinus k)).1)),
    rnd (s * rnd ((chain (lowPlus k)).2 - (chain (lowMinus k)).2)))

theorem fmaChain_half (rnd : ℚ → ℚ) (Ps : List ℚ) (H L : ℚ) :
    fmaChain rnd (H / 2) (L / 2) (Ps.map (· / 2))
      = ((fmaChain (fun x => rnd (x / 2) * 2) H L Ps).1 / 2,
        (fmaChain (fun x => rnd (x / 2) * 2) H L Ps).2 / 2) := by
  induction Ps generalizing H L with
  | nil => rfl
  | cons P Ps ih =>
    simp only [fmaChain, List.map_cons, List.foldl_cons, fmaLink] at ih ⊢
    rw [← ih]
    simp only [add_div, sub_div, mul_div_cancel_right₀ _ (two_ne_zero (α := ℚ))]

/-- The numeric conditions for column `k`; checked one column at a time. -/
def lowfitsAt (k : ℕ) : Prop :=
    ChainFits' 11 tight11 4 [] ((lowPlus k).map Lin.mul) 0 0 ∧ (lowPlus k).length ≤ 6 ∧
    ChainFits' 11 tight11 4 [] ((lowMinus k).map Lin.mul) 0 0 ∧ (lowMinus k).length ≤ 6 ∧
    (∀ t ∈ colForm k, t.2.1 < 11 ∧ t.2.2 < 11) ∧
    (∀ i < 11, ∀ j < 11, Form.coef ((lowPlus k).map Lin.mul).flatten i j
      - Form.coef ((lowMinus k).map Lin.mul).flatten i j
        = (if lowRow k < 9 then 2 else 1) * (colForm k).coef i j) ∧
    (47 ≤ mixWidth 521 11 k ∧ mixWidth 521 11 k ≤ 48) ∧
    4 * (colForm k).bound 11 tight11 + 24 * 2 ^ 47 ≤ 31 * 2 ^ 47 * 2 ^ mixWidth 521 11 k

instance (k : ℕ) : Decidable (lowfitsAt k) := by unfold lowfitsAt; infer_instance

private theorem lowfitsAt_0 : lowfitsAt 0 := by decide +kernel
private theorem lowfitsAt_1 : lowfitsAt 1 := by decide +kernel
private theorem lowfitsAt_2 : lowfitsAt 2 := by decide +kernel
private theorem lowfitsAt_3 : lowfitsAt 3 := by decide +kernel
private theorem lowfitsAt_4 : lowfitsAt 4 := by decide +kernel
private theorem lowfitsAt_5 : lowfitsAt 5 := by decide +kernel
private theorem lowfitsAt_6 : lowfitsAt 6 := by decide +kernel
private theorem lowfitsAt_7 : lowfitsAt 7 := by decide +kernel
private theorem lowfitsAt_8 : lowfitsAt 8 := by decide +kernel
private theorem lowfitsAt_9 : lowfitsAt 9 := by decide +kernel
private theorem lowfitsAt_10 : lowfitsAt 10 := by decide +kernel

theorem low_fits : ∀ k < 11, lowfitsAt k := by
  intro k hk
  interval_cases k
  exacts [lowfitsAt_0, lowfitsAt_1, lowfitsAt_2, lowfitsAt_3, lowfitsAt_4, lowfitsAt_5, lowfitsAt_6, lowfitsAt_7, lowfitsAt_8, lowfitsAt_9, lowfitsAt_10]

theorem low_factors : ∀ k < 11, ∀ p ∈ lowPlus k ++ lowMinus k,
    (∀ t ∈ p.1, t.2 < 11) ∧ (∀ t ∈ p.2, t.2 < 11) ∧
    (p.1.map fun t => |t.1|).sum ≤ 4 ∧ (p.2.map fun t => |t.1|).sum ≤ 14 := by decide +kernel

theorem lowCol_spec {rnd : ℚ → ℚ} (hr : Nearest rnd) {a b : ℕ → ℤ}
    (hab : ∀ i < 11, ∀ j < 11, |a i * b j| ≤ 4 * (tight11 i * tight11 j)) {k : ℕ} (hk : k < 11) :
    ∃ h l : ℤ, lowCol rnd a b k = (0 + (h : ℚ) * 2 ^ mixWidth 521 11 k, (l : ℚ)) ∧
      h * 2 ^ mixWidth 521 11 k + l = mixMul 521 11 a b k ∧ |l| ≤ 24 * 2 ^ 47 ∧ |h| ≤ 31 * 2 ^ 47 := by
  obtain ⟨F1, n1, F2, n2, ic, cf, ⟨w1, w2⟩, tb⟩ := low_fits k hk
  have hr' : Nearest fun x => rnd (x / 2) * 2 := by
    simpa [div_eq_mul_inv] using hr.scale (-1)
  have gK : Grid 49 (3 * 2 ^ 100) := ⟨3 * 2 ^ 51, by norm_num⟩
  obtain ⟨h1, l1, r1, r2, r3⟩ := chain_forms' hr' hab F1 (H := 3 * 2 ^ 100) (δ := 0) (l₀ := 0)
    (by simp [Form.eval]) gK (by simp) (by simp)
  obtain ⟨h2, l2, s1, s2, s3⟩ := chain_forms' hr' hab F2 (H := 3 * 2 ^ 100) (δ := 0) (l₀ := 0)
    (by simp [Form.eval]) gK (by simp) (by simp)
  simp only [List.nil_append, add_zero, sub_zero, Int.cast_zero, List.length_map, List.map_map,
    Function.comp_def, Lin.eval_mul] at r1 r2 r3 s1 s2 s3
  have half := fun ps : List (Lin × Lin) => fmaChain_half rnd
    (ps.map fun p => ((p.1.eval a * p.2.eval b : ℤ) : ℚ)) (3 * 2 ^ 100) 0
  simp only [List.map_map, Function.comp_def, zero_div,
    show (3 * 2 ^ 100 / 2 : ℚ) = 3 * 2 ^ 99 by norm_num] at half
  have n1' : ((lowPlus k).length : ℤ) ≤ 6 := by exact_mod_cast n1
  have n2' : ((lowMinus k).length : ℤ) ≤ 6 := by exact_mod_cast n2
  have bl : |l1 - l2| ≤ 24 * 2 ^ 47 := (abs_sub _ _).trans (by linarith)
  have ev : (h1 - h2) * 2 ^ 49 + (l1 - l2) = (if lowRow k < 9 then 2 else 1) * (colForm k).eval a b := by
    rw [show (h1 - h2) * 2 ^ 49 + (l1 - l2) = h1 * 2 ^ 49 + l1 - (h2 * 2 ^ 49 + l2) by ring, r2, s2,
      Form.eval_eq a b (by simpa using F1.1), Form.eval_eq a b (by simpa using F2.1),
      Form.eval_eq a b ic, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun j hj => by
      linear_combination (a i * b j) * cf i (mem_range.1 hi) j (mem_range.1 hj)
  have ec : (colForm k).eval a b = mixMul 521 11 a b k := by
    rw [mixMul, sumTo_eq, colForm, Form.eval, List.map_map]; rfl
  have bc := Form.abs_eval_le ic hab
  have pw : (2 : ℤ) ^ (48 - mixWidth 521 11 k) * 2 ^ mixWidth 521 11 k = 2 ^ 48 := by
    rw [← pow_add]; congr 1; omega
  have pl : (2 : ℤ) ^ mixWidth 521 11 k ≤ 2 ^ 48 := pow_le_pow_right₀ (by norm_num) w2
  have bh : |h1 - h2| ≤ 2 ^ 53 := by simp only [abs_le] at bc bl ⊢; split_ifs at ev <;> omega
  have x1 : rnd ((3 * 2 ^ 100 + h1 * 2 ^ 49) / 2 - (3 * 2 ^ 100 + h2 * 2 ^ 49) / 2) = (h1 - h2) * 2 ^ 48 := by
    rw [show ((3 * 2 ^ 100 + h1 * 2 ^ 49) / 2 - (3 * 2 ^ 100 + h2 * 2 ^ 49) / 2 : ℚ)
      = (h1 - h2) * 2 ^ 48 by ring]
    exact hr.faithful.exact ⟨_, 48, bh, by push_cast; norm_num⟩
  have x2 : rnd (l1 / 2 - l2 / 2) = (l1 - l2) / 2 := by
    rw [← sub_div]
    exact hr.faithful.exact ⟨l1 - l2, -1, by linarith, by push_cast; ring⟩
  obtain ⟨H, l, e1, e2, e3⟩ : ∃ H l : ℤ, lowCol rnd a b k = ((H : ℚ) * 2 ^ 48, (l : ℚ)) ∧
      H * 2 ^ 48 + l = (colForm k).eval a b ∧ |l| ≤ 24 * 2 ^ 47 := by
    unfold lowCol
    simp only [half, r1, s1, x1, x2]
    split_ifs at ev ⊢
    · refine ⟨h1 - h2, (l1 - l2) / 2, ?_, by omega, by simp only [abs_le] at bl ⊢; omega⟩
      have : ((l1 - l2 : ℚ)) / 2 = ((l1 - l2) / 2 : ℤ) := by
        have : l1 - l2 = 2 * ((l1 - l2) / 2) := by omega
        have : (l1 - l2 : ℚ) = 2 * ((l1 - l2) / 2 : ℤ) := by exact_mod_cast this
        linarith
      rw [one_mul, one_mul, this, hr.faithful.exact_int (by simp only [abs_le] at bl ⊢; omega),
        hr.faithful.exact ⟨_, 48, bh, by push_cast; norm_num⟩]
      push_cast; rfl
    · refine ⟨2 * (h1 - h2), l1 - l2, ?_, by omega, bl⟩
      rw [hr.faithful.exact (x := 2 * ((h1 - h2) * 2 ^ 48)) ⟨_, 49, bh, by push_cast; norm_num; ring⟩,
        hr.faithful.exact (x := 2 * ((l1 - l2) / 2)) ⟨l1 - l2, 0, by linarith, by push_cast; ring⟩]
      push_cast; congr 1 <;> ring
  refine ⟨H * 2 ^ (48 - mixWidth 521 11 k), l, ?_, by rw [mul_assoc, pw, e2, ec], e3, ?_⟩
  · rw [e1, zero_add]
    congr 1
    exact_mod_cast (by rw [mul_assoc, pw] : H * 2 ^ 48
      = H * 2 ^ (48 - mixWidth 521 11 k) * 2 ^ mixWidth 521 11 k)
  · apply le_of_mul_le_mul_right _ (show (0 : ℤ) < 2 ^ mixWidth 521 11 k by positivity)
    rw [← abs_of_pos (show (0 : ℤ) < 2 ^ mixWidth 521 11 k by positivity), ← abs_mul,
      abs_of_pos (show (0 : ℤ) < 2 ^ mixWidth 521 11 k by positivity), mul_assoc, pw]
    rw [← e2] at bc
    simp only [abs_le] at bc e3 ⊢
    constructor <;> linarith [bc.1, bc.2, e3.1, e3.2]

/-- STATUS: the two-level Toeplitz matrix-vector product in double-precision floating point with rows 0 and 1 at half weight: 75 distinct
products. For integer limbs of size at most `2^49 + 2^8` whose products are at most four times those of tight
limbs, and an addend of six units, all factors (the second before its halving) are integers of at most `2^53`
in size, and in round to nearest `a b + e` comes out exact modulo `p` and tight. A model of the method,
not linked to machine code. -/
theorem toepMul521_four {rnd : ℚ → ℚ} {ri : ℚ → ℤ} (hr : Nearest rnd)
    (hri : ∀ y, |(ri y : ℚ) - y| ≤ 1 / 2)
    {a b e : ℕ → ℤ} (ha : ∀ i < 11, |a i| ≤ 2 ^ 49 + 2 ^ 8) (hb : ∀ i < 11, |b i| ≤ 2 ^ 49 + 2 ^ 8)
    (hab : ∀ i < 11, ∀ j < 11, |a i * b j| ≤ 4 * (tight11 i * tight11 j))
    (he : ∀ k < 11, |e k| ≤ 6 * (2 ^ 47 + 2 ^ 6)) :
    ((List.range 11).flatMap fun k => lowPlus k ++ lowMinus k).eraseDups.length = 75 ∧
    (∀ k < 11, ∀ p ∈ lowPlus k ++ lowMinus k, |p.1.eval a| ≤ 2 ^ 53 ∧ |p.2.eval b| ≤ 2 ^ 53) ∧
    ∃ r : ℕ → ℤ, (∀ k < 11, dblTail rnd ri 521 11 0 e (lowCol rnd a b) k = r k ∧ |r k| ≤ tight11 k) ∧
      mixVal 521 11 r ≡ mixVal 521 11 a * mixVal 521 11 b + mixVal 521 11 e [ZMOD 2 ^ 521 - 1] := by
  refine ⟨by decide +kernel, fun k hk p hp => ?_, ?_⟩
  · obtain ⟨f1, f2, f3, f4⟩ := low_factors k hk p hp
    exact ⟨(Lin.abs_eval_le ha f1).trans (by linarith), (Lin.abs_eval_le hb f2).trans (by linarith)⟩
  choose! h l H using fun k (hk : k < 11) => lowCol_spec hr hab hk
  have C : Columns 521 11 0 (lowCol rnd a b) (mixMul 521 11 a b)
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

/-- The model runs: large operands, with the executable rounding. -/
example : let r := fun k => (dblTail rne roundEven 521 11 0 (fun _ => 0)
      (lowCol rne (fun i => 2 * tight11 i - 1) (fun i => 1 - 2 * tight11 i)) k).num
    (mixVal 521 11 r + mixVal 521 11 (fun i => 2 * tight11 i - 1) ^ 2) % (2 ^ 521 - 1) = 0 := by
  decide +kernel

end NistP.Limbs
