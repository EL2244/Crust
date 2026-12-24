import NistP.Field.FmaKernel

/-!
# The symmetric multiplication for P-521 in eleven doubles

With `d i = a i · b i`, `a i · b j + a j · b i = d i + d j - (a i - a j)(b i - b j)` (Granger and Scott,
*Faster ECC over F_(2^521-1)*, ePrint 2014/852): 66 products of limbs for 121. With
`f i = mixIdx 521 11 i = 7 i mod 11`, column `k` needs every
`d i` once, and once more where `f i > f k`. So the `d i` are summed in one chain in the order of
falling `f i`; column `k` starts from a prefix of that chain, and the whole chain is added after two
pairs, which keeps all partial sums inside one binade.
-/
namespace NistP.Limbs
open Finset

/-- A bilinear form in the limbs, as a list of terms `c · a i · b j`. -/
abbrev Form := List (ℤ × ℕ × ℕ)

def Form.eval (a b : ℕ → ℤ) (ms : Form) : ℤ := (ms.map fun t => t.1 * (a t.2.1 * b t.2.2)).sum
def Form.coef (ms : Form) (i j : ℕ) : ℤ := (ms.map fun t => if t.2.1 = i ∧ t.2.2 = j then t.1 else 0).sum
def Form.bound (L : ℕ) (T : ℕ → ℤ) (ms : Form) : ℤ :=
  sumTo L fun i => sumTo L fun j => |ms.coef i j| * (T i * T j)

theorem Form.eval_eq {L : ℕ} (a b : ℕ → ℤ) {ms : Form} (h : ∀ t ∈ ms, t.2.1 < L ∧ t.2.2 < L) :
    ms.eval a b = ∑ i ∈ range L, ∑ j ∈ range L, ms.coef i j * (a i * b j) := by
  induction ms with
  | nil => simp [eval, coef]
  | cons t ms ih =>
    obtain ⟨h1, h2⟩ := h t List.mem_cons_self
    have := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    simp only [eval, coef, List.map_cons, List.sum_cons, add_mul, sum_add_distrib] at this ⊢
    rw [this]; congr 1
    rw [sum_eq_single_of_mem t.2.1 (mem_range.2 h1), sum_eq_single_of_mem t.2.2 (mem_range.2 h2)]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro i _ hi; simp [hi.symm]

theorem Form.abs_eval_le {L : ℕ} {a b T : ℕ → ℤ} {m : ℤ} {ms : Form}
    (h : ∀ t ∈ ms, t.2.1 < L ∧ t.2.2 < L)
    (hab : ∀ i < L, ∀ j < L, |a i * b j| ≤ m * (T i * T j)) : |ms.eval a b| ≤ m * ms.bound L T := by
  rw [eval_eq a b h, bound]
  simp only [sumTo_eq, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_))
  rw [abs_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hab i (mem_range.1 hi) j (mem_range.1 hj)) (abs_nonneg _)

theorem Form.eval_append (a b : ℕ → ℤ) (s t : Form) :
    Form.eval a b (s ++ t) = s.eval a b + t.eval a b := by simp [eval]

theorem Form.sum_eval (a b : ℕ → ℤ) (ts : List Form) :
    (ts.map fun t => ((t.eval a b : ℤ) : ℚ)).sum = (Form.eval a b ts.flatten : ℤ) := by
  induction ts with
  | nil => simp [eval]
  | cons t ts ih => simp [ih, eval_append]

/-- The side conditions of a chain in the binade of `1.5 · 2^100`: `s` is what the high part holds
before, up to `D`; `Λ` bounds the low part before. -/
def ChainFits (L : ℕ) (T : ℕ → ℤ) (m : ℤ) (s : Form) (ts : List Form) (D Λ : ℤ) : Prop :=
  (∀ t ∈ s ++ ts.flatten, t.2.1 < L ∧ t.2.2 < L) ∧
  (∀ t ∈ ts, m * t.bound L T + 2 ^ 47 ≤ 2 ^ 101) ∧
  (∀ k ≤ ts.length, m * Form.bound L T (s ++ (ts.take k).flatten) + D + k * 2 ^ 47 ≤ 2 ^ 99) ∧
  Λ + ts.length * 2 ^ 47 ≤ 2 ^ 53

instance (L : ℕ) (T : ℕ → ℤ) (m : ℤ) (s : Form) (ts : List Form) (D Λ : ℤ) :
    Decidable (ChainFits L T m s ts D Λ) := by unfold ChainFits; infer_instance

/-- STATUS: a chain whose products are bilinear forms in the limbs (products of limbs, of differences,
of block sums) is exact if the partial sums, as forms with their cancellations, pass a numeric
check. The chain runs in the binade of `1.5 · 2^100`, in round to nearest, and the factors are taken as
exact doubles. -/
theorem chain_forms {rnd : ℚ → ℚ} (hr : Nearest rnd) {L : ℕ} {a b T : ℕ → ℤ} {m D Λ δ l₀ : ℤ}
    (hab : ∀ i < L, ∀ j < L, |a i * b j| ≤ m * (T i * T j)) {s : Form} {ts : List Form}
    (hf : ChainFits L T m s ts D Λ) {H : ℚ} (hH : H = 3 * 2 ^ 99 + s.eval a b + δ) (gH : Grid 48 H)
    (hδ : |δ| ≤ D) (hl : |l₀| ≤ Λ) :
    ∃ h l : ℤ, fmaChain rnd H l₀ (ts.map fun t => ((t.eval a b : ℤ) : ℚ))
        = (3 * 2 ^ 99 + (h : ℚ) * 2 ^ 48, (l : ℚ)) ∧
      h * 2 ^ 48 + l = Form.eval a b (s ++ ts.flatten) + δ + l₀ ∧ |l - l₀| ≤ ts.length * 2 ^ 47 := by
  obtain ⟨f1, f2, f3, f4⟩ := hf
  have hδ' : |(δ : ℚ)| ≤ D := by exact_mod_cast hδ
  have hl' : |(l₀ : ℚ)| ≤ Λ := by exact_mod_cast hl
  have f4' : (Λ : ℚ) + ts.length * 2 ^ 47 ≤ 2 ^ 53 := by exact_mod_cast f4
  obtain ⟨t1, t2, ⟨l, t3⟩, t4⟩ := fmaChain_spec hr.faithful (f := 0) (g := 48) (by norm_num)
    (T := 2 ^ 53 * 2 ^ (48 : ℤ)) (ε := 2 ^ 47)
    (fun x hx => by have := hr.err hx; norm_num at this ⊢; exact this)
    (ts.map fun t => ((t.eval a b : ℤ) : ℚ)) gH (Grid.int l₀)
    (fun P h => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
      refine ⟨Grid.int _, ?_⟩
      have := Form.abs_eval_le (ms := t)
        (fun u hu => f1 u (List.mem_append_right _ (List.mem_flatten_of_mem ht hu))) hab
      have : |t.eval a b| + 2 ^ 47 ≤ 2 ^ 53 * 2 ^ 48 := by have := f2 t ht; linarith
      rw [zpow_ofNat]; exact_mod_cast this)
    (fun k hk => by
      rw [List.length_map] at hk
      have := Form.abs_eval_le (ms := s ++ (ts.take (k + 1)).flatten) (fun u hu => f1 u (by
        rcases List.mem_append.1 hu with hu | hu
        · exact List.mem_append_left _ hu
        · obtain ⟨t, ht, hu⟩ := List.mem_flatten.1 hu
          exact List.mem_append_right _ (List.mem_flatten_of_mem (List.mem_of_mem_take ht) hu))) hab
      have : |Form.eval a b (s ++ (ts.take (k + 1)).flatten)| + D + k * 2 ^ 47 ≤ 2 ^ 99 := by
        have := f3 (k + 1) hk; push_cast at this; linarith
      rw [Form.eval_append] at this
      have : |((s.eval a b : ℤ) : ℚ) + (Form.eval a b (ts.take (k + 1)).flatten : ℤ)| + D
        + k * 2 ^ 47 ≤ 2 ^ 99 := by exact_mod_cast this
      rw [← List.map_take, Form.sum_eval, hH, zpow_ofNat]
      have p := le_abs_self (((s.eval a b : ℤ) : ℚ) + (Form.eval a b (ts.take (k + 1)).flatten : ℤ))
      have q := neg_abs_le (((s.eval a b : ℤ) : ℚ) + (Form.eval a b (ts.take (k + 1)).flatten : ℤ))
      obtain ⟨_, _⟩ := abs_le.1 hδ'
      constructor <;> linarith)
    (by rw [List.length_map, zpow_zero]; linarith)
  obtain ⟨h, t5⟩ := t2.sub (⟨3 * 2 ^ 51, by norm_num⟩ : Grid 48 (3 * 2 ^ 99))
  rw [zpow_ofNat] at t5
  rw [zpow_zero, mul_one] at t3
  rw [Form.sum_eval, t3] at t1
  rw [t3, List.length_map] at t4
  refine ⟨h, l, Prod.ext (by simp only; linarith) t3, ?_, by exact_mod_cast t4⟩
  have : (h : ℚ) * 2 ^ 48 + l = (s.eval a b : ℤ) + (Form.eval a b ts.flatten : ℤ) + δ + l₀ := by
    linarith
  rw [Form.eval_append]; exact_mod_cast this

/-- The limbs in the order of falling `f i = 7 i mod 11`. -/
def symOrder : List ℕ := [3, 6, 9, 1, 4, 7, 10, 2, 5, 8, 0]
/-- The part of the diagonal chain from which column `k` starts. -/
def symPrefix (k : ℕ) : List ℕ := symOrder.take (10 - mixIdx 521 11 k)
/-- The five pairs of column `k`, in the order in which they are taken. -/
def symPairs (k : ℕ) : List (ℕ × ℕ) :=
  [[(8, 3), (5, 6), (2, 9), (10, 1), (7, 4)], [(0, 1), (8, 4), (5, 7), (2, 10), (9, 3)],
   [(0, 2), (8, 5), (10, 3), (7, 6), (4, 9)], [(0, 3), (8, 6), (5, 9), (2, 1), (10, 4)],
   [(0, 4), (8, 7), (5, 10), (1, 3), (9, 6)], [(0, 5), (2, 3), (10, 6), (7, 9), (4, 1)],
   [(0, 6), (8, 9), (5, 1), (2, 4), (10, 7)], [(0, 7), (8, 10), (5, 2), (4, 3), (1, 6)],
   [(0, 8), (5, 3), (2, 6), (10, 9), (7, 1)], [(0, 9), (8, 1), (5, 4), (2, 7), (6, 3)],
   [(0, 10), (8, 2), (7, 3), (4, 6), (1, 9)]].getD k []

section Model
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [Pow α ℕ] [IntCast α] [OfNat α 0] [OfNat α 2] [OfNat α 3]
  (rnd : α → α) (a b : ℕ → ℤ)

variable (α) in
def symDiag (i : ℕ) : α := a i * b i
/-- Minus the product of the two rounded differences, the wrap factor in the second operand. -/
def symPair (p : ℕ × ℕ) : α :=
  -(rnd (a p.1 - a p.2) *
    rnd (mixWrap 521 11 p.1 p.2 * b p.1 - mixWrap 521 11 p.1 p.2 * b p.2))

/-- High and low part of column `k`. -/
def symCol (k : ℕ) : α × α :=
  let K : α := 3 * 2 ^ 99
  let W := fmaChain rnd K 0 (symOrder.map (symDiag α a b))
  let r := fmaChain rnd K 0
    ((symPrefix k).map (symDiag α a b) ++ ((symPairs k).take 2).map (symPair rnd a b))
  fmaChain rnd (rnd (r.1 + rnd (W.1 - K))) (rnd (r.2 + W.2))
    (((symPairs k).drop 2).map (symPair rnd a b))
end Model

def diagForm (i : ℕ) : Form := [(1, i, i)]
def pairForm (p : ℕ × ℕ) : Form :=
  let w := mixWrap 521 11 p.1 p.2
  [(-w, p.1, p.1), (w, p.1, p.2), (w, p.2, p.1), (-w, p.2, p.2)]
def firstForms (k : ℕ) : List Form := (symPrefix k).map diagForm ++ ((symPairs k).take 2).map pairForm
def midForm (k : ℕ) : Form := (firstForms k).flatten ++ (symOrder.map diagForm).flatten
def colForm (k : ℕ) : Form :=
  (List.range 11).map fun i => (mixWrap 521 11 i ((k + 11 - i) % 11), i, (k + 11 - i) % 11)

/-- The numeric conditions on column `k`. -/
abbrev SymFits (k : ℕ) : Prop :=
    ChainFits 11 tight11 3 [] (firstForms k) 0 0 ∧ (firstForms k).length ≤ 12 ∧
    ChainFits 11 tight11 3 (midForm k) (((symPairs k).drop 2).map pairForm)
      (23 * 2 ^ 47) (23 * 2 ^ 47) ∧
    (symPairs k).length = 5 ∧ (∀ p ∈ symPairs k, p.1 < 11 ∧ p.2 < 11) ∧
    (∀ t ∈ colForm k, t.2.1 < 11 ∧ t.2.2 < 11) ∧
    (∀ i < 11, ∀ j < 11, Form.coef (midForm k ++ (((symPairs k).drop 2).map pairForm).flatten) i j
      = (colForm k).coef i j) ∧
    (47 ≤ mixWidth 521 11 k ∧ mixWidth 521 11 k ≤ 48) ∧
    3 * (colForm k).bound 11 tight11 + 26 * 2 ^ 47 ≤ 31 * 2 ^ 47 * 2 ^ mixWidth 521 11 k

-- one theorem a column, since all columns at once take the kernel more than 10 GB
private theorem symFits0 : SymFits 0 := by decide +kernel
private theorem symFits1 : SymFits 1 := by decide +kernel
private theorem symFits2 : SymFits 2 := by decide +kernel
private theorem symFits3 : SymFits 3 := by decide +kernel
private theorem symFits4 : SymFits 4 := by decide +kernel
private theorem symFits5 : SymFits 5 := by decide +kernel
private theorem symFits6 : SymFits 6 := by decide +kernel
private theorem symFits7 : SymFits 7 := by decide +kernel
private theorem symFits8 : SymFits 8 := by decide +kernel
private theorem symFits9 : SymFits 9 := by decide +kernel
private theorem symFits10 : SymFits 10 := by decide +kernel

theorem sym_fits : ChainFits 11 tight11 3 [] (symOrder.map diagForm) 0 0 ∧ ∀ k < 11, SymFits k := by
  refine ⟨by decide +kernel, fun k hk => ?_⟩
  interval_cases k
  exacts [symFits0, symFits1, symFits2, symFits3, symFits4, symFits5, symFits6, symFits7, symFits8, symFits9, symFits10]

theorem symCol_spec {rnd : ℚ → ℚ} (hr : Nearest rnd) {a b : ℕ → ℤ}
    (ha : ∀ i < 11, |a i| ≤ 2 ^ 51) (hb : ∀ i < 11, |b i| ≤ 2 ^ 51)
    (hab : ∀ i < 11, ∀ j < 11, |a i * b j| ≤ 3 * (tight11 i * tight11 j)) {k : ℕ} (hk : k < 11) :
    ∃ h l : ℤ, symCol rnd a b k = (3 * 2 ^ 99 + (h : ℚ) * 2 ^ mixWidth 521 11 k, (l : ℚ)) ∧
      h * 2 ^ mixWidth 521 11 k + l = mixMul 521 11 a b k ∧ |l| ≤ 26 * 2 ^ 47 ∧ |h| ≤ 31 * 2 ^ 47 := by
  obtain ⟨F0, F⟩ := sym_fits
  obtain ⟨F1, n1, F2, n2, ip, ic, cf, ⟨w1, w2⟩, tb⟩ := F k hk
  have gK : Grid 48 (3 * 2 ^ 99) := ⟨3 * 2 ^ 51, by norm_num⟩
  have dg : ∀ l : List ℕ, l.map (symDiag ℚ a b)
      = (l.map diagForm).map fun t => ((t.eval a b : ℤ) : ℚ) := fun l => by
    rw [List.map_map]; exact List.map_congr_left fun i _ => by simp [symDiag, diagForm, Form.eval]
  have pr : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, p ∈ symPairs k) → l.map (symPair rnd a b)
      = (l.map pairForm).map fun t => ((t.eval a b : ℤ) : ℚ) := fun l hl => by
    rw [List.map_map]
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨p1, p2⟩ := ip p (hl p hp)
    obtain ⟨_, _⟩ := abs_le.1 (ha _ p1); obtain ⟨_, _⟩ := abs_le.1 (ha _ p2)
    obtain ⟨_, _⟩ := abs_le.1 (hb _ p1); obtain ⟨_, _⟩ := abs_le.1 (hb _ p2)
    have x1 := hr.faithful.exact_int (x := a p.1 - a p.2) (abs_le.2 ⟨by linarith, by linarith⟩)
    have x2 := hr.faithful.exact_int
      (x := mixWrap 521 11 p.1 p.2 * b p.1 - mixWrap 521 11 p.1 p.2 * b p.2)
      (by unfold mixWrap; split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩)
    push_cast at x1 x2
    simp only [symPair, x1, x2, Function.comp, pairForm, Form.eval, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    push_cast; ring
  obtain ⟨hW, lW, W1, W2, W3⟩ := chain_forms hr hab F0 (H := 3 * 2 ^ 99) (δ := 0) (l₀ := 0)
    (by simp [Form.eval]) gK (by simp) (by simp)
  obtain ⟨h1, l1, r1, r2, r3⟩ := chain_forms hr hab F1 (H := 3 * 2 ^ 99) (δ := 0) (l₀ := 0)
    (by simp [Form.eval]) gK (by simp) (by simp)
  simp only [List.nil_append, add_zero, sub_zero, Int.cast_zero] at W1 W2 W3 r1 r2 r3
  have W3' : |lW| ≤ 11 * 2 ^ 47 := W3
  have r3' : |l1| ≤ 12 * 2 ^ 47 := by have : ((firstForms k).length : ℤ) ≤ 12 := by exact_mod_cast n1
                                      linarith
  have bl : |l1 + lW| ≤ 23 * 2 ^ 47 := (abs_add_le _ _).trans (by linarith)
  have bW := Form.abs_eval_le (fun t ht => F0.1 t ht) hab
  have bW' := F0.2.2.1 11 (by decide)
  have bM := Form.abs_eval_le (ms := midForm k) (fun t ht => F2.1 t (List.mem_append_left _ ht)) hab
  have bM' := F2.2.2.1 0 (Nat.zero_le _)
  simp only [List.take_zero, List.flatten_nil, List.append_nil, Nat.cast_zero, zero_mul] at bM'
  rw [List.take_of_length_le (by decide)] at bW'
  simp only [List.nil_append] at bW bW'
  have em : (midForm k).eval a b = (h1 + hW) * 2 ^ 48 + (l1 + lW) := by
    rw [midForm, Form.eval_append, ← r2, ← W2]; ring
  have b1 : |hW| ≤ 2 ^ 53 := by rw [← W2] at bW; simp only [abs_le] at bW W3' ⊢; omega
  have b2 : |3 * 2 ^ 51 + (h1 + hW)| ≤ 2 ^ 53 := by rw [em] at bM; simp only [abs_le] at bM bl ⊢; omega
  have x1 : rnd (hW * 2 ^ 48) = hW * 2 ^ 48 := hr.faithful.exact ⟨hW, 48, b1, by norm_num⟩
  have x2 : rnd (3 * 2 ^ 99 + h1 * 2 ^ 48 + hW * 2 ^ 48) = 3 * 2 ^ 99 + h1 * 2 ^ 48 + hW * 2 ^ 48 :=
    hr.faithful.exact ⟨_, 48, b2, by push_cast; norm_num; ring⟩
  obtain ⟨h, l, s1, s2, s3⟩ := chain_forms hr hab F2
    (H := 3 * 2 ^ 99 + h1 * 2 ^ 48 + hW * 2 ^ 48) (δ := -(l1 + lW)) (l₀ := l1 + lW)
    (by rw [em]; push_cast; ring) ⟨3 * 2 ^ 51 + (h1 + hW), by push_cast; norm_num; ring⟩
    (by rwa [abs_neg]) bl
  have ev : h * 2 ^ 48 + l = (colForm k).eval a b := by
    rw [s2, Form.eval_eq a b F2.1, Form.eval_eq a b ic, add_assoc, neg_add_cancel, add_zero]
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
      rw [cf i (mem_range.1 hi) j (mem_range.1 hj)]
  have ec : (colForm k).eval a b = mixMul 521 11 a b k := by
    rw [mixMul, sumTo_eq, colForm, Form.eval, List.map_map]; rfl
  have bl' : |l| ≤ 26 * 2 ^ 47 := by
    simp only [List.length_map, List.length_drop, n2] at s3
    simp only [abs_le] at s3 bl ⊢; omega
  have bc := Form.abs_eval_le ic hab
  have pw : (2 : ℤ) ^ (48 - mixWidth 521 11 k) * 2 ^ mixWidth 521 11 k = 2 ^ 48 := by
    rw [← pow_add]; congr 1; omega
  refine ⟨h * 2 ^ (48 - mixWidth 521 11 k), l, ?_, by rw [mul_assoc, pw, ev, ec], bl', ?_⟩
  · unfold symCol
    simp only [dg, pr _ fun p hp => List.mem_of_mem_take hp, pr _ fun p hp => List.mem_of_mem_drop hp,
      ← List.map_append]
    rw [W1, show (symPrefix k).map diagForm ++ ((symPairs k).take 2).map pairForm = firstForms k from rfl,
      r1]
    simp only [add_sub_cancel_left, x1, x2]
    rw [← Int.cast_add, hr.faithful.exact_int (by linarith), s1]
    congr 2
    exact_mod_cast (by rw [mul_assoc, pw] : h * 2 ^ 48 = h * 2 ^ (48 - mixWidth 521 11 k) * 2 ^ mixWidth 521 11 k)
  · apply le_of_mul_le_mul_right _ (show (0 : ℤ) < 2 ^ mixWidth 521 11 k by positivity)
    rw [← abs_of_pos (show (0 : ℤ) < 2 ^ mixWidth 521 11 k by positivity), ← abs_mul,
      abs_of_pos (show (0 : ℤ) < 2 ^ mixWidth 521 11 k by positivity), mul_assoc, pw]
    rw [← ev] at bc
    simp only [abs_le] at bc bl' ⊢
    constructor <;> linarith [bc.1, bc.2, bl'.1, bl'.2]

/-- STATUS: the symmetric multiplication for P-521 in eleven doubles (11 products of limbs and 55 of differences, see
`symPairs_count`; the columns started
from prefixes of the diagonal chain at `1.5 · 2^100`): for integer limbs of size at most `2^51` whose
products are at most three times those of tight limbs, and an addend of six units, `a b + e` comes out
exact modulo `p` and tight. -/
theorem symMul521 {rnd : ℚ → ℚ} {ri : ℚ → ℤ} (hr : Nearest rnd) (hri : ∀ y, |(ri y : ℚ) - y| ≤ 1 / 2)
    {a b e : ℕ → ℤ} (ha : ∀ i < 11, |a i| ≤ 2 ^ 51) (hb : ∀ i < 11, |b i| ≤ 2 ^ 51)
    (hab : ∀ i < 11, ∀ j < 11, |a i * b j| ≤ 3 * (tight11 i * tight11 j))
    (he : ∀ k < 11, |e k| ≤ 6 * (2 ^ 47 + 2 ^ 6)) :
    ∃ r : ℕ → ℤ, (∀ k < 11, dblTail rnd ri 521 11 (3 * 2 ^ 99) e (symCol rnd a b) k = r k ∧
        |r k| ≤ tight11 k) ∧
      mixVal 521 11 r ≡ mixVal 521 11 a * mixVal 521 11 b + mixVal 521 11 e [ZMOD 2 ^ 521 - 1] := by
  choose! h l H using fun k (hk : k < 11) => symCol_spec hr ha hb hab hk
  have C : Columns 521 11 (3 * 2 ^ 99) (symCol rnd a b) (mixMul 521 11 a b)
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

/-- The columns use 55 pairs of limbs, each once. -/
theorem symPairs_count : ((List.range 11).flatMap symPairs).length = 55 ∧
    ((List.range 11).flatMap symPairs).Nodup := by decide +kernel

/-- Adding the diagonal after all five pairs does not pass the check. -/
example : ¬ ChainFits 11 tight11 3 [] ((symPrefix 8).map diagForm ++ (symPairs 8).map pairForm) 0 0 := by
  decide +kernel

end NistP.Limbs
