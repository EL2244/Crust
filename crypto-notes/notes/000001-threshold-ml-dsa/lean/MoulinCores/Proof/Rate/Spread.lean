import Common.Tools.Mean

/-! # Convex order against sums of fair signs -/
noncomputable section
namespace MoulinCores.Rate
open Common Finset
open scoped ENNReal
variable {α β : Type} {Φ : ℝ → ℝ}

/-- The mean of `Φ (a ± w₁ ± w₂ ± ⋯)` over fair signs. -/
def spread : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], Φ, a => Φ a
  | w :: ws, Φ, a => (spread ws Φ (a + w) + spread ws Φ (a - w)) / 2
/-- A convex function that is not negative. -/
structure Bowl (Φ : ℝ → ℝ) : Prop where
  convex : ∀ x y t, 0 ≤ t → t ≤ 1 → Φ (t * x + (1 - t) * y) ≤ t * Φ x + (1 - t) * Φ y
  nonneg : ∀ x, 0 ≤ Φ x

theorem Bowl.spread (h : Bowl Φ) : ∀ ws, Bowl (spread ws Φ)
  | [] => h
  | w :: ws => by
    have ih := h.spread ws
    refine ⟨fun x y t t0 t1 => ?_, fun x => div_nonneg (add_nonneg (ih.nonneg _) (ih.nonneg _)) zero_le_two⟩
    have a := ih.convex (x + w) (y + w) t t0 t1
    have b := ih.convex (x - w) (y - w) t t0 t1
    rw [show t * (x + w) + (1 - t) * (y + w) = t * x + (1 - t) * y + w by ring] at a
    rw [show t * (x - w) + (1 - t) * (y - w) = t * x + (1 - t) * y - w by ring] at b
    simp only [Rate.spread]
    linarith
theorem Bowl.pair (h : Bowl Φ) {x w : ℝ} (hx : |x| ≤ w) (a : ℝ) : Φ (a + x) + Φ (a - x) ≤ Φ (a + w) + Φ (a - w) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rcases (show 0 ≤ w by linarith).eq_or_lt with rfl | hw
  · rw [show x = 0 by linarith]
  have t0 : 0 ≤ (w + x) / (2 * w) := div_nonneg (by linarith) (by linarith)
  have t1 : (w + x) / (2 * w) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have p := h.convex (a + w) (a - w) _ t0 t1
  have p' := h.convex (a - w) (a + w) _ t0 t1
  rw [show (w + x) / (2 * w) * (a + w) + (1 - (w + x) / (2 * w)) * (a - w) = a + x by field_simp; ring] at p
  rw [show (w + x) / (2 * w) * (a - w) + (1 - (w + x) / (2 * w)) * (a + w) = a - x by field_simp; ring] at p'
  linarith
theorem spread_append (ws vs : List ℝ) (Φ : ℝ → ℝ) (a : ℝ) : spread (ws ++ vs) Φ a = spread ws (spread vs Φ) a := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih => simp only [List.cons_append, spread, ih]
theorem Bowl.le_spread (h : Bowl Φ) : ∀ (ws : List ℝ) (a : ℝ), Φ a ≤ Rate.spread ws Φ a
  | [], _ => le_rfl
  | w :: ws, a => by
    have := (h.spread ws).convex (a + w) (a - w) (1 / 2) (by norm_num) (by norm_num)
    rw [show 1 / 2 * (a + w) + (1 - 1 / 2) * (a - w) = a by ring] at this
    have := h.le_spread ws a
    simp only [Rate.spread]
    linarith

/-- The value `f` under `μ` lies under the sum of signs with the weights `ws`, in convex order. -/
def Under (μ : PMF α) (f : α → ℝ) (ws : List ℝ) : Prop :=
  ∀ Φ, Bowl Φ → ∀ a, mean μ (fun x => .ofReal (Φ (a + f x))) ≤ .ofReal (spread ws Φ a)

theorem Under.two {μ : PMF α} {f : α → ℝ} {ws vs : List ℝ} {ν : α → PMF β} {g : α → β → ℝ} (h : Under μ f ws)
    (h' : ∀ x, Under (ν x) (g x) vs) (hΦ : Bowl Φ) (a : ℝ) :
    mean μ (fun x => mean (ν x) fun y => .ofReal (Φ (a + (f x + g x y)))) ≤ .ofReal (spread (ws ++ vs) Φ a) := by
  rw [spread_append]
  refine le_trans (mean_mono _ fun x _ => ?_) (h _ (hΦ.spread vs) a)
  simpa only [add_assoc] using h' x Φ hΦ (a + f x)
theorem mean_each_succ {n : ℕ} (p : Fin (n + 1) → PMF α) (g : (Fin (n + 1) → α) → ℝ≥0∞) :
    mean (each (n + 1) p) g = mean (p 0) fun a => mean (each n fun j => p j.succ) fun w => g (Fin.cons a w) := by
  show mean ((p 0).bind fun a => (each n fun j => p j.succ).bind fun w => PMF.pure (Fin.cons a w)) g = _
  simp
/-- `m` copies of a list of weights. -/
def copies (m : ℕ) (ws : List ℝ) : List ℝ := (List.replicate m ws).flatten
theorem copies_succ (m : ℕ) (ws : List ℝ) : copies (m + 1) ws = ws ++ copies m ws := by simp [copies, List.replicate_succ]
/-- A sum of independent values with factors of size at most 1. -/
theorem Under.sum {μ : PMF α} {g : α → ℝ} {ws : List ℝ} (h : Under μ g ws) (h' : Under μ (fun x => -g x) ws) :
    ∀ (n : ℕ) (c : Fin n → ℤ) (m : ℕ), (∀ j, |c j| ≤ 1) → ∑ j, |c j| ≤ m →
      Under (each n fun _ => μ) (fun x => ∑ j, c j * g (x j)) (copies m ws)
  | 0, _, m, _, _ => fun Φ hΦ a => mean_le _ fun _ _ => ENNReal.ofReal_le_ofReal (by simpa using hΦ.le_spread _ a)
  | n + 1, c, m, h1, hm => fun Φ hΦ a => by
    rw [mean_each_succ]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hm ⊢
    have c0 := h1 0
    have rest : 0 ≤ ∑ j : Fin n, |c j.succ| := sum_nonneg fun _ _ => abs_nonneg _
    rcases (show c 0 = 0 ∨ c 0 = 1 ∨ c 0 = -1 by have := abs_le.1 c0; omega) with e | e | e
    · simp only [e, Int.cast_zero, zero_mul, zero_add, abs_zero, mean_const] at hm ⊢
      exact Under.sum h h' n _ m (fun j => h1 j.succ) hm Φ hΦ a
    all_goals
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by simp only [e, abs_one, abs_neg] at hm; omega⟩
      have ih := Under.sum h h' n (fun j => c j.succ) m (fun j => h1 j.succ) (by
        simp only [e, abs_one, abs_neg] at hm; push_cast at hm; omega)
      rw [copies_succ, e]
    · simpa only [Int.cast_one, one_mul] using h.two (fun _ => ih) hΦ a
    · simpa only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] using h'.two (fun _ => ih) hΦ a

/-! ## Uniform values on a range -/
/-- The mean over `0, …, n - 1`. -/
def avg (n : ℕ) (F : ℕ → ℝ) : ℝ := (∑ r ∈ range n, F r) / n
theorem mean_range (n : ℕ) [NeZero n] {F : ℕ → ℝ} (h : ∀ r, 0 ≤ F r) :
    mean (unif (Fin n)) (fun x => .ofReal (F x)) = .ofReal (avg n F) := by
  rw [mean_unif, avg, ENNReal.ofReal_div_of_pos (by exact_mod_cast NeZero.pos n), ENNReal.ofReal_natCast, Fintype.card_fin,
    ENNReal.ofReal_sum_of_nonneg fun r _ => h r, Fin.sum_univ_eq_sum_range fun r => ENNReal.ofReal (F r)]
theorem sum_blocks (n m : ℕ) (F : ℕ → ℝ) : ∑ r ∈ range (n * m), F r = ∑ u ∈ range m, ∑ r ∈ range n, F (n * u + r) := by
  induction m with
  | zero => simp
  | succ m ih => rw [mul_add_one, sum_range_add, ih, sum_range_succ]
theorem avg_blocks (n m : ℕ) (F : ℕ → ℝ) : avg (n * m) F = avg m fun u => avg n fun r => F (n * u + r) := by
  simp only [avg, sum_blocks, ← sum_div, Nat.cast_mul, div_div]
theorem avg_le {n : ℕ} (hn : 0 < n) {F : ℕ → ℝ} {b : ℝ} (h : ∀ r < n, F r ≤ b) : avg n F ≤ b := by
  rw [avg, div_le_iff₀ (by exact_mod_cast hn), mul_comm, ← nsmul_eq_mul]
  simpa using sum_le_card_nsmul (range n) F b fun r hr => h r (mem_range.1 hr)
theorem avg_congr {n : ℕ} {F G : ℕ → ℝ} (h : ∀ r < n, F r = G r) : avg n F = avg n G := by
  rw [avg, avg, sum_congr rfl fun r hr => h r (mem_range.1 hr)]
theorem avg_two (F : ℕ → ℝ) : avg 2 F = (F 0 + F 1) / 2 := by simp [avg, sum_range_succ]
/-- A uniform value on `n` points, centred, lies under the signs `ws`. -/
def Centred (n : ℕ) (ws : List ℝ) : Prop := ∀ Φ, Bowl Φ → ∀ a, avg n (fun r => Φ (a + (r - (n - 1) / 2))) ≤ spread ws Φ a
theorem avg_reflect (n : ℕ) (Φ : ℝ → ℝ) (a : ℝ) :
    avg n (fun r => Φ (a - (r - (n - 1) / 2))) = avg n fun r => Φ (a + (r - (n - 1) / 2)) := by
  rw [avg, avg, ← sum_range_reflect]
  refine congrArg (· / (n : ℝ)) (sum_congr rfl fun r hr => congrArg Φ ?_)
  have := mem_range.1 hr
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast; ring
theorem Centred.one {n : ℕ} (hn : 0 < n) {w : ℝ} (hw : ((n : ℝ) - 1) / 2 ≤ w) : Centred n [w] := fun Φ hΦ a => by
  have e := avg_reflect n Φ a
  have : avg n (fun r => (Φ (a + (r - (n - 1) / 2)) + Φ (a - (r - (n - 1) / 2))) / 2) ≤ (Φ (a + w) + Φ (a - w)) / 2 :=
    avg_le hn fun r hr => div_le_div_of_nonneg_right (hΦ.pair (abs_le.2 ⟨by
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith, by
      have : (r : ℝ) + 1 ≤ n := by exact_mod_cast hr
      linarith⟩) a) zero_le_two
  simp only [avg, ← sum_div, sum_add_distrib, spread] at this e ⊢
  rw [div_right_comm, add_div, e] at this
  linarith
theorem Centred.double {n : ℕ} {ws : List ℝ} {w : ℝ} (h : Centred n ws) (hw : (n : ℝ) / 2 ≤ w) : Centred (n * 2) (w :: ws) :=
  fun Φ hΦ a => by
  rw [avg_blocks, avg_two]
  have a0 := h Φ hΦ (a - n / 2)
  have a1 := h Φ hΦ (a + n / 2)
  have p := (hΦ.spread ws).pair (x := n / 2) (w := w) (by rwa [abs_of_nonneg (by positivity)]) a
  have e0 : avg n (fun r => Φ (a + (((n * 0 + r : ℕ) : ℝ) - ((n * 2 : ℕ) - 1) / 2))) =
      avg n fun r => Φ (a - n / 2 + (r - (n - 1) / 2)) := avg_congr fun r _ => congrArg Φ (by push_cast; ring)
  have e1 : avg n (fun r => Φ (a + (((n * 1 + r : ℕ) : ℝ) - ((n * 2 : ℕ) - 1) / 2))) =
      avg n fun r => Φ (a + n / 2 + (r - (n - 1) / 2)) := avg_congr fun r _ => congrArg Φ (by push_cast; ring)
  simp only [spread]
  rw [e0, e1]
  linarith
theorem centred_low : Centred 8192 [2048, 1024, 512, 256, 256] :=
  (((((Centred.one (n := 512) (w := 256) (by norm_num) (by norm_num)).double (w := 256) (by norm_num)).double (w := 512)
    (by norm_num)).double (w := 1024) (by norm_num)).double (w := 2048) (by norm_num) :)
theorem centred_rest : Centred 4092 [1024, 512, 512] :=
  (((Centred.one (n := 1023) (w := 512) (by norm_num) (by norm_num)).double (w := 512) (by norm_num)).double (w := 1024)
    (by norm_num) :)

end MoulinCores.Rate
