import Refine.Flat.Proof.Table.Diagram
/-! # A test that a diagram holds a sparse table

The test walks down the upper levels with a list of entries, and down the lower levels with a number that holds one bit
for each point. It is written with recursors, and numbers are computed before they are used, so that the kernel runs it
fast. -/
namespace Refine.Flat.Table

noncomputable section
/-- k at the value of n. -/
def lit {α : Type} (n : ℕ) (k : ℕ → α) : α := @Nat.rec (fun _ => α) (k 0) (fun m _ => k (Nat.succ m)) n
theorem lit_at {α : Type} (n : ℕ) (k : ℕ → α) : lit n k = k n := by cases n <;> rfl
/-- Bit c of x is clear. -/
def clear (x c : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight x c) 1) 0
theorem clear_eq (x c : ℕ) : clear x c = !x.testBit c := by
  have : Nat.land (Nat.shiftRight x c) 1 = (x >>> c) % 2 := Nat.and_one_is_mod _
  rw [clear, this, Nat.testBit, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (x >>> c) with h | h <;> rw [h] <;> rfl
def inside (s e i : ℕ) : Bool := cond (Nat.ble s i) (Nat.ble (Nat.succ i) e) false
theorem inside_iff {s e i : ℕ} : inside s e i = true ↔ s ≤ i ∧ i < e := by
  simp [inside, Bool.cond_eq_ite, Nat.ble_eq]

/-- The children of a node, handed to a test. -/
abbrev Kids : Type := ℕ → (ℕ → ℕ → Bool) → Bool
variable (kids : Kids)

/-- The lower levels, each with its first node, its end and the width of half the table. -/
def lower (lv : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → Bool :=
  @List.rec _ (fun _ => ℕ → ℕ → Bool)
    (fun i m => cond (Nat.beq i 0) (Nat.beq m 0) (cond (Nat.beq i 1) (Nat.beq m 1) false))
    (fun l _ ih i m => cond (Nat.beq i 0) (Nat.beq m 0)
      (lit (Nat.mod m (Nat.shiftLeft 1 l.2.2)) fun m₀ => lit (Nat.shiftRight m l.2.2) fun m₁ =>
        cond (inside l.1 l.2.1 i) (kids i fun a b => cond (ih a m₀) (ih b m₁) false) (cond (ih i m₀) (ih i m₁) false))) lv
/-- The entries by bit c of their keys. -/
def split (c : ℕ) (k : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool :=
  @List.rec _ (fun _ => List (ℕ × ℕ) → List (ℕ × ℕ) → Bool) k
    (fun e _ ih a₀ a₁ => cond (clear e.1 c) (ih (e :: a₀) a₁) (ih a₀ (e :: a₁))) es
def xorAll (es : List (ℕ × ℕ)) : ℕ := @List.rec _ (fun _ => ℕ) 0 (fun e _ r => Nat.xor e.2 r) es
def empty (es : List (ℕ × ℕ)) : Bool := @List.rec _ (fun _ => Bool) true (fun _ _ _ => false) es
/-- The upper levels, each with its coordinate, its first node and its end. The coordinates in fm have the bits of fv. -/
def upper (fm fv : ℕ) (leaf : ℕ → ℕ → Bool) (lv : List (ℕ × ℕ × ℕ)) : ℕ → List (ℕ × ℕ) → Bool :=
  @List.rec _ (fun _ => ℕ → List (ℕ × ℕ) → Bool)
    (fun i es => lit (xorAll es) (leaf i))
    (fun l _ ih i es => cond (cond (Nat.beq i 0) (empty es) false) true
      (cond (clear fm l.1)
        (split l.1 (fun e₀ e₁ => cond (inside l.2.1 l.2.2 i) (kids i fun a b => cond (ih a e₀) (ih b e₁) false)
          (cond (ih i e₀) (ih i e₁) false)) es [] [])
        (cond (inside l.2.1 l.2.2 i) (kids i fun a b => cond (clear fv l.1) (ih a es) (ih b es)) (ih i es)))) lv
end

variable (w : ℕ → ℕ)
def lowerSpans : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => []
  | k + 1 => (start w k, start w (k + 1), 2 ^ k) :: lowerSpans k
def upperSpans (k₀ : ℕ) : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => []
  | j + 1 => (coord w (k₀ + j), start w (k₀ + j), start w (k₀ + j + 1)) :: upperSpans k₀ j
/-- The place of the point x in a table over the first k levels. -/
def place (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => place x k + if x.testBit (coord w k) then 2 ^ k else 0
/-- The key has the bits of x on the coordinates of the upper levels that are not fixed. -/
def agree (fm k₀ x key : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 => (fm.testBit (coord w (k₀ + j)) || key.testBit (coord w (k₀ + j)) == x.testBit (coord w (k₀ + j))) &&
      agree fm k₀ x key j
/-- The parity of the entries that pass. -/
def par {α : Type} (f : α → Bool) : List α → Bool
  | [] => false
  | e :: l => f e ^^ par f l

variable {w} {kids : Kids} {K : ℕ}
theorem place_lt (x : ℕ) : ∀ k, place w x k < 2 ^ k
  | 0 => Nat.one_pos
  | k + 1 => by have := place_lt x k; rw [place, pow_succ]; split <;> omega
theorem nodeBit_zero (x : ℕ) : ∀ k, nodeBit w x k 0 = false
  | 0 => rfl
  | k + 1 => by rw [nodeBit, if_neg (by have := two_le_start (w := w) k; omega), nodeBit_zero x k]
theorem both {a b : Bool} : cond a b false = true ↔ a = true ∧ b = true := by cases a <;> simp
theorem par_congr {α : Type} {f g : α → Bool} : ∀ {l : List α}, (∀ e ∈ l, f e = g e) → par f l = par g l
  | [], _ => rfl
  | e :: l, h => by rw [par, par, h e (by simp), par_congr fun e he => h e (by simp [he])]

/-- The children are right for all nodes of the first K levels. -/
def Serves (w : ℕ → ℕ) (K : ℕ) (kids : Kids) : Prop := ∀ i k, 2 ≤ i → i < start w K → kids i k = k (low w i) (high w i)
theorem Serves.at (h : Serves w K kids) {k i : ℕ} (hk : k < K) (hi : start w k ≤ i ∧ i < start w (k + 1)) (f) :
    kids i f = f (low w i) (high w i) :=
  h i f ((two_le_start k).trans hi.1) (hi.2.trans_le (start_mono hk))

theorem lower_sound (h : Serves w K kids) (x : ℕ) : ∀ k ≤ K, ∀ i m, lower kids (lowerSpans w k) i m = true →
    nodeBit w x k i = m.testBit (place w x k)
  | 0, _, i, m, e => by
    change cond (Nat.beq i 0) (Nat.beq m 0) (cond (Nat.beq i 1) (Nat.beq m 1) false) = true at e
    by_cases h0 : i = 0
    · subst h0; rw [Nat.eq_of_beq_eq_true e]; simp [nodeBit]
    · rw [Bool.cond_eq_ite, if_neg (by simpa using h0), both] at e
      rw [Nat.eq_of_beq_eq_true e.1, Nat.eq_of_beq_eq_true e.2]; simp [nodeBit, place]
  | k + 1, hk, i, m, e => by
    have ih := lower_sound h x k (by omega)
    change cond (Nat.beq i 0) (Nat.beq m 0) (lit (m % (1 <<< 2 ^ k)) fun m₀ => lit (m >>> 2 ^ k) fun m₁ =>
      cond (inside (start w k) (start w (k + 1)) i)
        (kids i fun a b => cond (lower kids (lowerSpans w k) a m₀) (lower kids (lowerSpans w k) b m₁) false)
        (cond (lower kids (lowerSpans w k) i m₀) (lower kids (lowerSpans w k) i m₁) false)) = true at e
    by_cases h0 : i = 0
    · subst h0; rw [Nat.eq_of_beq_eq_true e, nodeBit_zero, Nat.zero_testBit]
    rw [Bool.cond_eq_ite, if_neg (by simpa using h0), lit_at, lit_at, Nat.one_shiftLeft, Bool.cond_eq_ite] at e
    have lo : (m % 2 ^ 2 ^ k).testBit (place w x k) = m.testBit (place w x k) := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true (place_lt x k), Bool.true_and]
    have hi : (m >>> 2 ^ k).testBit (place w x k) = m.testBit (place w x k + 2 ^ k) := by
      rw [Nat.testBit_shiftRight, Nat.add_comm]
    rw [nodeBit, place]
    by_cases hin : start w k ≤ i ∧ i < start w (k + 1)
    · rw [if_pos (inside_iff.2 hin), h.at (by omega) hin, both] at e
      rw [if_pos hin]
      split
      · rw [ih _ _ e.2, hi]
      · rw [ih _ _ e.1, lo, Nat.add_zero]
    · rw [if_neg (mt inside_iff.1 hin), both] at e
      rw [if_neg hin]
      split
      · rw [ih _ _ e.2, hi]
      · rw [ih _ _ e.1, lo, Nat.add_zero]

theorem split_spec (c : ℕ) : ∀ es a₀ a₁ : List (ℕ × ℕ), ∃ l₀ l₁, (∀ k, split c k es a₀ a₁ = k l₀ l₁) ∧ ∀ f,
    par f l₀ = (par (fun e => !e.1.testBit c && f e) es ^^ par f a₀) ∧
      par f l₁ = (par (fun e => e.1.testBit c && f e) es ^^ par f a₁)
  | [], a₀, a₁ => ⟨a₀, a₁, fun _ => rfl, fun _ => by simp [par]⟩
  | e :: es, a₀, a₁ => by
    have step (k) : split c k (e :: es) a₀ a₁ =
        cond (clear e.1 c) (split c k es (e :: a₀) a₁) (split c k es a₀ (e :: a₁)) := rfl
    cases hb : e.1.testBit c
    · obtain ⟨l₀, l₁, h1, h2⟩ := split_spec c es (e :: a₀) a₁
      refine ⟨l₀, l₁, fun k => by rw [step, clear_eq, hb, ← h1 k]; rfl, fun f => ?_⟩
      rw [(h2 f).1, (h2 f).2]
      simp [par, hb, Bool.xor_comm, Bool.xor_left_comm]
    · obtain ⟨l₀, l₁, h1, h2⟩ := split_spec c es a₀ (e :: a₁)
      refine ⟨l₀, l₁, fun k => by rw [step, clear_eq, hb, ← h1 k]; rfl, fun f => ?_⟩
      rw [(h2 f).1, (h2 f).2]
      simp [par, hb, Bool.xor_comm, Bool.xor_left_comm]
theorem xorAll_testBit (y : ℕ) : ∀ es, (xorAll es).testBit y = par (fun e => e.2.testBit y) es
  | [] => Nat.zero_testBit y
  | e :: es => by rw [par, ← xorAll_testBit y es, ← Nat.testBit_xor]; rfl

theorem upper_sound (h : Serves w K kids) {fm fv k₀ x : ℕ} (hx : ∀ c, fm.testBit c → x.testBit c = fv.testBit c) :
    ∀ j, k₀ + j ≤ K → ∀ i es, upper kids fm fv (lower kids (lowerSpans w k₀)) (upperSpans w k₀ j) i es = true →
      nodeBit w x (k₀ + j) i = par (fun e => agree w fm k₀ x e.1 j && e.2.testBit (place w x k₀)) es
  | 0, hk, i, es, e => by
    change lit (xorAll es) (lower kids (lowerSpans w k₀) i) = true at e
    rw [lit_at] at e
    rw [Nat.add_zero, lower_sound h x k₀ hk i _ e, xorAll_testBit]; rfl
  | j + 1, hk, i, es, e => by
    have ih := upper_sound (k₀ := k₀) h hx j (by omega)
    set U := upper kids fm fv (lower kids (lowerSpans w k₀)) (upperSpans w k₀ j) with hU
    set c := coord w (k₀ + j) with hc
    change cond (cond (Nat.beq i 0) (empty es) false) true (cond (clear fm c)
      (split c (fun e₀ e₁ => cond (inside (start w (k₀ + j)) (start w (k₀ + j + 1)) i)
        (kids i fun a b => cond (U a e₀) (U b e₁) false) (cond (U i e₀) (U i e₁) false)) es [] [])
      (cond (inside (start w (k₀ + j)) (start w (k₀ + j + 1)) i) (kids i fun a b => cond (clear fv c) (U a es) (U b es))
        (U i es))) = true at e
    by_cases h0 : cond (Nat.beq i 0) (empty es) false = true
    · rw [both] at h0
      rw [Nat.eq_of_beq_eq_true h0.1, nodeBit_zero]
      cases es with
      | nil => rfl
      | cons _ _ => exact nomatch h0.2
    rw [Bool.cond_eq_ite, if_neg h0, clear_eq, clear_eq] at e
    rw [← Nat.add_assoc, nodeBit, ← hc]
    simp only [agree, ← hc]
    cases hf : fm.testBit c
    · obtain ⟨l₀, l₁, h1, h2⟩ := split_spec c es [] []
      rw [hf, Bool.not_false, cond_true, h1, Bool.cond_eq_ite] at e
      have e₀ := (h2 fun e => agree w fm k₀ x e.1 j && e.2.testBit (place w x k₀)).1
      have e₁ := (h2 fun e => agree w fm k₀ x e.1 j && e.2.testBit (place w x k₀)).2
      simp only [par, Bool.xor_false] at e₀ e₁
      by_cases hin : start w (k₀ + j) ≤ i ∧ i < start w (k₀ + j + 1)
      · rw [if_pos (inside_iff.2 hin), h.at (by omega) hin, both] at e
        rw [if_pos hin]
        cases hb : x.testBit c
        · rw [if_neg (by simp), ih _ _ e.1, e₀]; exact par_congr fun e _ => by simp [Bool.and_assoc]
        · rw [if_pos rfl, ih _ _ e.2, e₁]; exact par_congr fun e _ => by simp [Bool.and_assoc]
      · rw [if_neg (mt inside_iff.1 hin), both] at e
        rw [if_neg hin]
        cases hb : x.testBit c
        · rw [ih _ _ e.1, e₀]; exact par_congr fun e _ => by simp [Bool.and_assoc]
        · rw [ih _ _ e.2, e₁]; exact par_congr fun e _ => by simp [Bool.and_assoc]
    · rw [hf, Bool.not_true, cond_false, Bool.cond_eq_ite] at e
      simp only [Bool.true_or, Bool.true_and]
      by_cases hin : start w (k₀ + j) ≤ i ∧ i < start w (k₀ + j + 1)
      · rw [if_pos (inside_iff.2 hin), h.at (by omega) hin, ← hx c hf] at e
        rw [if_pos hin]
        cases hb : x.testBit c
        · rw [hb] at e; rw [if_neg (by simp), ih _ _ e]
        · rw [hb] at e; rw [if_pos rfl, ih _ _ e]
      · rw [if_neg (mt inside_iff.1 hin)] at e
        rw [if_neg hin, ih _ _ e]

end Refine.Flat.Table
