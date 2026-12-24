import Selection.Proof.Count.Kernel
/-! From the computed residue to a bound on the number of sets that meet every repetition and have a small exponent. -/
namespace Selection.Count
open K

def Counted (τ Q : Nat) (s : Shape) : Prop := (∀ e < τ, ∃ v ∈ s.1, v % τ = e) ∧ s.2 < Q

open Classical in
noncomputable def count (τ Q : Nat) (l : List Shape) : Nat := l.countP fun s => decide (Counted τ Q s)

theorem sum_over {β : Type} (n) (l : List β) (c : Nat → Int) (f : Nat → β → Int) :
    sum n (fun k => c k * over l (f k)) = over l fun b => sum n fun k => c k * f k b := by
  induction l with
  | nil => simp [over, sum_const]
  | cons b l ih => simp only [over_cons, Int.mul_add, sum_add, ih]

open Classical in
theorem sieve_weight {τ} (hτ : 0 < τ) (z : Int) (s : Shape) :
    sum (2 ^ τ) (fun A => sign τ A * weight (allowed τ A) z s) =
      if ∀ e < τ, ∃ v ∈ s.1, v % τ = e then z ^ s.2 else 0 := by
  have h := sieve τ fun e => ∃ v ∈ s.1, v % τ = e
  have e (A) : weight (allowed τ A) z s = z ^ s.2 * if ∀ e < τ, (∃ v ∈ s.1, v % τ = e) → A.testBit e then 1 else 0 := by
    have : s.1.all (allowed τ A) = true ↔ ∀ e < τ, (∃ v ∈ s.1, v % τ = e) → A.testBit e := by
      simp only [List.all_eq_true, allowed]
      exact ⟨fun h e _ ⟨v, hv, he⟩ => he ▸ h v hv, fun h v hv => h _ (Nat.mod_lt _ hτ) ⟨v, hv, rfl⟩⟩
    simp only [weight, this]; split <;> simp
  simp only [e, Int.mul_left_comm _ (z ^ s.2), sum_mul]
  refine (congrArg _ ((sum_congr fun A _ => by congr).trans h)).trans ?_
  split <;> simp

open Classical in
/-- The terms below `z ^ Q` add up to a number that is congruent to their count. -/
theorem window (τ Q : Nat) {z : Int} (hz : 1 ≤ z) (l : List Shape) : ∃ Y j k : Int,
    over l (fun s => if ∀ e < τ, ∃ v ∈ s.1, v % τ = e then z ^ s.2 else 0) = Y + z ^ Q * j ∧
    Y = count τ Q l + (z - 1) * k ∧ 0 ≤ Y ∧ Y * z ≤ count τ Q l * z ^ Q := by
  have one (e : Nat) : ∃ k, z ^ e = 1 + (z - 1) * k := by
    induction e with
    | zero => exact ⟨0, by simp⟩
    | succ e ih => obtain ⟨k, h⟩ := ih; exact ⟨1 + k * z, by grind⟩
  induction l with
  | nil => exact ⟨0, 0, 0, by simp [over, count]⟩
  | cons s l ih =>
    obtain ⟨Y, j, k, h1, h2, h3, h4⟩ := ih
    rw [over_cons, h1, count, List.countP_cons, ← count]
    by_cases a : ∀ e < τ, ∃ v ∈ s.1, v % τ = e
    · by_cases b : s.2 < Q
      · obtain ⟨k', h⟩ := one s.2
        have h5 : z ^ (s.2 + 1) ≤ z ^ Q := by
          obtain ⟨d, rfl⟩ : ∃ d, Q = s.2 + 1 + d := ⟨Q - (s.2 + 1), by omega⟩
          have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ z ^ d from Int.pow_pos (by omega))
            (Int.pow_nonneg (m := s.2 + 1) (show 0 ≤ z by omega))
          rwa [Int.mul_one, ← Int.pow_add] at this
        have h6 := Int.pow_nonneg (m := s.2) (show 0 ≤ z by omega)
        rw [ite_eq_left a, ite_eq_left (decide_eq_true ⟨a, b⟩)]
        exact ⟨Y + z ^ s.2, j, k + k', by grind, by grind, by omega, by grind⟩
      · obtain ⟨d, e⟩ : ∃ d, s.2 = Q + d := ⟨s.2 - Q, by omega⟩
        rw [ite_eq_left a, ite_eq_right (by simp [Counted, b]), e]
        exact ⟨Y, j + z ^ d, k, by grind, h2, h3, h4⟩
    · rw [ite_eq_right a, ite_eq_right (by simp [Counted, a])]
      exact ⟨Y, j, k, by grind, h2, h3, h4⟩

theorem count_le {L n a D Z Q : Nat} {t : Plan} {s c : Int} (fits : t.fits L (n + 1) D 0 1) (small : t.small (n + 1) D)
    (hD : 0 < D) (ha : D ≤ a) (hZ : 1 < Z) {m r : Nat} {S : Int} (hr : 2 ^ (n + 1) ≤ m * 2 ^ r)
    (hS : sum m (fun i => sumAt (term n Z Q (a - D) D t) r m i) = S) (hS' : S < Z ^ 2)
    (hs : (Z : Int) - 1 ∣ S - s) (hs0 : 0 ≤ s)
    (hc : count (n + 1) Q (shapes L a 0 1) ≤ c) (hm : (n + 1 : Nat) * (c + 2 ^ (n + 1)) < Z - 1) :
    (n + 1 : Nat) * (count (n + 1) Q (shapes L a 0 1) - 2 ^ (n + 1) - 1 : Int) ≤ s := by
  obtain ⟨r', e⟩ := Nat.exists_eq_add_of_le hr
  simp only [sumAt_eq] at hS
  rw [← sum_stride m _ fun A => term n Z Q (a - D) D t A, e, sum_split,
    sum_congr (n := r') (g := fun _ => 0) fun _ _ => by rw [term_out (Nat.le_add_right ..)]; rfl, sum_const, Int.mul_zero,
    Int.add_zero] at hS
  subst hS
  have h0 (A) (hA : A < 2 ^ (n + 1)) : term n Z Q (a - D) D t A < Z ^ 2 := by
    exact_mod_cast Int.lt_of_le_of_lt (le_sum (fun _ => Int.natCast_nonneg _) hA) hS'
  let V := value (n + 1) Z (a - D) D t
  have hz : (1 : Int) ≤ Z := by omega
  have hM : (0 : Int) < Z ^ Q := Int.pow_pos hz
  obtain ⟨Y, j, k, h1, h2, h3, h4⟩ := window (n + 1) Q hz (shapes L a 0 1)
  have e1 : sum (2 ^ (n + 1)) (fun A => sign (n + 1) A * V A) = Y + (Z : Int) ^ Q * j := by
    rw [← h1, ← funext (sieve_weight (Nat.succ_pos n) _), ← sum_over]
    exact sum_congr fun A _ => congrArg _
      (over_plan _ _ (fun s => by simp only [allowed, Nat.mod_mod]) hD ha t fits).symm
  obtain ⟨i, e2⟩ : (Z : Int) ^ Q ∣ sum (2 ^ (n + 1)) (fun A => sign (n + 1) A * (V A % (Z : Int) ^ Q)) -
      sum (2 ^ (n + 1)) (fun A => sign (n + 1) A * V A) := sum_dvd fun A _ =>
    ⟨-(sign (n + 1) A * (V A / (Z : Int) ^ Q)), by have := Int.emod_def (V A) ((Z : Int) ^ Q); grind⟩
  have e3 := sum_orbits (n := n) (fun A => sign (n + 1) A * (V A % (Z : Int) ^ Q)) (weightOf n)
    (fun A _ h => ite_eq_right h) fun A hA h => weightOf_spec (divides hA (h0 A hA) h) h
  obtain ⟨p, e4⟩ := sum_dvd fun A hA => term_spec (Q := Q) (b := a - D) small hA hZ (h0 A hA)
  simp only [Int.natCast_pow] at e4
  obtain ⟨p', e5⟩ := hs
  have b (A) : -(Z : Int) ^ Q ≤ sign (n + 1) A * (V A % (Z : Int) ^ Q) ∧ sign (n + 1) A * (V A % (Z : Int) ^ Q) ≤ (Z : Int) ^ Q := by
    have := Int.emod_nonneg (V A) (Int.ne_of_gt hM)
    have := Int.emod_lt_of_pos (V A) hM
    rw [sign]; split <;> omega
  have b1 := sum_le (n := 2 ^ (n + 1)) fun A _ => (b A).1
  have b2 := sum_le (n := 2 ^ (n + 1)) fun A _ => (b A).2
  obtain ⟨q, e6⟩ : ∃ q : Int, (Z : Int) ^ Q = 1 + (Z - 1) * q := by
    generalize (Z : Int) = z
    generalize Q = R
    induction R with
    | zero => exact ⟨0, by simp⟩
    | succ e ih => obtain ⟨k, h⟩ := ih; exact ⟨1 + k * z, by grind⟩
  rw [← e3] at e4
  rw [sum_const] at b1 b2
  push_cast at b1 b2
  have hW : (0 : Int) < 2 ^ (n + 1) := Int.pow_pos (by decide)
  have hτ : (1 : Int) ≤ (n + 1 : Nat) := by omega
  have hC : (0 : Int) ≤ count (n + 1) Q (shapes L a 0 1) := Int.natCast_nonneg _
  generalize sum (2 ^ (n + 1)) (fun A => sign (n + 1) A * (V A % (Z : Int) ^ Q)) = S at *
  generalize (count (n + 1) Q (shapes L a 0 1) : Int) = C at *
  generalize sum _ _ = S' at e4 e5
  generalize sum _ _ = S'' at e1 e2
  generalize (Z : Int) ^ Q = M at *
  generalize (Z : Int) = z at *
  generalize (2 : Int) ^ (n + 1) = W at *
  generalize ((n + 1 : Nat) : Int) = τ at *
  have f1 := Int.mul_le_mul_of_nonneg_right hτ (show 0 ≤ c + W by omega)
  have f2 : Y < M := Int.lt_of_mul_lt_mul_right (a := z)
    (Int.lt_of_le_of_lt h4 (Int.mul_comm M z ▸ Int.mul_lt_mul_of_pos_right (by omega) hM)) (by omega)
  have f3 : j + i ≤ W := Int.le_of_mul_le_mul_left (a := M) (by grind) hM
  have f4 : -W - 1 < j + i := Int.lt_of_mul_lt_mul_left (a := M) (by grind) (by omega)
  have f5 : τ * (C + (j + i)) - s = (z - 1) * (p' - p - τ * (k + q * (j + i))) := by grind
  have f6 := Int.mul_le_mul_of_nonneg_left (show C + (j + i) ≤ c + W by omega) (show 0 ≤ τ by omega)
  have f7 := Int.mul_le_mul_of_nonneg_left (show C - W - 1 ≤ C + (j + i) by omega) (show 0 ≤ τ by omega)
  refine Int.not_lt.1 fun h => ?_
  have := Int.le_of_dvd (by omega) ⟨_, f5⟩
  omega

/-- A crude bound on the count, from the generating function at a point below 1. -/
theorem count_mul_le (τ Q) {y : Rat} (h0 : 0 ≤ y) (h1 : y ≤ 1) (l : List Shape) :
    count τ (Q + 1) l * y ^ Q ≤ over l (weight (fun _ => true) y) := by
  induction l with
  | nil => simp [over, count]
  | cons s l ih =>
    have e : weight (fun _ => true) y s = y ^ s.2 := by simp [weight]
    have := Rat.pow_nonneg (n := s.2) h0
    rw [over_cons, count, List.countP_cons, ← count, e]
    split
    · next h =>
      obtain ⟨d, rfl⟩ : ∃ d, Q = s.2 + d := ⟨Q - s.2, by have := (show Counted τ (Q + 1) s by simpa using h).2; omega⟩
      have h2 : y ^ d ≤ 1 := by
        clear ih h
        induction d with
        | zero => simp
        | succ d ih => have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.pow_nonneg (n := d) h0); rw [Rat.pow_succ]; grind
      have := Rat.mul_le_mul_of_nonneg_left h2 this
      rw [Lean.Grind.Semiring.pow_add] at *
      push_cast
      grind
    · grind

/-- The value of a perfect subtree, rounded up at each level so that the numbers stay short. -/
def full (y : Rat) (b D : Nat) : Nat → Rat
  | 0 => y ^ b
  | h + 1 => (merge y (D - h) (full y b D h) (full y b D h) * 2 ^ 64).ceil / 2 ^ 64

theorem merge_mono {y l r l' r' : Rat} (d) (h0 : 0 ≤ y) (hl : 0 ≤ l ∧ l ≤ l') (hr : 0 ≤ r ∧ r ≤ r') :
    0 ≤ merge y d l r ∧ merge y d l r ≤ merge y d l' r' := by
  have h1 := Rat.pow_nonneg (n := d) h0
  have h2 := Rat.mul_nonneg h1 (Rat.mul_nonneg hl.1 hr.1)
  have h3 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hr.2 hl.1)
    (Rat.mul_le_mul_of_nonneg_right hl.2 (Rat.le_trans hr.1 hr.2))) h1
  simp only [merge]; grind

theorem perfect_le_full {y : Rat} (h0 : 0 ≤ y) (b D h s) :
    0 ≤ perfect (fun _ => true) y b D h s ∧ perfect (fun _ => true) y b D h s ≤ full y b D h := by
  induction h generalizing s with
  | zero => exact ⟨Rat.pow_nonneg h0, Rat.le_refl⟩
  | succ h ih =>
    have h1 := merge_mono (D - h) h0 (ih s) (ih (s + 2 ^ h))
    have h2 := Rat.le_ceil (x := merge y (D - h) (full y b D h) (full y b D h) * 2 ^ 64)
    rw [perfect, full]
    grind

theorem value_mono {y : Rat} (h0 : 0 ≤ y) {T T' : Nat → Nat → Rat} (h : ∀ h s, 0 ≤ T h s ∧ T h s ≤ T' h s) (t : Plan) :
    0 ≤ t.value y T ∧ t.value y T ≤ t.value y T' := by
  induction t with
  | deep => exact h ..
  | flat => exact ⟨Rat.mul_nonneg h0 (h ..).1, Rat.mul_le_mul_of_nonneg_left (h ..).2 h0⟩
  | node d l r il ir => exact merge_mono d h0 il ir

theorem count_crude {L τ a D Q c : Nat} {t : Plan} {y : Rat} (fits : t.fits L τ D 0 1) (hD : 0 < D) (ha : D ≤ a)
    (h0 : 0 < y) (h1 : y ≤ 1) (h : t.value y (fun h _ => full y (a - D) D h) ≤ c * y ^ Q) :
    count τ (Q + 1) (shapes L a 0 1) ≤ c := by
  have := count_mul_le τ Q (Rat.le_of_lt h0) h1 (shapes L a 0 1)
  rw [over_plan _ _ (fun _ => rfl) hD ha t fits] at this
  have h2 := (value_mono (Rat.le_of_lt h0) (perfect_le_full (Rat.le_of_lt h0) (a - D) D) t).2
  exact_mod_cast Rat.le_of_mul_le_mul_right (Rat.le_trans this (Rat.le_trans h2 h)) (Rat.pow_pos h0)

end Selection.Count
