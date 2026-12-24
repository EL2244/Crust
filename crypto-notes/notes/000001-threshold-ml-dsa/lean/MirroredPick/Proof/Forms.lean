import MirroredPick.Proof.FormsTable
/-! # The forms compare -/
noncomputable section
namespace MirroredPick
open Classical Finset

theorem bit_div (b l i : ℕ) : bit (b / 2 ^ l) i = bit b (l + i) := by
  rw [bit, bit, Nat.div_div_eq_div_mul, pow_add]

theorem bit_mod {k i : ℕ} (x : ℕ) (h : i < k) : bit (x % 2 ^ k) i = bit x i := by
  obtain ⟨j, rfl⟩ : ∃ j, k = i + (j + 1) := ⟨k - i - 1, by omega⟩
  rw [bit, bit, pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]

theorem weighted_mod (s : ℕ × ℕ) (t k x : ℕ) : weighted s t k (x % 2 ^ k) = weighted s t k x :=
  sum_congr rfl fun i hi => by rw [bit_mod x (mem_range.1 hi)]

theorem agree_iff {m j b τ : ℕ} (hb : b < 2 ^ m) (hτ : τ < 2 ^ m) :
    #{i ∈ Ico j m | bit b i = bit τ i} = m - j ↔ b / 2 ^ j = τ / 2 ^ j := by
  rw [← Nat.card_Ico, card_filter_eq_iff]
  constructor
  · intro h
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    by_cases c : i + j < m
    · have := h (i + j) (mem_Ico.2 ⟨by omega, c⟩)
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      unfold bit at this
      rw [this]
    · have p : 2 ^ m ≤ 2 ^ (i + j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  · intro h i hi
    obtain ⟨d, rfl⟩ : ∃ d, i = j + d := ⟨i - j, by have := (mem_Ico.1 hi).1; omega⟩
    rw [← bit_div, ← bit_div, h]

/-- The counts of a group. -/
def pq (k t : ℕ) : ℕ × ℕ := if t = 2 ^ k then (1, 0) else counts (0, 1) t k
/-- The value of a later form from the count `h` of agreeing bits and the digit `x`. -/
def value (a k t h x : ℕ) : ℤ :=
  if (pq k t).1 < (pq k t).2 then
    if (pq k t).1 = 0 then 3 else N - a * (pq k t).1 - (pq k t).2 + (pq k t).1 * h +
      ((weighted (0, 1) t k (2 ^ k - 1) : ℤ) - weighted (0, 1) t k x)
  else if (pq k t).2 = 0 then 3 else N - a * (pq k t).2 - (pq k t).1 + (pq k t).2 * h + weighted (0, 1) t k x

theorem groupForm_fst (m τ l k e b : ℕ) : (groupForm N m τ l k e).1 b =
    value (m - l - k) k (τ / 2 ^ l % 2 ^ k + e) #{i ∈ Ico (l + k) m | bit b i = bit τ i} (b / 2 ^ l % 2 ^ k) := by
  rw [value, weighted_mod]
  unfold groupForm pq
  simp only
  split_ifs <;> rfl

theorem groupForm_snd (m τ l k e : ℕ) : (groupForm N m τ l k e).2 =
    if (pq k (τ / 2 ^ l % 2 ^ k + e)).1 < (pq k (τ / 2 ^ l % 2 ^ k + e)).2 then 0 else 1 := by
  unfold groupForm pq
  simp only
  split_ifs <;> rfl

/-- The pairs of higher bits and own bits that occur. -/
def shapes : List (ℕ × ℕ) :=
  [(8, 1), (8, 2), (8, 3), (8, 4), (12, 1), (12, 2), (12, 3), (15, 1), (15, 2), (15, 3), (18, 1), (18, 2), (20, 1), (20, 2),
    (22, 1), (22, 2), (24, 1), (24, 2)]

/-- Each value lies in the run or is 3, and it reaches `N` just where the higher bits agree and the digit decides. -/
def shapeOk (s : ℕ × ℕ) : Bool :=
  (List.range (2 ^ s.2 + 1)).all fun t => (List.range (s.1 + 1)).all fun h => (List.range (2 ^ s.2)).all fun x =>
    decide (value s.1 s.2 t h x = 3 ∨ N - 36 ≤ value s.1 s.2 t h x ∧ value s.1 s.2 t h x ≤ N + 2) &&
      (decide (N ≤ value s.1 s.2 t h x ∧ value s.1 s.2 t h x ≠ 3) ==
        (decide (h = s.1) && (decide (t ≤ x) != decide ((pq s.2 t).1 < (pq s.2 t).2))))

theorem shapes_ok : shapes.all shapeOk = true := by decide +kernel

theorem value_spec {a k t h x : ℕ} (hs : (a, k) ∈ shapes) (ht : t ≤ 2 ^ k) (hh : h ≤ a) (hx : x < 2 ^ k) :
    (value a k t h x : ZMod P) ≠ 0 ∧
      (IsSquare (value a k t h x : ZMod P) ↔ h = a ∧ ¬ (t ≤ x ↔ (pq k t).1 < (pq k t).2)) := by
  have l := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 shapes_ok _ hs) t
    (List.mem_range.2 (Nat.lt_succ_of_le ht))) h (List.mem_range.2 (Nat.lt_succ_of_le hh))) x (List.mem_range.2 hx)
  rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.eq_iff_iff, decide_eq_true_eq, Bool.and_eq_true,
    decide_eq_true_eq, bne_iff_ne, ne_eq, ne_eq, decide_eq_decide] at l
  simp only at l
  rw [← l.2]
  rcases l.1 with e | ⟨h0, h1⟩
  · rw [e]; exact ⟨three_spec.1, iff_of_false three_spec.2 (by simp)⟩
  · refine ⟨(run_spec h0 h1).1, (run_spec h0 h1).2.trans ⟨fun c => ⟨c, ?_⟩, fun c => c.1⟩⟩
    have : N + 2 < 3 := by decide
    omega

/-- The groups from `l` up have shapes that occur, and leave eight bits on top. -/
def fits (m : ℕ) : List ℕ → ℕ → Bool
  | [], l => l + 8 == m
  | k :: ks, l => decide ((m - l - k, k) ∈ shapes) && decide (l + k ≤ m) && fits m ks (l + k)

theorem groups_fit : ∀ n ∈ Icc 11 27, fits (n - 1) (groups n).tail.reverse 0 = true ∧
    (groups n).tail.length + 1 = (groups n).length := by decide

theorem length_formsUp (N : ℤ) (m τ : ℕ) : ∀ (ks : List ℕ) (l e : ℕ), (formsUp N m τ ks l e).length = ks.length + 1
  | [], _, _ => rfl
  | _ :: ks, _, _ => by rw [formsUp, List.length_cons, length_formsUp N m τ ks, List.length_cons]

theorem formsUp_spec {m τ b : ℕ} (hτ : τ < 2 ^ m) (hb : b < 2 ^ m) : ∀ (ks : List ℕ) (l e : ℕ), fits m ks l = true → e ≤ 1 →
    (∀ F ∈ formsUp N m τ ks l e, (F b : ZMod P) ≠ 0) ∧
      (Odd ((formsUp N m τ ks l e).countP fun F => IsSquare (F b : ZMod P)) ↔ τ / 2 ^ l + e ≤ b / 2 ^ l)
  | [], l, e, hf, he => by
    obtain rfl : l + 8 = m := by simpa [fits] using hf
    have top (z : ℕ) (hz : z < 2 ^ (l + 8)) : z / 2 ^ l < 256 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm]; rwa [pow_add] at hz
    have t := table_holds (τ / 2 ^ l + e) (by have := top τ hτ; omega) (b / 2 ^ l) (top b hb)
    refine ⟨fun F hF => by rw [List.mem_singleton.1 hF]; exact t.1, ?_⟩
    rw [← t.2, formsUp, List.countP_singleton]
    by_cases c : IsSquare ((topForm (τ / 2 ^ l + e) (b / 2 ^ l) : ℤ) : ZMod P) <;> simp [c]
  | k :: ks, l, e, hf, he => by
    rw [fits, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hf
    obtain ⟨⟨hs, hl⟩, hf⟩ := hf
    have k0 : 0 < 2 ^ k := by positivity
    have d1 : τ / 2 ^ l % 2 ^ k < 2 ^ k := Nat.mod_lt _ k0
    have d2 : b / 2 ^ l % 2 ^ k < 2 ^ k := Nat.mod_lt _ k0
    have v := value_spec (t := τ / 2 ^ l % 2 ^ k + e) (h := #{i ∈ Ico (l + k) m | bit b i = bit τ i}) hs (by omega)
      ((card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)) d2
    rw [← groupForm_fst, Nat.sub_sub, agree_iff hb hτ] at v
    have snd := groupForm_snd m τ l k e
    obtain ⟨i1, i2⟩ := formsUp_spec hτ hb ks (l + k) (groupForm N m τ l k e).2 hf (by rw [snd]; split_ifs <;> omega)
    refine ⟨fun F hF => ?_, ?_⟩
    · rcases List.mem_cons.1 hF with rfl | hF
      · exact v.1
      · exact i1 F hF
    rw [formsUp, List.countP_cons]
    have e1 := Nat.div_add_mod (τ / 2 ^ l) (2 ^ k)
    have e2 := Nat.div_add_mod (b / 2 ^ l) (2 ^ k)
    rw [Nat.div_div_eq_div_mul, ← pow_add] at e1 e2
    rw [snd] at i2
    have i3 := v.2
    rw [snd]
    generalize τ / 2 ^ (l + k) = T', b / 2 ^ (l + k) = B' at *
    have cmp : τ / 2 ^ l + e ≤ b / 2 ^ l ↔ T' < B' ∨ T' = B' ∧ τ / 2 ^ l % 2 ^ k + e ≤ b / 2 ^ l % 2 ^ k := by
      rcases lt_trichotomy T' B' with c | c | c
      · have : 2 ^ k * (T' + 1) ≤ 2 ^ k * B' := Nat.mul_le_mul_left _ c
        rw [mul_add] at this
        omega
      · subst c; omega
      · have : 2 ^ k * (B' + 1) ≤ 2 ^ k * T' := Nat.mul_le_mul_left _ c
        rw [mul_add] at this
        omega
    rw [cmp]
    by_cases sq : IsSquare (((groupForm N m τ l k e).1 b : ℤ) : ZMod P)
    · have c := i3.1 sq
      simp only [sq, decide_true, if_true, Nat.odd_add_one]
      rw [i2]
      split_ifs with turn
      · simp only [turn, iff_true] at c; omega
      · simp only [turn, iff_false] at c; omega
    · have c := mt i3.2 sq
      simp only [sq, decide_false, Bool.false_eq_true, if_false, add_zero]
      rw [i2]
      split_ifs with turn
      · simp only [turn, iff_true] at c; omega
      · simp only [turn, iff_false] at c; omega

/-- A function of `m` bits that is affine in them. -/
def Affine (m : ℕ) (F : ℕ → ℤ) : Prop :=
  ∃ (c : ℤ) (w : ℕ → ℤ), ∀ b < 2 ^ m, F b = c + ∑ i ∈ range m, w i * bit b i

namespace Affine
variable {m : ℕ} {F G : ℕ → ℤ}

theorem const (c : ℤ) : Affine m fun _ => c := ⟨c, 0, fun _ _ => by simp⟩
theorem add (hF : Affine m F) (hG : Affine m G) : Affine m fun b => F b + G b := by
  obtain ⟨c, w, h⟩ := hF
  obtain ⟨c', w', h'⟩ := hG
  exact ⟨c + c', w + w', fun b hb => by
    simp only [h b hb, h' b hb, Pi.add_apply, add_mul, sum_add_distrib]; ring⟩
theorem mul (k : ℤ) (hF : Affine m F) : Affine m fun b => k * F b := by
  obtain ⟨c, w, h⟩ := hF
  exact ⟨k * c, fun i => k * w i, fun b hb => by simp only [h b hb, mul_add, mul_sum, mul_assoc]⟩
theorem sub (hF : Affine m F) (hG : Affine m G) : Affine m fun b => F b - G b := by
  simpa [sub_eq_add_neg] using hF.add (hG.mul (-1))
theorem of_bit {i : ℕ} (hi : i < m) : Affine m fun b => bit b i :=
  ⟨0, fun j => if j = i then 1 else 0, fun b _ => by simp [hi]⟩
theorem sum {s : Finset ℕ} {F : ℕ → ℕ → ℤ} (h : ∀ i ∈ s, Affine m (F i)) : Affine m fun b => ∑ i ∈ s, F i b := by
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))
theorem of_weighted (s : ℕ × ℕ) (t : ℕ) {k l : ℕ} (h : l + k ≤ m) : Affine m fun b => weighted s t k (b / 2 ^ l) := by
  simp only [weighted, bit_div]
  push_cast
  exact sum fun i hi => (of_bit (by have := mem_range.1 hi; omega)).mul _
theorem agree (τ j : ℕ) : Affine m fun b => (#{i ∈ Ico j m | bit b i = bit τ i} : ℕ) := by
  have e (b i : ℕ) : (if bit b i = bit τ i then 1 else 0 : ℤ) = if bit τ i = 1 then (bit b i : ℤ) else 1 - bit b i := by
    have := bit_lt b i
    have := bit_lt τ i
    split_ifs <;> omega
  simp only [card_filter]
  push_cast
  simp only [e]
  refine sum fun i hi => ?_
  split_ifs
  · exact of_bit (mem_Ico.1 hi).2
  · exact (const 1).sub (of_bit (mem_Ico.1 hi).2)
theorem top (t : ℕ) {l : ℕ} (h : l + 8 = m) : Affine m fun b => topForm t (b / 2 ^ l) := by
  have e (b : ℕ) : b / 2 ^ l / 2 = b / 2 ^ (l + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
  have r : Affine m fun b => row (t / 2) (b / 2 ^ l / 2) := by
    simp only [row, e, bit_div]
    exact (((const _).add (of_weighted _ _ (by omega))).add ((of_bit (by omega)).mul _)).add ((of_bit (by omega)).mul _)
  unfold topForm
  split_ifs
  · exact const 3
  · simp only [bit_div]; exact r.add (of_bit (by omega))
  · exact r.add (const 1)
theorem group (τ e : ℕ) {l k : ℕ} (h : l + k ≤ m) : Affine m (groupForm N m τ l k e).1 := by
  have form (a p q : ℕ) {w : ℕ → ℤ} (hw : Affine m w) : Affine m fun b =>
      if q = 0 then 3 else N - a * q - p + q * (#{i ∈ Ico (l + k) m | bit b i = bit τ i} : ℕ) + w b := by
    split_ifs
    · exact const 3
    · exact ((const _).add ((agree τ _).mul _)).add hw
  unfold groupForm
  simp only
  generalize (if τ / 2 ^ l % 2 ^ k + e = 2 ^ k then (1, 0) else counts (0, 1) (τ / 2 ^ l % 2 ^ k + e) k) = c
  by_cases turn : c.1 < c.2
  · rw [if_pos turn]; exact form _ _ _ ((const _).sub (of_weighted _ _ h))
  · rw [if_neg turn]; exact form _ _ _ (of_weighted _ _ h)
end Affine

theorem formsUp_affine {m τ : ℕ} : ∀ (ks : List ℕ) (l e : ℕ), fits m ks l = true → ∀ F ∈ formsUp N m τ ks l e, Affine m F
  | [], l, e, hf, F, hF => by
    rw [List.mem_singleton.1 hF]; exact Affine.top _ (by simpa [fits] using hf)
  | k :: ks, l, e, hf, F, hF => by
    rw [fits, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hf
    rcases List.mem_cons.1 hF with rfl | hF
    · exact Affine.group _ _ hf.1.2
    · exact formsUp_affine ks _ _ hf.2 F hF

theorem forms_hold : Forms := fun n h0 h1 τ hτ => by
  obtain ⟨hf, hl⟩ := groups_fit n (mem_Icc.2 ⟨h0, h1⟩)
  refine ⟨?_, fun F hF => formsUp_affine _ _ _ hf F (List.mem_reverse.1 hF), fun b hb => ?_⟩
  · rw [forms, List.length_reverse, length_formsUp, List.length_reverse, hl]
  · obtain ⟨i1, i2⟩ := formsUp_spec hτ hb _ 0 1 hf le_rfl
    refine ⟨fun F hF => i1 F (List.mem_reverse.1 hF), ?_⟩
    rw [forms, List.countP_reverse, i2, pow_zero, Nat.div_one, Nat.div_one, Nat.succ_le_iff]

end MirroredPick
