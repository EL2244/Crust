import Refine.GlazeKeygen.Proof.Defs
/-! # Tables on the sets of at most a among r parties, and Newton's differences -/
noncomputable section
namespace Refine.GlazeKeygen.Tb
open Classical Finset

/-- The count of members of a word. -/
def cnt (w : ℕ) : ℕ := w.bitIndices.length
@[simp] theorem cnt_zero : cnt 0 = 0 := by simp [cnt]
@[simp] theorem cnt_even (w : ℕ) : cnt (2 * w) = cnt w := by simp [cnt]
@[simp] theorem cnt_odd (w : ℕ) : cnt (2 * w + 1) = cnt w + 1 := by simp [cnt]
theorem halves (w : ℕ) : ∃ v, w = 2 * v ∨ w = 2 * v + 1 := ⟨w / 2, by omega⟩
theorem cnt_eq_zero {w : ℕ} (h : cnt w = 0) : w = 0 := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    obtain ⟨v, rfl | rfl⟩ := halves w
    · by_cases c : v = 0
      · simp [c]
      · have := ih v (by omega) (by simpa using h); omega
    · simp at h
theorem count_bits (n : ℕ) : ∀ w < 2 ^ n, ((List.range n).filter w.testBit).length = cnt w := by
  induction n with
  | zero => intro w h; simp [show w = 0 by omega]
  | succ n ih =>
    intro w h
    have e : (List.filter w.testBit ((List.range n).map Nat.succ)).length = cnt (w / 2) := by
      rw [List.filter_map, List.length_map, ← ih (w / 2) (by omega)]
      congr 2; funext i; simp [Nat.testBit_succ]
    rw [List.range_succ_eq_map, List.filter_cons]
    obtain ⟨v, rfl | rfl⟩ := halves w
    · rw [if_neg (by simp [Nat.testBit_zero]), e, cnt_even]; congr 1; omega
    · rw [if_pos (by simp [Nat.testBit_zero]), List.length_cons, e, cnt_odd]; congr 2; omega
theorem pop_eq {w : ℕ} (h : w < 2 ^ 32) : pop w = cnt w := count_bits 32 w h

theorem and_split (x y : ℕ) : x &&& y = 2 * (x / 2 &&& y / 2) + if x % 2 = 1 ∧ y % 2 = 1 then 1 else 0 := by
  have h1 := @Nat.and_div_two x y
  have h2 := @Nat.and_mod_two_eq_one x y
  split <;> rename_i c
  · have := h2.2 c; omega
  · have : ¬ (x &&& y) % 2 = 1 := fun e => c (h2.1 e)
    omega
/-- J lies in A. -/
def Sub (J A : ℕ) : Prop := J &&& A = J
theorem and_ee (x y : ℕ) : 2 * x &&& 2 * y = 2 * (x &&& y) := by
  rw [and_split, if_neg (by omega), Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos, add_zero]
theorem and_eo (x y : ℕ) : 2 * x &&& (2 * y + 1) = 2 * (x &&& y) := by
  rw [and_split, if_neg (by omega), show 2 * x / 2 = x by omega, show (2 * y + 1) / 2 = y by omega, add_zero]
theorem and_oe (x y : ℕ) : (2 * x + 1) &&& 2 * y = 2 * (x &&& y) := by rw [Nat.and_comm, and_eo, Nat.and_comm]
theorem and_oo (x y : ℕ) : (2 * x + 1) &&& (2 * y + 1) = 2 * (x &&& y) + 1 := by
  rw [and_split, if_pos (by omega), show (2 * x + 1) / 2 = x by omega, show (2 * y + 1) / 2 = y by omega]
@[simp] theorem sub_ee (x y : ℕ) : Sub (2 * x) (2 * y) ↔ Sub x y := by rw [Sub, Sub, and_ee]; omega
@[simp] theorem sub_eo (x y : ℕ) : Sub (2 * x) (2 * y + 1) ↔ Sub x y := by rw [Sub, Sub, and_eo]; omega
@[simp] theorem sub_oe (x y : ℕ) : ¬ Sub (2 * x + 1) (2 * y) := by rw [Sub, and_oe]; omega
@[simp] theorem sub_oo (x y : ℕ) : Sub (2 * x + 1) (2 * y + 1) ↔ Sub x y := by rw [Sub, Sub, and_oo]; omega
theorem sub_and (J A I : ℕ) : Sub J (A &&& I) ↔ Sub J A ∧ Sub J I := by
  unfold Sub
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h, h'⟩ => by rw [← Nat.and_assoc, h, h']⟩
  · rw [← h, Nat.and_assoc, Nat.and_assoc, Nat.and_comm I A, ← Nat.and_assoc A, Nat.and_self]
  · rw [← h, Nat.and_assoc, Nat.and_assoc, Nat.and_self]
theorem Sub.cnt_le {J A : ℕ} (h : Sub J A) : cnt J ≤ cnt A := by
  induction A using Nat.strong_induction_on generalizing J with
  | _ A ih =>
    by_cases c : A = 0
    · subst c; rw [Sub, Nat.and_zero] at h; simp [← h]
    obtain ⟨a, rfl | rfl⟩ := halves A <;> obtain ⟨j, rfl | rfl⟩ := halves J
    · simpa using ih a (by omega) (by simpa using h)
    · simp at h
    · have := ih a (by omega) (J := j) (by simpa using h); simp; omega
    · simpa using ih a (by omega) (J := j) (by simpa using h)

/-- The count of lines of a table, its sets in order, and the place of a set. -/
def lines (r a : ℕ) : ℕ := ∑ b ∈ range (a + 1), r.choose b
def lay : ℕ → ℕ → List ℕ
  | r + 1, a + 1 => (lay r (a + 1)).map (2 * ·) ++ (lay r a).map (2 * · + 1)
  | _, _ => [0]
def spot : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | r + 1, a, w => if w % 2 = 1 then lines r a + spot r (a - 1) (w / 2) else spot r a (w / 2)
@[simp] theorem lay_zero (a : ℕ) : lay 0 a = [0] := by simp [lay]
@[simp] theorem lay_none (r : ℕ) : lay r 0 = [0] := by cases r <;> simp [lay]
theorem lines_succ (r a : ℕ) : lines (r + 1) (a + 1) = lines r (a + 1) + lines r a := by
  simp only [lines]
  rw [sum_range_succ' _ (a + 1), sum_range_succ' (r.choose ·) (a + 1)]
  simp only [Nat.choose_succ_succ', sum_add_distrib, Nat.choose_zero_right]; ring
@[simp] theorem lines_none (r : ℕ) : lines r 0 = 1 := by simp [lines]
@[simp] theorem lines_zero (a : ℕ) : lines 0 a = 1 := by rw [lines, sum_range_succ']; simp
theorem lay_length : ∀ r a, (lay r a).length = lines r a
  | 0, _ => by simp
  | _ + 1, 0 => by simp
  | r + 1, a + 1 => by simp [lay, lay_length, lines_succ]
theorem lines_le : ∀ r a, lines r a ≤ 2 ^ r
  | 0, _ => by simp
  | _ + 1, 0 => by simp
  | r + 1, a + 1 => by have := lines_le r (a + 1); have := lines_le r a; rw [lines_succ]; omega
theorem lines_mono (r : ℕ) {a b : ℕ} (h : a ≤ b) : lines r a ≤ lines r b :=
  sum_le_sum_of_subset (range_subset_range.2 (by omega))
theorem mem_lay : ∀ {r a w}, w ∈ lay r a → w < 2 ^ r ∧ cnt w ≤ a ∧ cnt w ≤ r
  | 0, _, _, h => by simp at h; simp [h]
  | _ + 1, 0, _, h => by simp at h; simp [h]
  | r + 1, a + 1, w, h => by
    simp only [lay, List.mem_append, List.mem_map] at h
    rcases h with ⟨v, h, rfl⟩ | ⟨v, h, rfl⟩ <;> have := mem_lay h <;> simp <;> omega
theorem lay_nodup : ∀ r a, (lay r a).Nodup
  | 0, _ => by simp
  | _ + 1, 0 => by simp
  | r + 1, a + 1 => by
    refine List.Nodup.append ((lay_nodup r _).map fun _ _ h => by simpa using h) ((lay_nodup r _).map fun _ _ h => by simpa using h) ?_
    intro w h h'
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 h
    obtain ⟨v, -, e⟩ := List.mem_map.1 h'
    omega
theorem lay_full : ∀ {r a b}, r ≤ a → r ≤ b → lay r a = lay r b
  | 0, _, _, _, _ => by simp
  | r + 1, a + 1, b + 1, h, h' => by
    simp only [lay]; rw [lay_full (r := r) (a := a + 1) (b := b + 1) (by omega) (by omega), lay_full (r := r) (a := a) (b := b) (by omega) (by omega)]
theorem lay_head : ∀ r a, ∃ l, lay r a = 0 :: l ∧ ∀ w ∈ l, 0 < cnt w := fun r a => by
  have h : ∀ r a, ∃ l, lay r a = 0 :: l := by
    intro r
    induction r with
    | zero => exact fun _ => ⟨[], by simp⟩
    | succ r ih =>
      rintro (_ | a)
      · exact ⟨[], by simp⟩
      · obtain ⟨l, e⟩ := ih (a + 1); exact ⟨_, by rw [lay, e]; rfl⟩
  obtain ⟨l, e⟩ := h r a
  have n := lay_nodup r a
  rw [e, List.nodup_cons] at n
  exact ⟨l, e, fun w hw => Nat.pos_of_ne_zero fun c => n.1 (cnt_eq_zero c ▸ hw)⟩
theorem lay_spot : ∀ r a w, w < 2 ^ r → cnt w ≤ a → (lay r a)[spot r a w]? = some w
  | 0, _, w, h, _ => by simp [spot, show w = 0 by omega]
  | r + 1, 0, w, h, c => by
    obtain rfl := cnt_eq_zero (Nat.le_zero.1 c)
    simpa [spot] using lay_spot r 0 0 (by positivity) (by simp)
  | r + 1, a + 1, w, h, c => by
    obtain ⟨v, rfl | rfl⟩ := halves w
    · have := lay_spot r (a + 1) v (by omega) (by simpa using c)
      rw [spot, if_neg (by omega), show 2 * v / 2 = v by omega, lay,
        List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 this).1), List.getElem?_map, this]; rfl
    · have := lay_spot r a v (by omega) (by simpa using c)
      rw [spot, if_pos (by omega), show (2 * v + 1) / 2 = v by omega, lay, List.getElem?_append_right (by simp [lay_length])]
      simp [lay_length, this]
theorem spot_lt {r a w} (h : w < 2 ^ r) (c : cnt w ≤ a) : spot r a w < lines r a :=
  lay_length r a ▸ (List.getElem?_eq_some_iff.1 (lay_spot r a w h c)).1
theorem set_map {α : Type} {l : List ℕ} (hl : l.Nodup) {i w} (h : l[i]? = some w) (F : ℕ → α) (v : α) :
    (l.map F).set i v = l.map (Function.update F w v) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  have hj : j < l.length := by simpa using h2
  rw [List.getElem_set, List.getElem_map, List.getElem_map]
  split
  · subst j; simp
  · rw [Function.update_of_ne fun e => ‹¬ i = j› ((hl.getElem_inj_iff).1 e).symm]

/-! ## Sums -/
variable {M : Type} [AddCommMonoid M]
theorem sum_halves (n : ℕ) (f : ℕ → M) : ∑ i ∈ range (2 ^ (n + 1)), f i = ∑ i ∈ range (2 ^ n), (f (2 * i) + f (2 * i + 1)) := by
  rw [pow_succ']
  induction 2 ^ n with
  | zero => simp
  | succ m ih => rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, ih, add_assoc]
/-- The sum over the sets of at most a parties that hold J, and the sum over the sets inside I. -/
def sup (r a : ℕ) (F : ℕ → M) (J : ℕ) : M := ∑ A ∈ range (2 ^ r), if cnt A ≤ a ∧ Sub J A then F A else 0
def sub (r : ℕ) (F : ℕ → M) (I : ℕ) : M := ∑ J ∈ range (2 ^ r), if Sub J I then F J else 0
theorem sup_base {r a} (h : r = 0 ∨ a = 0) (F : ℕ → M) : sup r a F 0 = F 0 := by
  rw [sup, sum_eq_single 0 (fun A hA c => if_neg fun e => c ?_) (by simp), if_pos (by simp [Sub])]
  rcases h with rfl | rfl
  · simpa using hA
  · exact cnt_eq_zero (by omega)
theorem sub_base (r) (F : ℕ → M) : sub r F 0 = F 0 := by
  rw [sub, sum_eq_single 0 (fun A _ c => if_neg fun e => c (by simpa [Sub] using e.symm)) (by simp), if_pos (by simp [Sub])]
theorem sup_even (r a) (F : ℕ → M) (J) :
    sup (r + 1) (a + 1) F (2 * J) = sup r (a + 1) (fun w => F (2 * w) + if cnt w < a + 1 then F (2 * w + 1) else 0) J := by
  rw [sup, sup, sum_halves]
  refine sum_congr rfl fun A _ => ?_
  by_cases s : Sub J A <;> by_cases c : cnt A ≤ a + 1 <;> by_cases d : cnt A ≤ a <;> first | omega | simp [s, c, d]
theorem sup_odd (r a) (F : ℕ → M) (J) : sup (r + 1) (a + 1) F (2 * J + 1) = sup r a (fun w => F (2 * w + 1)) J := by
  rw [sup, sup, sum_halves]; exact sum_congr rfl fun A _ => by simp
theorem sub_even (r) (F : ℕ → M) (I) : sub (r + 1) F (2 * I) = sub r (fun w => F (2 * w)) I := by
  rw [sub, sub, sum_halves]; exact sum_congr rfl fun A _ => by simp
theorem sub_odd (r) (F : ℕ → M) (I) : sub (r + 1) F (2 * I + 1) = sub r (fun w => F (2 * w + 1) + F (2 * w)) I := by
  rw [sub, sub, sum_halves]; exact sum_congr rfl fun A _ => by rw [add_comm (F _)]; by_cases s : Sub A I <;> simp [s]

/-! ## Newton's formula -/
variable {R : Type} [CommRing R]
def dif : ℕ → (ℕ → R) → ℕ → R
  | 0, W, j => W j
  | c + 1, W, j => dif c W (j + 1) - dif c W j
theorem binom (W : ℕ → R) (r : ℕ) : ∀ K < 2 ^ r, ∀ d s, sub r (fun J => dif (d + cnt J) W s) K = dif d W (s + cnt K) := by
  induction r with
  | zero => intro K h d s; obtain rfl : K = 0 := by omega
            simp [sub_base]
  | succ r ih =>
    intro K h d s
    obtain ⟨v, rfl | rfl⟩ := halves K
    · simpa [sub_even] using ih v (by omega) d s
    · rw [sub_odd, cnt_odd, show s + (cnt v + 1) = s + 1 + cnt v by ring, ← ih v (by omega) d (s + 1)]
      congr 1; funext J
      simp [← add_assoc, dif]
/-- The sums of the second program give the sum under the weights W. -/
theorem whole {ι : Type} (n m : ℕ) (W : ℕ → ℕ → R) (F : ℕ → ι → R) (I : ℕ) :
    sub n (fun J => ∑ a ∈ range m, if cnt J ≤ a then dif (cnt J) (W a) 0 • sup n a (fun A => if cnt A = a then F A else 0) J else 0) I =
      ∑ a ∈ range m, ∑ A ∈ range (2 ^ n), if cnt A = a then W a (cnt (A &&& I)) • F A else 0 := by
  have e (a A) (hA : A ∈ range (2 ^ n)) : (if cnt A = a then W a (cnt (A &&& I)) • F A else 0) =
      ∑ J ∈ range (2 ^ n), if cnt A = a ∧ Sub J A ∧ Sub J I then dif (cnt J) (W a) 0 • F A else 0 := by
    by_cases c : cnt A = a
    · have := binom (W a) n (A &&& I) (Nat.and_le_left.trans_lt (mem_range.1 hA)) 0 0
      simp only [zero_add, dif, sub, sub_and] at this
      rw [if_pos c, ← this, sum_smul]
      exact sum_congr rfl fun J _ => by by_cases s : Sub J A ∧ Sub J I <;> simp [s, c]
    · simp [c]
  rw [sum_congr rfl fun a _ => (sum_congr rfl (e a)).trans sum_comm, sum_comm, sub]
  refine sum_congr rfl fun J _ => ?_
  by_cases s : Sub J I
  · rw [if_pos s]
    refine sum_congr rfl fun a _ => ?_
    split
    · rw [sup, smul_sum]
      exact sum_congr rfl fun A _ => by by_cases c : cnt A = a <;> by_cases t : Sub J A <;> simp [c, t, s]
    · exact (sum_eq_zero fun A _ => if_neg fun ⟨c, t, _⟩ => by have := t.cnt_le; omega).symm
  · simp [s]

end Refine.GlazeKeygen.Tb
