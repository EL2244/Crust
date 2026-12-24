import Caller.Base
/-! Lines, decimal numbers and hexadecimal strings as lists. -/
namespace Threshold.Caller

theorem dec_eq (x : Nat) : dec x = if x < 10 then [48 + x] else dec (x / 10) ++ [48 + x % 10] := by
  unfold dec
  rw [Nat.toDigits_eq_if (by decide)]
  split
  · simp [Nat.toNat_digitChar_of_lt_ten ‹_›]
  · simp [Nat.toNat_digitChar_of_lt_ten (Nat.mod_lt x (by decide : 0 < 10))]
theorem dec_digit (x : Nat) : ∀ v ∈ dec x, 48 ≤ v ∧ v ≤ 57 := by
  induction x using Nat.strongRecOn with
  | _ x ih =>
    rw [dec_eq]; split
    · simp; omega
    · intro v hv
      rcases List.mem_append.1 hv with h | h
      · exact ih _ (by omega) v h
      · simp at h; omega
theorem dec_value (x : Nat) : (dec x).foldl (fun a v => 10 * a + v - 48) 0 = x := by
  induction x using Nat.strongRecOn with
  | _ x ih =>
    rw [dec_eq]; split
    · simp
    · rw [List.foldl_append, ih _ (by omega)]; simp; omega
theorem dec_inj {x y : Nat} (h : dec x = dec y) : x = y := by rw [← dec_value x, h, dec_value]

/-- Lines, each with its line feed. -/
abbrev unlines (ls : List Bytes) : Bytes := ls.flatMap (· ++ [10])
theorem line_inj : ∀ {a b r s : Bytes}, 10 ∉ a → 10 ∉ b → a ++ 10 :: r = b ++ 10 :: s → a = b ∧ r = s
  | [], [], _, _, _, _, h => by simpa using h
  | [], y :: b, _, _, _, hb, h => by simp at h hb; omega
  | x :: a, [], _, _, ha, _, h => by simp at h ha; omega
  | x :: a, y :: b, _, _, ha, hb, h => by
    simp only [List.cons_append, List.cons.injEq, List.mem_cons, not_or] at h ha hb
    obtain ⟨e, f⟩ := line_inj ha.2 hb.2 h.2
    exact ⟨by rw [h.1, e], f⟩
theorem unlines_cons (l : Bytes) (ls : List Bytes) : unlines (l :: ls) = l ++ 10 :: unlines ls := by simp [unlines]
theorem unlines_inj : ∀ {a b : List Bytes}, (∀ l ∈ a, 10 ∉ l) → (∀ l ∈ b, 10 ∉ l) → unlines a = unlines b → a = b
  | [], [], _, _, _ => rfl
  | [], y :: b, _, _, h => by rw [unlines_cons] at h; simp [unlines] at h
  | x :: a, [], _, _, h => by rw [unlines_cons] at h; simp [unlines] at h
  | x :: a, y :: b, ha, hb, h => by
    rw [unlines_cons, unlines_cons] at h
    obtain ⟨e, f⟩ := line_inj (ha x (by simp)) (hb y (by simp)) h
    rw [e, unlines_inj (fun l m => ha l (by simp [m])) (fun l m => hb l (by simp [m])) f]

def HexDigit (v : Nat) : Prop := 48 ≤ v ∧ v ≤ 57 ∨ 97 ≤ v ∧ v ≤ 102
theorem hex_cons (x : Nat) (h : Bytes) : hex (x :: h) =
    (if x / 16 < 10 then 48 + x / 16 else 87 + x / 16) :: (if x % 16 < 10 then 48 + x % 16 else 87 + x % 16) :: hex h := by simp [hex]
theorem length_hex' (h : Bytes) : (hex h).length = 2 * h.length := by
  induction h with
  | nil => rfl
  | cons x h ih => rw [hex_cons]; simp [ih]; omega
theorem hex_digit (h : Bytes) (hb : ∀ v ∈ h, v < 256) : ∀ v ∈ hex h, HexDigit v := by
  induction h with
  | nil => simp [hex]
  | cons x h ih =>
    have := hb x (by simp)
    rw [hex_cons]
    simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ih fun v m => hb v (by simp [m])⟩ <;> unfold HexDigit <;> split <;> omega
theorem unhex : ∀ (n : Nat) (k : Bytes), k.length = 2 * n → (∀ v ∈ k, HexDigit v) → ∃ h : Bytes, h.length = n ∧ (∀ v ∈ h, v < 256) ∧ k = hex h
  | 0, k, e, _ => ⟨[], rfl, by simp, List.length_eq_zero_iff.1 e⟩
  | n + 1, a :: b :: k, e, d => by
    obtain ⟨h, h1, h2, h3⟩ := unhex n k (by simp at e; omega) fun v m => d v (by simp [m])
    have da := d a (by simp); have db := d b (by simp)
    unfold HexDigit at da db
    refine ⟨(16 * (if a ≤ 57 then a - 48 else a - 87) + if b ≤ 57 then b - 48 else b - 87) :: h, by simp [h1], ?_, ?_⟩
    · simp only [List.forall_mem_cons]; exact ⟨by split <;> split <;> omega, h2⟩
    · rw [hex_cons, ← h3]; congr 1
      · split <;> split <;> split <;> omega
      · congr 1; split <;> split <;> split <;> omega
  | n + 1, [], e, _ => by simp at e
  | n + 1, [_], e, _ => by simp at e; omega

theorem keys_flatten (b : Bytes) : ∀ n, (keys b n).flatten = b.take (EK * n)
  | 0 => by simp [keys]
  | n + 1 => by
    have := keys_flatten b n
    unfold keys at this ⊢
    rw [List.range_succ, List.map_append, List.flatten_append, this, Nat.mul_succ, List.take_add]; simp [cut]
/-- A description is its number, its head and its keys. -/
theorem parts_iff {r a h : Bytes} {k n : Nat} (ha : a.length = 8) (hh : h.length = k) (l : r.length = 8 + k + EK * n) :
    r = a ++ h ++ (keys (r.drop (8 + k)) n).flatten ↔ r.take 8 = a ∧ cut r 8 k = h := by
  rw [keys_flatten, List.take_of_length_le (l := r.drop _) (by simp; omega)]
  constructor
  · intro e
    have e1 := congrArg (List.take 8) e
    have e2 := congrArg (cut · 8 k) e
    rw [List.append_assoc, List.take_left' ha] at e1
    simp only [cut] at e2
    rw [List.append_assoc, List.drop_left' ha, List.take_left' hh] at e2
    exact ⟨e1, e2⟩
  · rintro ⟨rfl, rfl⟩
    rw [cut, ← List.take_add, List.take_append_drop]

end Threshold.Caller
