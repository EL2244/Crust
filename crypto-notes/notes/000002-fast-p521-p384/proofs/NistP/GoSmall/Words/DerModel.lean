import NistP.Protocol.Der
import NistP.Edge.Lists
import Mathlib.Tactic
/-! # der.go on lists of bytes (not trusted) -/
namespace NistP.GoSmall.Words.Der
open NistP.Der NistP.Edge

abbrev at' (d : Bytes) (i : ℕ) : ℕ := (d.getD i 0).toNat
abbrev cut (d : Bytes) (a b : ℕ) : Bytes := (d.drop a).take (b - a)

def content (tag : ℕ) (d : Bytes) (a : ℕ) : ℕ × ℕ :=
  if d.length < a + 2 ∨ at' d a ≠ tag then (0, 0) else
  if (at' d (a + 1) = 129 ∧ a + 2 < d.length) ∧ 127 < at' d (a + 2) then
    if d.length - (a + 3) < at' d (a + 2) then (0, 0) else (a + 3, a + 3 + at' d (a + 2))
  else if 127 < at' d (a + 1) ∨ d.length - (a + 2) < at' d (a + 1) then (0, 0) else (a + 2, a + 2 + at' d (a + 1))

def integer' (d : Bytes) (a : ℕ) : ℕ × ℕ :=
  let c := content 2 d a
  if (c.1 = c.2 ∨ 127 < at' d c.1) ∨ (1 < c.2 - c.1 ∧ at' d c.1 = 0) ∧ at' d (c.1 + 1) < 128 then (0, 0) else
  (if at' d c.1 = 0 then c.1 + 1 else c.1, c.2)

def refused (size : ℕ) (d : Bytes) : Prop :=
  let c := content 48 d 0
  let r := integer' d c.1
  let s := integer' d r.2
  (((c.2 ≠ d.length ∨ r.2 = 0) ∨ s.2 ≠ c.2) ∨ size < r.2 - r.1) ∨ size < s.2 - s.1

instance (size d) : Decidable (refused size d) := by unfold refused; infer_instance

def shortest (x : Bytes) : ℕ := (beNat x).size / 8 + 1

theorem content_le (tag d a) : (content tag d a).1 ≤ (content tag d a).2 ∧ (content tag d a).2 ≤ d.length := by
  unfold content; split_ifs <;> simp <;> omega
theorem integer_le (d a) : (integer' d a).1 ≤ (integer' d a).2 ∧ (integer' d a).2 ≤ d.length := by
  have := content_le 2 d a
  unfold integer'; dsimp only; split_ifs <;> simp <;> omega

theorem length_short {n} (h : n < 128) : length n = [.ofNat n] := if_pos h
theorem length_long {n} (h : 128 ≤ n) (k : n < 256) : length n = [129, .ofNat n] := by
  have : n.size = 8 := le_antisymm (Nat.size_le.2 k) (Nat.lt_size.2 h)
  simp [length, this, beBytes, Nat.mod_eq_of_lt k, Nat.not_lt.2 h]

theorem drop_at {d : Bytes} {i} (h : i < d.length) : d.drop i = .ofNat (at' d i) :: d.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons h]; simp [at', List.getD_eq_getElem?_getD, h]
theorem cut_drop (d : Bytes) {a b} (h : a ≤ b) : d.drop a = cut d a b ++ d.drop b := by
  rw [show d.drop b = (d.drop a).drop (b - a) by rw [List.drop_drop]; congr 1; omega, List.take_append_drop]
theorem length_cut {d : Bytes} {a b} (h : b ≤ d.length) : (cut d a b).length = b - a := by simp; omega

theorem content_sound {tag : UInt8} {d a} (h : (content tag.toNat d a).2 ≠ 0) :
    d.drop a = element tag (cut d (content tag.toNat d a).1 (content tag.toNat d a).2) ++ d.drop (content tag.toNat d a).2 := by
  have le := content_le tag.toNat d a
  rw [element, length_cut le.2, List.append_assoc, ← cut_drop d le.1]
  revert h le; unfold content
  have b (i) : at' d i < 256 := UInt8.toNat_lt _
  split_ifs with c1 c2 c3 c4 <;> intro h le <;> simp only [ne_eq, not_true_eq_false, not_or, not_not, not_lt] at *
  · rw [Nat.add_sub_cancel_left, length_long (by omega) (b _), drop_at (by omega), drop_at (i := a + 1) (by omega), drop_at (i := a + 1 + 1) (by omega), c1.2, c2.1.1]; simp
  · rw [Nat.add_sub_cancel_left, length_short (by omega), drop_at (by omega), drop_at (i := a + 1) (by omega), c1.2]; simp

theorem at_of {d : Bytes} {a} {l} (h : d.drop a = l) (i) : at' d (a + i) = at' l i := by
  simp [at', ← h, List.getD_eq_getElem?_getD]

theorem at_left {l r : Bytes} (h : 0 < l.length) : at' (l ++ r) 0 = at' l 0 := by cases l; cases h; rfl

theorem content_complete {tag : UInt8} {d a c rest} (h : d.drop a = element tag c ++ rest) (l : c.length < 256) :
    content tag.toNat d a = (a + (element tag c).length - c.length, a + (element tag c).length) := by
  have len := congrArg List.length h
  have a0 := at_of h 0
  have a1 := at_of h 1
  have a2 := at_of h 2
  unfold content
  by_cases s : c.length < 128
  · simp only [element, length_short s, at', List.cons_append, List.getD_cons_zero, List.getD_cons_succ, List.length_drop, List.length_cons, List.length_append, List.nil_append,
      UInt8.toNat_ofNat', Nat.add_zero, List.length_nil] at len a0 a1 a2 ⊢
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ext <;> simp only <;> omega
  · simp only [element, length_long (Nat.not_lt.1 s) l, at', List.cons_append, List.getD_cons_zero, List.getD_cons_succ, List.length_drop, List.length_cons, List.length_append, List.nil_append,
      UInt8.toNat_ofNat', Nat.add_zero, List.length_nil] at len a0 a1 a2 ⊢
    have : (129 : UInt8).toNat = 129 := rfl
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]; ext <;> simp only <;> omega

/-- The fewest bytes with the sign. -/
theorem size_eq {n k : ℕ} : n.size / 8 + 1 = k + 1 ↔ n < 128 * 256 ^ k ∧ (k = 0 ∨ 128 * 256 ^ (k - 1) ≤ n) := by
  have p (k : ℕ) : 128 * 256 ^ k = 2 ^ (8 * k + 7) := by rw [pow_add, pow_mul]; norm_num [mul_comm]
  rw [p, p, ← Nat.size_le, ← Nat.lt_size]; omega

theorem fewest {b : UInt8} {c : Bytes} : (beNat (b :: c)).size / 8 + 1 = c.length + 1 ↔ b.toNat < 128 ∧ ¬ ((0 < c.length ∧ b.toNat = 0) ∧ at' c 0 < 128) := by
  rw [size_eq, beNat_cons]
  have := beNat_lt c
  have p : 0 < 256 ^ c.length := by positivity
  refine and_congr ⟨fun h => by by_contra g; nlinarith, fun h => by nlinarith⟩ ?_
  rcases c with _ | ⟨e, c⟩
  · simp
  have := beNat_lt c
  have p : 0 < 256 ^ c.length := by positivity
  simp only [beNat_cons, List.length_cons, Nat.add_sub_cancel, at', List.getD_cons_zero, pow_succ, Nat.succ_ne_zero, false_or, Nat.zero_lt_succ, true_and, not_and, not_lt]
  exact ⟨fun h z => by rw [z] at h; by_contra g; nlinarith, fun h => by
    rcases Nat.eq_zero_or_pos b.toNat with z | z
    · have := h z; nlinarith
    · nlinarith⟩

theorem integer_sound {d a} (h : (integer' d a).2 ≠ 0) :
    d.drop a = integer (beNat (cut d (integer' d a).1 (integer' d a).2)) ++ d.drop (integer' d a).2 := by
  have le := content_le 2 d a
  revert h; unfold integer'; dsimp only
  split_ifs with c1 c2 <;> intro h <;> try exact absurd rfl h
  all_goals
    have s := content_sound (tag := 2) h
    change d.drop a = element 2 (cut d (content 2 d a).1 (content 2 d a).2) ++ d.drop (content 2 d a).2 at s
    generalize content 2 d a = x at *
    obtain ⟨f, t⟩ := x
    dsimp only at *
    have e : cut d f t = .ofNat (at' d f) :: cut d (f + 1) t := by
      rw [cut, drop_at (by omega), show t - f = t - (f + 1) + 1 by omega, List.take_succ_cons]
    have b : (UInt8.ofNat (at' d f)).toNat = at' d f := by simp [at']
    have m := (fewest (b := .ofNat (at' d f)) (c := cut d (f + 1) t)).2 (by
      rw [b, length_cut le.2]
      refine ⟨by omega, fun g => c1 (.inr ⟨⟨by omega, g.1.2⟩, ?_⟩)⟩
      exact ((at_of (cut_drop d (show f + 1 ≤ t by omega)) 0).trans (at_left (by rw [length_cut le.2]; omega))).trans_lt g.2)
    rw [s, integer]
    congr 2
  · rw [show beNat (cut d (f + 1) t) = beNat (cut d f t) by rw [e, beNat_cons, b, c2]; simp, e, m]; exact (beBytes_beNat (_ :: _)).symm
  · rw [e, m]; exact (beBytes_beNat (_ :: _)).symm

theorem fits {n size : ℕ} (h : n < 256 ^ size) : n.size / 8 ≤ size := by
  have : n.size ≤ 8 * size := Nat.size_le.2 (by rwa [pow_mul]); omega
theorem lt_fewest (n : ℕ) : n < 256 ^ (n.size / 8 + 1) :=
  (Nat.lt_size_self n).trans_le (by rw [show 256 = 2 ^ 8 from rfl, ← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
theorem length_integer {n size} (h : n < 256 ^ size) (s : size ≤ 66) : (integer n).length = n.size / 8 + 3 := by
  have := fits h
  simp [integer, element, length_short (show n.size / 8 + 1 < 128 by omega)]

theorem integer_complete {d a n rest size} (h : d.drop a = integer n ++ rest) (hn : n < 256 ^ size) (hs : size ≤ 66) :
    (integer' d a).2 = a + (integer n).length ∧ beNat (cut d (integer' d a).1 (integer' d a).2) = n ∧ (integer' d a).2 - (integer' d a).1 ≤ size := by
  have k := fits hn
  have c := content_complete h (by simp; omega)
  have l := length_integer hn hs
  rw [← integer, l, length_beBytes, show a + (n.size / 8 + 3) - (n.size / 8 + 1) = a + 2 by omega] at c
  change content 2 d a = _ at c
  obtain ⟨b, r, e⟩ : ∃ b r, beBytes (n.size / 8 + 1) n = b :: r := List.exists_cons_of_length_pos (by simp)
  have lr : r.length = n.size / 8 := by simpa using (congrArg List.length e).symm
  have v : beNat (b :: r) = n := e ▸ beNat_beBytes (lt_fewest n)
  have m := fewest.1 (show (beNat (b :: r)).size / 8 + 1 = r.length + 1 by rw [v, lr])
  have d2 : d.drop (a + 2) = b :: (r ++ rest) := by
    rw [← List.drop_drop, h, integer, element, e, length_short (by simp; omega)]; rfl
  have d3 : d.drop (a + 2 + 1) = r ++ rest := by rw [← List.drop_drop, d2]; rfl
  have a0 : at' d (a + 2) = b.toNat := at_of d2 0
  have a1 (p : 0 < r.length) : at' d (a + 2 + 1) = at' r 0 := (at_of d3 0).trans (at_left p)
  rw [integer', c, l]; dsimp only
  rw [if_neg (by rw [a0]; rintro ((z | z) | z); omega; omega; exact m.2 ⟨⟨by omega, z.1.2⟩, a1 (by omega) ▸ z.2⟩), a0]
  refine ⟨rfl, ?_⟩
  dsimp only; split
  · refine ⟨?_, by omega⟩
    rw [cut, d3, List.take_left' (by omega), ← v, beNat_cons, ‹b.toNat = 0›]; simp
  · rw [cut, d2, ← List.cons_append, List.take_left' (by simp; omega)]
    refine ⟨v, ?_⟩
    have : 256 ^ r.length < 256 ^ size := by rw [← v, beNat_cons] at hn; exact lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ‹¬ b.toNat = 0›)).trans (Nat.le_add_right ..)) hn
    have := (Nat.pow_lt_pow_iff_right (by decide)).1 this; omega

/-- The two numbers that are found. -/
def found (d : Bytes) : Bytes × Bytes :=
  let r := integer' d (content 48 d 0).1
  let s := integer' d r.2
  (cut d r.1 r.2, cut d s.1 s.2)

theorem sound {size d} (h : ¬ refused size d) : (found d).1.length ≤ size ∧ (found d).2.length ≤ size ∧ d = signature (beNat (found d).1) (beNat (found d).2) := by
  simp only [refused, not_or, not_not, not_lt, ne_eq] at h
  obtain ⟨⟨⟨⟨e, z⟩, l⟩, a⟩, b⟩ := h
  have p := integer_le d (content 48 d 0).1
  have q := integer_le d (integer' d (content 48 d 0).1).2
  refine ⟨(length_cut p.2).trans_le a, (length_cut q.2).trans_le b, ?_⟩
  have c := content_sound (tag := 48) (d := d) (a := 0) (show (content 48 d 0).2 ≠ 0 by omega)
  change d = element 48 (cut d (content 48 d 0).1 (content 48 d 0).2) ++ d.drop (content 48 d 0).2 at c
  have r := integer_sound z
  rw [integer_sound (a := (integer' d (content 48 d 0).1).2) (by omega), l, e, List.drop_length, List.append_nil] at r
  rw [e, List.drop_length, List.append_nil, cut, List.take_of_length_le (by simp), r] at c
  rw [found]; dsimp only; rw [l, e]; exact c

theorem complete {size r s} (hr : r < 256 ^ size) (hs : s < 256 ^ size) (h : size ≤ 66) :
    ¬ refused size (signature r s) ∧ beNat (found (signature r s)).1 = r ∧ beNat (found (signature r s)).2 = s := by
  have lr := length_integer hr h
  have ls := length_integer hs h
  have := fits hr; have := fits hs
  have c := content_complete (tag := 48) (d := signature r s) (a := 0) (rest := []) (List.append_nil _).symm (by simp; omega)
  change content 48 _ 0 = (0 + (signature r s).length - _, 0 + (signature r s).length) at c
  have d1 : (signature r s).drop (content 48 (signature r s) 0).1 = integer r ++ integer s := by
    rw [c, signature, element, List.drop_left' (by simp; omega)]
  obtain ⟨a1, a2, a3⟩ := integer_complete d1 hr h
  have d2 : (signature r s).drop (integer' (signature r s) (content 48 (signature r s) 0).1).2 = integer s ++ [] := by rw [a1, ← List.drop_drop, d1]; simp
  obtain ⟨b1, b2, b3⟩ := integer_complete d2 hs h
  have len := congrArg List.length d1
  have c2 : (content 48 (signature r s) 0).2 = (signature r s).length := by rw [c]; simp
  refine ⟨?_, a2, b2⟩
  simp only [List.length_drop, List.length_append] at len
  simp only [refused, not_or, not_not, not_lt, ne_eq]; omega

theorem padded {size} {x : Bytes} (h : x.length ≤ size) : zeros (size - x.length) ++ x = beBytes size (beNat x) := by
  rw [← beBytes_beNat' (len := size) (bs := zeros (size - x.length) ++ x) (by simp [zeros]; omega), beNat_append]; simp

theorem halves {size} {x y : Bytes} (a : x.length ≤ size) (b : y.length ≤ size) :
    splice (splice (zeros (2 * size)) (size - x.length) x) (2 * size - y.length) y = zeros (size - x.length) ++ (x ++ (zeros (size - y.length) ++ y)) := by
  simp only [zeros]
  rw [splice_replicate (by omega), splice_right (by simp; omega), splice_right (by simp; omega), splice_replicate (by simp; omega)]
  simp only [List.length_replicate]
  congr 3 <;> simp <;> omega

theorem length_signature {size r s} (hr : r < 256 ^ size) (hs : s < 256 ^ size) (h : size ≤ 66) : (Der.signature r s).length ≤ 2 * size + 9 := by
  have := fits hr; have := fits hs
  have e := length_integer hr h ▸ length_integer hs h ▸ List.length_append (as := Der.integer r) (bs := Der.integer s)
  rw [Der.signature, Der.element, e]
  by_cases c : r.size / 8 + 3 + (s.size / 8 + 3) < 128
  · simp [length_short c, e]; omega
  · simp [length_long (Nat.not_lt.1 c) (by omega), e]; omega

/-- STATUS: a signature has one encoding: `raw` undoes `signature`. -/
theorem raw_signature {size r s} (hr : r < 256 ^ size) (hs : s < 256 ^ size) (h : size ≤ 66) : Der.raw size (Der.signature r s) = beBytes size r ++ beBytes size s := by
  have e : ∃ x : ℕ × ℕ, (x.1 < 256 ^ size ∧ x.2 < 256 ^ size) ∧ Der.signature r s = Der.signature x.1 x.2 := ⟨(r, s), ⟨hr, hs⟩, rfl⟩
  obtain ⟨-, a, b⟩ := complete e.choose_spec.1.1 e.choose_spec.1.2 h
  rw [← e.choose_spec.2] at a b
  rw [Der.raw, dif_pos e, ← a, ← b, (complete hr hs h).2.1, (complete hr hs h).2.2]

theorem raw_eq {size} (h : size ≤ 66) (d : Bytes) : Der.raw size d = if refused size d then [] else beBytes size (beNat (found d).1) ++ beBytes size (beNat (found d).2) := by
  split
  · exact dif_neg fun ⟨x, l, e⟩ => (complete l.1 l.2 h).1 (e ▸ ‹_›)
  · obtain ⟨a, b, c⟩ := sound ‹_›
    exact (congrArg _ c).trans (raw_signature ((beNat_lt _).trans_le (Nat.pow_le_pow_right (by decide) a)) ((beNat_lt _).trans_le (Nat.pow_le_pow_right (by decide) b)) h)

theorem shortest_le {x : Bytes} : shortest x ≤ x.length + 1 := Nat.succ_le_succ (fits (beNat_lt x))

theorem placed {d : Bytes} {k} (hl : d.length ≤ 66) (hk : d.length + 3 ≤ k) :
    splice (splice (splice (zeros k) 0 [2]) 1 [.ofNat (shortest d)]) (shortest d + 2 - min (shortest d) d.length) (slice d (d.length - min (shortest d) d.length) (min (shortest d) d.length)) =
      integer (beNat d) ++ zeros (k - (shortest d + 2)) := by
  have le := shortest_le (x := d)
  have lt : beNat d < 256 ^ shortest d := lt_fewest _
  rw [integer, element, ← shortest, length_beBytes, length_short (by omega)]
  generalize shortest d = n at *
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have e : beBytes n (beNat d) = zeros (n - min n d.length) ++ slice d (d.length - min n d.length) (min n d.length) := by
    rcases Nat.le_total n d.length with c | c
    · have := padded (size := d.length) (x := beBytes n (beNat d)) (by simpa)
      rw [beNat_beBytes lt, beBytes_beNat, length_beBytes] at this
      rw [min_eq_left c, slice, show d.drop (d.length - n) = beBytes n (beNat d) from (congrArg _ this.symm).trans (List.drop_left' (by simp [zeros]))]; simp [zeros, List.take_of_length_le]
    · rw [min_eq_right c, ← padded c]; simp [slice]
  have l : (slice d (d.length - min n d.length) (min n d.length)).length = min n d.length := by simp [slice]; omega
  rw [e, show splice (splice (zeros (k + 2)) 0 [2]) 1 [.ofNat n] = [2, .ofNat n] ++ zeros k from rfl, splice_right (by simp; omega), zeros, splice_replicate (by simp; omega), l]
  simp only [zeros, List.cons_append, List.nil_append, List.length_cons, List.length_nil, List.append_assoc]
  rw [show n + 2 - min n d.length - (0 + 1 + 1) = n - min n d.length by omega, show k - (n - min n d.length + min n d.length) = k + 2 - (n + 2) by omega]

end NistP.GoSmall.Words.Der
