import Moulin.Counted.BytesSig
import MoulinMajority.Counted.Proof.Programs.WireLongParse
open Common
noncomputable section
set_option exponentiation.threshold 2100
namespace MoulinMajority.Counted.Cheaters.Gate
open Classical Shared.Games Shared.GamesMoulin MoulinMajority Cost.Val MoulinMajority.Counted.Programs MoulinMajority.Counted.Programs.Wire
variable {d y : Bytes} {i n : ℕ}

def nb (y : Bytes) : ℕ := (y.getD 0 0).val
def vb (y : Bytes) : ℕ := highFirst (y.drop 1) (min (nb y) 33)
def Good (n V k : ℕ) : Prop := n ≤ 33 ∧ V % 8 = 0 ∧ n = (V.size - 1) / 8 + 1 ∧ 1 + n + V / 8 ≤ k
abbrev Spots := ℕ × List (ℕ × ℕ) × Option (ℕ × ℕ)
def onward (len n V : ℕ) (s : Spots) : Spots := if Good n V (len - s.1) then
  (s.1 + (1 + n) + V / 8, if s.2.1.length < 7 then (s.1 + (1 + n), V / 8) :: s.2.1 else s.2.1, some (s.1 + (1 + n), V / 8))
  else (len + 1, s.2)
def stride (d : Bytes) (s : Spots) : Spots := if s.1 < d.length then onward d.length (nb (d.drop s.1)) (vb (d.drop s.1)) s else s
def partAt (d : Bytes) (x : ℕ × ℕ) : Bytes := (d.drop x.1).take x.2
theorem log2_size (V : ℕ) : V.log2 = V.size - 1 := by
  rw [_root_.Cost.size_log', Nat.log2_eq_log_two]; split_ifs with e
  · simp [e]
  · rfl
theorem le_integer : ∀ y : Bytes, le y.length (integer y) = y
  | [] => rfl
  | z :: y => by
    have := z.isLt
    rw [List.length_cons, Byte.le_succ, show integer (z :: y) = z.val + 256 * integer y from rfl,
      show (z.val + 256 * integer y) / 256 = integer y by omega, le_integer y]
    congr 1; exact Fin.ext (by simp)
theorem good_sound (h : Good (nb y) (vb y) y.length) :
    y.take (1 + nb y + vb y / 8) = encode [(y.drop (1 + nb y)).take (vb y / 8)] := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have l : ((y.drop (1 + nb y)).take (vb y / 8)).length = vb y / 8 := by simp; omega
  have e : 8 * (vb y / 8) = vb y := by omega
  rw [Byte.encode_cons, Byte.encode_nil, List.append_nil, l, Byte.lenBytes, e, log2_size, ← h3]
  have v : vb y = integer ((y.drop 1).take (nb y)).reverse := by
    rw [vb, min_eq_left h1, highFirst_eq _ _ (by simp; omega)]
  have := le_integer ((y.drop 1).take (nb y)).reverse
  rw [← v, List.length_reverse, List.length_take, min_eq_left (by simp; omega)] at this
  rw [this, List.reverse_reverse, List.take_add, add_comm 1 (nb y)]
  rcases y with _ | ⟨z, y⟩
  · simp at h4
  · simp [nb]
theorem good_encode (p : Bytes) (l : List Bytes) (h : p.length < 2 ^ 255) : let y := encode (p :: l)
    Good (nb y) (vb y) y.length ∧ y.drop (1 + nb y + vb y / 8) = encode l := by
  have n33 : Byte.lenBytes p.length ≤ 33 := by
    unfold Byte.lenBytes
    rcases Nat.eq_zero_or_pos p.length with e | e
    · simp [e]
    · have : (8 * p.length).log2 < 260 := (Nat.log2_lt (by omega)).2 (by omega)
      omega
  have lt := Byte.lt_lenBytes p.length
  have lg : Byte.lenBytes p.length = ((8 * p.length).size - 1) / 8 + 1 := by rw [← log2_size]; rfl
  rw [Byte.encode_cons]
  generalize Byte.lenBytes p.length = n at n33 lt lg
  have len : (le n (8 * p.length)).reverse.length = n := by rw [List.length_reverse, Byte.le_length]
  intro y
  have A : nb y = n := Nat.mod_eq_of_lt (by omega)
  have B : vb y = 8 * p.length := by
    rw [vb, A, min_eq_left n33]
    simp only [y, List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_assoc]
    rw [highFirst_eq _ _ (by simp only [List.length_append, len]; omega), List.take_left' len, List.reverse_reverse, Byte.integer_le,
      Nat.mod_eq_of_lt lt]
  rw [A, B, Nat.mul_div_cancel_left _ (by norm_num)]
  refine ⟨⟨n33, by omega, lg, by simp only [y, List.length_append, List.length_cons, len]; omega⟩, List.drop_left' ?_⟩
  simp only [List.length_append, List.length_cons, len]; omega
def Along (d : Bytes) (i : ℕ) (s : Spots) : Prop := (s.1 ≤ d.length ∧ (s.1 = d.length ∨ i ≤ s.1) ∧ (∃ l, encode l = d.take s.1 ∧
    s.2.1.reverse.map (partAt d) = l.take 7 ∧ s.2.2.map (partAt d) = l.getLast?) ∧ ∀ l, encode l = d → ∃ l', encode l' = d.drop s.1) ∨
  (s.1 = d.length + 1 ∧ ∀ l, encode l ≠ d)
theorem along_stride (h : d.length < 2 ^ 255) {s : Spots} (a : Along d i s) : Along d (i + 1) (stride d s) := by
  unfold stride; split_ifs with e
  swap
  · rcases a with ⟨a1, -, a3⟩ | a
    exacts [.inl ⟨a1, .inl (by omega), a3⟩, .inr a]
  rcases a with ⟨a1, a2, ⟨l, l1, l2, l3⟩, a4⟩ | a
  swap
  · omega
  have next : ∀ l, encode l = d → Good (nb (d.drop s.1)) (vb (d.drop s.1)) (d.drop s.1).length ∧
      ∃ l', encode l' = (d.drop s.1).drop (1 + nb (d.drop s.1) + vb (d.drop s.1) / 8) := fun l g => by
    obtain ⟨_ | ⟨p, l'⟩, g'⟩ := a4 l g
    · have := congrArg List.length g'; simp [Byte.encode_nil] at this; omega
    · have := Byte.length_lt_of_mem (List.mem_cons_self (a := p) (l := l'))
      have q := good_encode p l' (by rw [g', List.length_drop] at this; omega)
      rw [g'] at q; exact ⟨q.1, l', q.2.symm⟩
  rw [List.length_drop] at next
  unfold onward
  by_cases g : Good (nb (d.drop s.1)) (vb (d.drop s.1)) (d.length - s.1)
  swap
  · rw [if_neg g]; exact .inr ⟨rfl, fun l q => g (next l q).1⟩
  rw [if_pos g]
  have S := good_sound (y := d.drop s.1) (by rwa [List.length_drop])
  have g4 := g.2.2.2
  generalize nb (d.drop s.1) = n at *; generalize vb (d.drop s.1) / 8 = V at *
  have len := congrArg List.length l2
  simp only [List.length_map, List.length_reverse, List.length_take] at len
  refine .inl ⟨by simp only; omega, .inr (by simp only; omega), ⟨l ++ [partAt d (s.1 + (1 + n), V)], ?_, ?_, by simp⟩, fun l q => ?_⟩
  · rw [show encode (l ++ [partAt d (s.1 + (1 + n), V)]) = encode l ++ encode [partAt d (s.1 + (1 + n), V)] by simp [encode],
      l1, partAt, ← List.drop_drop, ← S, ← List.take_add, ← add_assoc]
  · simp only; split_ifs with q
    · rw [List.reverse_cons, List.map_append, l2, List.take_of_length_le (by omega), List.take_of_length_le (by simp; omega)]; rfl
    · rw [l2, List.take_append_of_le_length (by omega)]
  · obtain ⟨-, l', q'⟩ := next l q
    exact ⟨l', by rw [q', List.drop_drop, add_assoc s.1]⟩
def strides (d : Bytes) (i : ℕ) : Spots := (stride d)^[i] (0, [], none)
theorem along_strides (h : d.length < 2 ^ 255) : ∀ i, Along d i (strides d i)
  | 0 => .inl ⟨Nat.zero_le _, .inr le_rfl, ⟨[], rfl, rfl, rfl⟩, fun l e => ⟨l, e⟩⟩
  | i + 1 => by rw [strides, Function.iterate_succ_apply']; exact along_stride h (along_strides h i)
theorem strides_end (h : d.length < 2 ^ 255) : let s := strides d d.length
    ((decodeParts d).map fun l => (l.take 7, l.getLast?)) =
      if s.1 = d.length then some (s.2.1.reverse.map (partAt d), s.2.2.map (partAt d)) else none := by
  intro s
  rcases along_strides h d.length with ⟨a1, a2, ⟨l, l1, l2, l3⟩, -⟩ | ⟨a, a'⟩
  · have e : s.1 = d.length := by simp only [s]; omega
    rw [show (strides d d.length).1 = d.length from e, List.take_length] at l1
    have := Byte.decode_encode l (by rw [l1]; exact h.trans (Nat.pow_lt_pow_right (by decide) (by decide)))
    rw [l1] at this
    rw [if_pos e, this, l2, l3]; rfl
  · rw [if_neg (by simp only [s]; omega), decodeParts, dif_neg fun ⟨l, q⟩ => a' l q]; rfl
end MoulinMajority.Counted.Cheaters.Gate
