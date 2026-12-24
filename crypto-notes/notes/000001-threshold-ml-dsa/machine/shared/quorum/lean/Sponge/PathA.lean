import Sponge.Mid
/-! Padding can be read back from a path. -/
namespace Threshold.Sponge
open Skel Skel.Dist Skel.Prog Classical
open E2E (Y bytesOf unifT)
open Orc (under)

theorem length_blocks (r n : Nat) (P : Bytes) : (blocks r n P).length = n := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih => simp [blocks, ih]
theorem blocks_succ (r n : Nat) (P : Bytes) :
    blocks r (n + 1) P = blocks r n P ++ [(P.drop (n * r)).take r ++ .replicate (168 - r) 0] := by
  induction n generalizing P with
  | zero => simp [blocks]
  | succ n ih =>
    rw [blocks, ih, blocks, List.drop_drop, List.cons_append, show r + n * r = (n + 1) * r by rw [Nat.succ_mul]; omega]
theorem blocks_join (r n : Nat) (P : Bytes) (h : P.length = n * r) : (blocks r n P).flatMap (·.take r) = P := by
  induction n generalizing P with
  | zero => exact (List.eq_nil_of_length_eq_zero (by omega)).symm
  | succ n ih =>
    rw [Nat.succ_mul] at h
    rw [blocks, List.flatMap_cons, ih _ (by rw [List.length_drop]; omega), List.take_left' (by rw [List.length_take]; omega),
      List.take_append_drop]
theorem blocks_fit {r : Nat} (hr : r ≤ 168) (n : Nat) (P : Bytes) (h : P.length = n * r) (hb : IsBytes P) :
    ∀ b ∈ blocks r n P, b.length = 168 ∧ IsBytes b := by
  induction n generalizing P with
  | zero => exact nofun
  | succ n ih =>
    rw [Nat.succ_mul] at h
    refine List.forall_mem_cons.2 ⟨⟨by simp only [List.length_append, List.length_take, List.length_replicate]; omega, fun x hx => ?_⟩,
      ih _ (by rw [List.length_drop]; omega) fun x hx => hb x (List.mem_of_mem_drop hx)⟩
    rcases List.mem_append.1 hx with k | k
    · exact hb x (List.mem_of_mem_take k)
    · rw [(List.mem_replicate.1 k).2]; decide
theorem strip_end {α : Type} (z : α → Bool) (l : List α) {x y : α} (hx : z x = false) (hy : z y = true) (i : Nat) :
    strip z (l ++ [x] ++ .replicate i y) = l ++ [x] := by
  have : ∀ t : List α, (List.replicate i y ++ t).dropWhile z = t.dropWhile z := fun t => by
    induction i with
    | zero => rfl
    | succ i ih => rw [List.replicate_succ, List.cons_append, List.dropWhile_cons_of_pos hy, ih]
  unfold strip
  rw [List.reverse_append, List.reverse_replicate, this, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.dropWhile_cons_of_neg (by simp [hx]), List.reverse_cons, List.reverse_reverse]

theorem length_pad {r : Nat} (hr : 0 < r) {s : Nat} (hs : 0 < s ∧ s < 128) (M : Bytes) : (Keccak.pad r s M).length = (M.length / r + 1) * r := by
  have hm := Nat.mod_lt M.length hr
  have hdm := Nat.div_add_mod M.length r
  rw [Nat.succ_mul, Nat.mul_comm]; rw [Keccak.pad_eq hr hs]; simp only [List.length_append]; split <;> simp <;> omega
theorem pad_last {r s : Nat} (hr : 0 < r) (hs : 0 < s ∧ s < 128) (M : Bytes) :
    ∃ Q e k, Keccak.pad r s M = Q ++ [e] ∧ 128 ≤ e ∧ Q ++ [e - 128] = M ++ [s] ++ .replicate k 0 := by
  rw [Keccak.pad_eq hr hs]
  split
  · exact ⟨M, s + 128, 0, rfl, by omega, by simp⟩
  · refine ⟨M ++ s :: .replicate (r - M.length % r - 2) 0, 128, r - M.length % r - 2 + 1, by simp, by omega, ?_⟩
    rw [List.replicate_succ']; simp
theorem pad_bytes {r s : Nat} (hr : 0 < r) (hs : 0 < s ∧ s < 128) {M : Bytes} (h : IsBytes M) : IsBytes (Keccak.pad r s M) := fun x hx => by
  rw [Keccak.pad_eq hr hs] at hx
  rcases List.mem_append.1 hx with k | k
  · exact h x k
  · split at k <;> simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil, or_false] at k <;> omega

/-- The three values that guess computes first. -/
theorem guess_pad {r : Nat} (hr : r = 136 ∨ r = 168) {s : Nat} (hs : 0 < s ∧ s < 128) (M : Bytes) (i : Nat) :
    let P := Keccak.pad r s M
    let B := blocks r (P.length / r) P
    strip (·.all (· == 0)) (B ++ .replicate i (.replicate 168 0)) = B ∧
      (if (B.getLastD []).getD 167 0 = 0 then 136 else 168) = r ∧ B.flatMap (·.take r) = P ∧
      strip (· == 0) (P.dropLast ++ [P.getLastD 0 - 0x80]) = M ++ [s] := by
  intro P B
  have r0 : 0 < r := by omega
  have len : P.length = (M.length / r + 1) * r := length_pad r0 hs M
  obtain ⟨Q, e, k, h1, h2, h3⟩ := pad_last r0 hs M
  have hP : P = Q ++ [e] := h1
  have hB : B = blocks r (M.length / r + 1) P := by show blocks r (P.length / r) P = _; rw [len, Nat.mul_div_cancel _ r0]
  generalize M.length / r = n at len hB
  have lq : Q.length + 1 = n * r + r := by rw [hP, Nat.succ_mul] at len; simpa using len
  have last : (P.drop (n * r)).take r = Q.drop (n * r) ++ [e] := by
    rw [hP, List.drop_append_of_le_length (by omega), List.take_of_length_le (by simp; omega)]
  have ld : (Q.drop (n * r)).length = r - 1 := by rw [List.length_drop]; omega
  refine ⟨?_, ?_, hB ▸ blocks_join r _ P len, ?_⟩
  · rw [hB, blocks_succ]
    refine strip_end _ _ ?_ (by decide +kernel) i
    rw [last, Bool.eq_false_iff]
    intro a
    have := List.all_eq_true.1 a e (by simp)
    simp at this; omega
  · rw [hB, blocks_succ, List.getLastD_concat, last]
    generalize Q.drop (n * r) = R at ld
    rcases hr with rfl | rfl
    · rw [if_pos]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega), List.getElem?_replicate]
      split <;> rfl
    · rw [if_neg]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega), ld]
      show e ≠ 0
      omega
  · rw [hP, List.dropLast_concat, List.getLastD_concat, h3]
    exact strip_end _ _ (by simpa using Nat.ne_of_gt hs.1) rfl k

theorem guess_path (d M i) : guess (path (d, M, i)) = (d, M, i) := by
  cases d with
  | shake256 =>
    obtain ⟨a, b, c, e⟩ := guess_pad (r := 136) (.inl rfl) (s := 0x1F) (by decide) M i
    simp only [guess, path, padded, rate, a, b, c, e]
    simp [length_blocks]
  | shake128 =>
    obtain ⟨a, b, c, e⟩ := guess_pad (r := 168) (.inr rfl) (s := 0x1F) (by decide) M i
    simp only [guess, path, padded, rate, a, b, c, e]
    simp [length_blocks]
  | cshake =>
    obtain ⟨a, b, c, e⟩ := guess_pad (r := 136) (.inl rfl) (s := 0x04) (by decide) (Keccak.cshakePrefix ++ M) i
    have l : Keccak.cshakePrefix.length = 136 := Keccak.prefix_length
    simp only [guess, path, padded, rate, a, b, c, e]
    rw [List.getLastD_concat, List.dropLast_concat]
    simp only [length_blocks, List.length_append, List.length_replicate, Nat.add_sub_cancel_left]
    rw [if_neg (by decide), if_neg (by decide), if_pos rfl, List.drop_left' l]

theorem parse_path {d M i} (_h : IsBytes M) : parse (path (d, M, i)) = some (d, M, i) := by
  unfold parse
  rw [guess_path, if_pos rfl]
theorem path_parse {p q} (h : parse p = some q) : path q = p := by
  unfold parse at h
  split at h
  · cases h; assumption
  · cases h
theorem padded_length (d : Dom) (M : Bytes) : (padded d M).length = (padded d M).length / rate d * rate d := by
  have k : ∀ r s N, 0 < r → 0 < s ∧ s < 128 → (Keccak.pad r s N).length = (Keccak.pad r s N).length / r * r := fun r s N h g => by
    rw [length_pad h g, Nat.mul_div_cancel _ h]
  cases d <;> exact k _ _ _ (by decide) (by decide)
theorem padded_bytes {d : Dom} {M : Bytes} (h : IsBytes M) : IsBytes (padded d M) := by
  cases d
  · exact pad_bytes (by decide) (by decide) h
  · exact pad_bytes (by decide) (by decide) h
  · have p : ∀ x ∈ Keccak.cshakePrefix, x < 256 := Keccak.prefix_lt
    exact pad_bytes (by decide) (by decide) fun x hx => (List.mem_append.1 hx).elim (p x) (h x)
theorem path_blocks {d M i} (h : IsBytes M) : ∀ b ∈ path (d, M, i), b.length = 168 ∧ IsBytes b := fun b hb => by
  rcases List.mem_append.1 hb with k | k
  · exact blocks_fit (by cases d <;> decide) _ _ (padded_length d M) (padded_bytes h) b k
  · rw [(List.mem_replicate.1 k).2]
    exact ⟨List.length_replicate, fun x hx => by rw [(List.mem_replicate.1 hx).2]; decide⟩
theorem path_length (d M i) : (path (d, M, i)).length = (padded d M).length / rate d + i := by
  simp only [path, List.length_append, length_blocks, List.length_replicate]
theorem path_prefix (d M) {i j : Nat} (h : i ≤ j) : path (d, M, i) <+: path (d, M, j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨.replicate k (.replicate 168 0), by simp only [path, List.append_assoc, List.replicate_append_replicate]⟩
theorem parse_nil : parse [] = none := by decide +kernel
theorem parse_first : parse [diff firstBlock zero] = none := by decide +kernel
end Threshold.Sponge
