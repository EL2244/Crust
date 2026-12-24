import Sponge.PathA
import Sponge.FiveMid
/-! Padding can be read back from a path. -/
namespace Threshold.Sponge.Five
open Skel Skel.Dist Skel.Prog Classical
open E2E (Y bytesOf unifT)
open Orc (under)

theorem rate_plain {d : Dom} {M : Bytes} (h : ¬(d = .shake128 ∧ 168 ≤ M.length)) :
    rate d M = Sponge.rate d ∧ padded d M = Sponge.padded d M := ⟨if_neg h, if_neg h⟩
theorem rate_long {d : Dom} {M : Bytes} (h : d = .shake128 ∧ 168 ≤ M.length) :
    rate d M = (if M.getD 168 0 = 0 then 136 else 72) ∧ padded d M = Keccak.pad (rate d M) 6 (M.drop 169) := ⟨if_pos h, if_pos h⟩
theorem rate_cases (d : Dom) (M : Bytes) : rate d M = 168 ∨ rate d M = 136 ∨ rate d M = 72 := by
  by_cases h : d = .shake128 ∧ 168 ≤ M.length
  · rw [(rate_long h).1]; split <;> omega
  · rw [(rate_plain h).1]; cases d <;> decide
theorem rate_168 {d : Dom} {M : Bytes} : rate d M = 168 ↔ d = .shake128 ∧ M.length < 168 := by
  by_cases h : d = .shake128 ∧ 168 ≤ M.length
  · rw [(rate_long h).1]
    exact ⟨fun k => by split at k <;> omega, fun k => by omega⟩
  · rw [(rate_plain h).1]
    refine ⟨fun k => ?_, fun k => by rw [k.1]; rfl⟩
    cases d
    · exact absurd k (by decide)
    · exact ⟨rfl, Nat.lt_of_not_le fun z => h ⟨rfl, z⟩⟩
    · exact absurd k (by decide)
/-- Every padded input is the padding of a string at its rate. -/
theorem padded_form (d : Dom) (M : Bytes) : ∃ s N, (0 < s ∧ s < 128) ∧ padded d M = Keccak.pad (rate d M) s N ∧ (IsBytes M → IsBytes N) := by
  by_cases h : d = .shake128 ∧ 168 ≤ M.length
  · exact ⟨6, _, by decide, (rate_long h).2, fun b x hx => b x (List.mem_of_mem_drop hx)⟩
  · rw [(rate_plain h).1, (rate_plain h).2]
    cases d
    · exact ⟨0x1F, M, by decide, rfl, id⟩
    · exact ⟨0x1F, M, by decide, rfl, id⟩
    · have p : ∀ x ∈ Keccak.cshakePrefix, x < 256 := Keccak.prefix_lt
      exact ⟨4, Keccak.cshakePrefix ++ M, by decide, rfl, fun b x hx => (List.mem_append.1 hx).elim (p x) (b x)⟩
theorem rate_pos' (d : Dom) (M : Bytes) : 0 < rate d M := by have := rate_cases d M; omega

theorem last_at (R : Bytes) (e k i : Nat) (h : R.length ≤ i) : (R ++ [e] ++ .replicate k 0).getD i 0 = if i = R.length then e else 0 := by
  rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right h]
  split
  · rename_i c; rw [c, Nat.sub_self]; rfl
  · obtain ⟨j, hj⟩ : ∃ j, i - R.length = j + 1 := ⟨i - R.length - 1, by omega⟩
    rw [hj, List.singleton_append, List.getElem?_cons_succ, List.getElem?_replicate]
    split <;> rfl
theorem guess_pad {r : Nat} (hr : r = 168 ∨ r = 136 ∨ r = 72) {s : Nat} (hs : 0 < s ∧ s < 128) (M : Bytes) (i : Nat) {z : Bytes}
    (hz : z.all (· == 0) = true) {P : Bytes} (h0 : P = Keccak.pad r s M) {B : List Bytes} (h4 : B = blocks r (P.length / r) P) :
    strip (·.all (· == 0)) (B ++ .replicate i z) = B ∧
      (if (B.getLastD []).getD 167 0 ≠ 0 then 168 else if (B.getLastD []).getD 135 0 ≠ 0 then 136 else 72) = r ∧
      B.flatMap (·.take r) = P ∧ strip (· == 0) (P.dropLast ++ [P.getLastD 0 - 0x80]) = M ++ [s] := by
  have r0 : 0 < r := by omega
  have len : P.length = (M.length / r + 1) * r := h0 ▸ length_pad r0 hs M
  obtain ⟨Q, e, k, h1, h2, h3⟩ := pad_last r0 hs M
  have hP : P = Q ++ [e] := h0.trans h1
  have hB : B = blocks r (M.length / r + 1) P := by rw [h4, len, Nat.mul_div_cancel _ r0]
  clear h0 h4 h1
  generalize M.length / r = n at len hB
  have lq : Q.length + 1 = n * r + r := by rw [hP, Nat.succ_mul] at len; simpa using len
  have last : (P.drop (n * r)).take r = Q.drop (n * r) ++ [e] := by
    rw [hP, List.drop_append_of_le_length (by omega), List.take_of_length_le (by simp; omega)]
  have ld : (Q.drop (n * r)).length = r - 1 := by rw [List.length_drop]; omega
  refine ⟨?_, ?_, hB ▸ blocks_join r _ P len, ?_⟩
  · rw [hB, blocks_succ]
    refine strip_end (fun x : Bytes => x.all (· == 0)) _ (y := z) ?_ hz i
    show List.all _ _ = false
    rw [last, Bool.eq_false_iff]
    intro a
    have := List.all_eq_true.1 a e (by simp)
    simp at this; omega
  · rw [hB, blocks_succ, List.getLastD_concat, last]
    generalize Q.drop (n * r) = R at ld
    have a := last_at R e (168 - r) 167 (by omega)
    rcases hr with rfl | rfl | rfl
    · rw [if_pos (show 167 = R.length by omega)] at a
      rw [if_pos (by rw [a]; omega)]
    · have b := last_at R e (168 - 136) 135 (by omega)
      rw [if_neg (show ¬167 = R.length by omega)] at a
      rw [if_pos (show 135 = R.length by omega)] at b
      rw [if_neg (by rw [a]; exact fun h => h rfl), if_pos (by rw [b]; omega)]
    · have b := last_at R e (168 - 72) 135 (by omega)
      rw [if_neg (show ¬167 = R.length by omega)] at a
      rw [if_neg (show ¬135 = R.length by omega)] at b
      rw [if_neg (by rw [a]; exact fun h => h rfl), if_neg (by rw [b]; exact fun h => h rfl)]
  · rw [hP, List.dropLast_concat, List.getLastD_concat, h3]
    exact strip_end _ _ (by simpa using Nat.ne_of_gt hs.1) rfl k
theorem guess_of {r : Nat} (hr : r = 168 ∨ r = 136 ∨ r = 72) {s : Nat} (hs : 0 < s ∧ s < 128) (M : Bytes) (i : Nat) {z : Bytes}
    (hz : z.all (· == 0) = true) {P : Bytes} (h0 : P = Keccak.pad r s M) :
    guess (blocks r (P.length / r) P ++ .replicate i z) = if r = 168 then (.shake128, M, i) else if s = 0x1F then (.shake256, M, i)
      else if s = 0x04 then (.cshake, M.drop 136, i) else (.shake128, .replicate 168 0 ++ (if r = 136 then 0 else 1) :: M, i) := by
  obtain ⟨a, b, c, e⟩ := guess_pad hr hs M i hz h0 rfl
  have l : (blocks r (P.length / r) P ++ .replicate i z).length - (blocks r (P.length / r) P).length = i := by
    rw [List.length_append, List.length_replicate]; omega
  generalize blocks r (P.length / r) P = B at a b c l
  unfold guess
  dsimp only
  rw [a, b, c, e, l, List.getLastD_concat, List.dropLast_concat]
theorem zeros_all : (List.replicate 168 0 : Bytes).all (· == 0) = true := by decide +kernel
theorem parse_of {q : XQ} (h : guess (path q) = q) : parse (path q) = some q := by
  unfold parse
  rw [h, if_pos rfl]
/-- Without the premise on bytes. -/
theorem parse_short {M : Bytes} (h : M.length < 168) (i : Nat) : parse (path (.shake128, M, i)) = some (.shake128, M, i) := by
  obtain ⟨a, b⟩ := rate_plain (d := .shake128) (M := M) fun k => by omega
  refine parse_of ?_
  show guess (blocks (rate _ _) ((padded _ _).length / rate _ _) (padded _ _) ++ _) = _
  rw [a, b]
  exact (guess_of (r := 168) (.inl rfl) (s := 0x1F) (by decide) M i zeros_all rfl).trans (if_pos rfl)
theorem parse_path {d M i j} (h : Fit (d, M, j)) : parse (path (d, M, i)) = some (d, M, i) := by
  cases d with
  | shake256 =>
    obtain ⟨a, b⟩ := rate_plain (d := .shake256) (M := M) fun k => nomatch k.1
    refine parse_of ?_
    show guess (blocks (rate _ _) ((padded _ _).length / rate _ _) (padded _ _) ++ _) = _
    rw [a, b]
    exact (guess_of (r := 136) (.inr (.inl rfl)) (s := 0x1F) (by decide) M i zeros_all rfl).trans ((if_neg (by decide)).trans (if_pos rfl))
  | cshake =>
    obtain ⟨a, b⟩ := rate_plain (d := .cshake) (M := M) fun k => nomatch k.1
    have l : Keccak.cshakePrefix.length = 136 := Keccak.prefix_length
    refine parse_of ?_
    show guess (blocks (rate _ _) ((padded _ _).length / rate _ _) (padded _ _) ++ _) = _
    rw [a, b]
    refine (guess_of (r := 136) (.inr (.inl rfl)) (s := 0x04) (by decide) (Keccak.cshakePrefix ++ M) i zeros_all rfl).trans ?_
    rw [if_neg (by decide), if_neg (by decide), if_pos rfl, List.drop_left' l]
  | shake128 =>
    rcases h.2 rfl with k | ⟨t, ht, x, k⟩
    · exact parse_short k i
    have k : M = List.replicate 168 0 ++ t :: x := k
    have c : Dom.shake128 = .shake128 ∧ 168 ≤ M.length := ⟨rfl, by rw [k, List.length_append, List.length_replicate]; omega⟩
    have g : M.getD 168 0 = t := by
      rw [k, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_replicate]), List.length_replicate]; rfl
    have e : M.drop 169 = x := by
      rw [k, show 169 = 168 + 1 from rfl, ← List.drop_drop, List.drop_left' List.length_replicate]; rfl
    obtain ⟨a, b⟩ := rate_long c
    rw [g] at a
    rw [e] at b
    refine parse_of ?_
    show guess (blocks (rate _ _) ((padded _ _).length / rate _ _) (padded _ _) ++ _) = _
    refine (guess_of (rate_cases _ _) (s := 6) (by decide) x i zeros_all b).trans ?_
    rw [a]
    by_cases z : t = 0
    · rw [if_pos z, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl, k, z]
    · rw [if_neg z, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), k, show t = 1 by omega]
theorem path_parse {p q} (h : parse p = some q) : path q = p := by
  unfold parse at h
  split at h
  · cases h; assumption
  · cases h
theorem padded_length (d : Dom) (M : Bytes) : (padded d M).length = (padded d M).length / rate d M * rate d M := by
  obtain ⟨s, N, a, e, -⟩ := padded_form d M
  rw [e, length_pad (rate_pos' d M) a, Nat.mul_div_cancel _ (rate_pos' d M)]
theorem padded_bytes {d : Dom} {M : Bytes} (h : IsBytes M) : IsBytes (padded d M) := by
  obtain ⟨s, N, a, e, b⟩ := padded_form d M
  rw [e]; exact pad_bytes (rate_pos' d M) a (b h)
theorem path_blocks {d M i} (h : IsBytes M) : ∀ b ∈ path (d, M, i), b.length = 168 ∧ IsBytes b := fun b hb => by
  rcases List.mem_append.1 hb with k | k
  · exact blocks_fit (by have := rate_cases d M; omega) _ _ (padded_length d M) (padded_bytes h) b k
  · rw [(List.mem_replicate.1 k).2]
    exact ⟨List.length_replicate, fun x hx => by rw [(List.mem_replicate.1 hx).2]; decide⟩
theorem path_length (d M i) : (path (d, M, i)).length = (padded d M).length / rate d M + i := by
  simp only [path, List.length_append, length_blocks, List.length_replicate]
theorem path_prefix (d M) {i j : Nat} (h : i ≤ j) : path (d, M, i) <+: path (d, M, j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨.replicate k (.replicate 168 0), by simp only [path, List.append_assoc, List.replicate_append_replicate]⟩
theorem padded_pos (d : Dom) (M : Bytes) : 1 ≤ (padded d M).length / rate d M := by
  obtain ⟨s, N, a, e, -⟩ := padded_form d M
  rw [e, length_pad (rate_pos' d M) a, Nat.mul_div_cancel _ (rate_pos' d M)]; exact Nat.le_add_left ..
theorem parse_nil : parse [] = none := by decide +kernel
theorem parse_first : parse [diff firstBlock zero] = none := by decide +kernel
end Threshold.Sponge.Five
