import Sponge.Mid
import Keccak.Lanes
/-! Padding can be read back from a path. -/
namespace MlDsa.Sponge
open Skel Skel.Dist Skel.Prog Classical
open Problems (Y bytesOf unifT)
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
theorem pad_last {r : Nat} (hr : 0 < r) {s : Nat} (hs : 0 < s ∧ s < 128) (M : Bytes) :
    ∃ Q e k, Keccak.pad r s M = Q ++ [e] ∧ 128 ≤ e ∧ Q ++ [e - 128] = M ++ [s] ++ .replicate k 0 := by
  rw [Keccak.pad_eq hr hs]
  split
  · exact ⟨M, s + 128, 0, rfl, by omega, by simp⟩
  · refine ⟨M ++ s :: .replicate (r - M.length % r - 2) 0, 128, r - M.length % r - 2 + 1, by simp, by omega, ?_⟩
    rw [List.replicate_succ']; simp
theorem pad_bytes {r : Nat} (hr : 0 < r) {s : Nat} (hs : 0 < s ∧ s < 128) {M : Bytes} (h : IsBytes M) : IsBytes (Keccak.pad r s M) := fun x hx => by
  rw [Keccak.pad_eq hr hs] at hx
  rcases List.mem_append.1 hx with k | k
  · exact h x k
  · split at k <;> simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil, or_false] at k <;> omega

theorem rate_cases (d : Dom) : rate d = 168 ∨ rate d = 136 := by cases d <;> decide
theorem rate_pos (d : Dom) : 0 < rate d := by cases d <;> decide
theorem padded_length (d : Dom) (M : Bytes) : (padded d M).length = (M.length / rate d + 1) * rate d := length_pad (rate_pos d) (by decide) M
theorem padded_blocks (d : Dom) (M : Bytes) : (padded d M).length / rate d = M.length / rate d + 1 := by
  rw [padded_length, Nat.mul_div_cancel _ (rate_pos d)]
/-- The last block of a padded string ends in a byte that is not zero. -/
theorem blocks_last (d : Dom) (M : Bytes) : ∃ R e, R.length + 1 = rate d ∧ e ≠ 0 ∧ blocks (rate d) ((padded d M).length / rate d) (padded d M) =
    blocks (rate d) (M.length / rate d) (padded d M) ++ [R ++ [e] ++ .replicate (168 - rate d) 0] := by
  have len := padded_length d M
  obtain ⟨Q, e, k, h1, h2, -⟩ := pad_last (rate_pos d) (s := 0x1F) (by decide) M
  have hP : padded d M = Q ++ [e] := h1
  have r0 := rate_pos d
  rw [padded_blocks, blocks_succ]
  generalize M.length / rate d = n at len
  have lq : Q.length + 1 = n * rate d + rate d := by rw [hP, Nat.succ_mul] at len; simpa using len
  refine ⟨Q.drop (n * rate d), e, by rw [List.length_drop]; omega, by omega, ?_⟩
  rw [hP, List.drop_append_of_le_length (by omega), List.take_of_length_le (by simp; omega)]

/-- The block ends in 32 zeros. -/
abbrev Flat (b : Bytes) : Prop := b.drop 136 = .replicate 32 0
theorem Flat.at {b : Bytes} (h : Flat b) {i : Nat} (hi : 136 ≤ i) : b.getD i 0 = 0 := by
  have e : b[i]? = (b.drop 136)[i - 136]? := by rw [List.getElem?_drop, show 136 + (i - 136) = i by omega]
  rw [List.getD_eq_getElem?_getD, e, h, List.getElem?_replicate]
  split <;> rfl
theorem not128 : ∀ {p : List Bytes}, (∀ b ∈ p, Flat b) → is128 p = false
  | [], _ => rfl
  | b :: _, h => by
    show (b.getD 167 0 != 0) = false
    rw [(h b List.mem_cons_self).at (by decide)]; rfl
theorem blocks_flat (n : Nat) (P : Bytes) (h : P.length = n * 136) : ∀ b ∈ blocks 136 n P, Flat b := by
  induction n generalizing P with
  | zero => exact nofun
  | succ n ih =>
    refine List.forall_mem_cons.2 ⟨?_, ih _ (by rw [List.length_drop]; omega)⟩
    exact List.drop_left' (by rw [List.length_take]; omega)
theorem path_flat (M : Bytes) (i : Nat) : ∀ b ∈ path (.shake256, M, i), Flat b := fun b hb => by
  rcases List.mem_append.1 hb with k | k
  · exact blocks_flat _ _ (by rw [padded_blocks]; exact padded_length .shake256 M) b k
  · rw [(List.mem_replicate.1 k).2]; decide +kernel
theorem path_short {M : Bytes} (h : M.length < 168) :
    ∃ B : Bytes, B.getD 167 0 ≠ 0 ∧ ∀ i, path (.shake128, M, i) = B :: .replicate i (.replicate 168 0) := by
  obtain ⟨R, e, l, ne, b⟩ := blocks_last .shake128 M
  have l : R.length = 167 := Nat.succ.inj l
  rw [show M.length / rate .shake128 = 0 from Nat.div_eq_of_lt h] at b
  refine ⟨R ++ [e] ++ .replicate (168 - rate .shake128) 0, ?_, fun i => by simp only [path, b]; rfl⟩
  rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right (by omega), l]
  exact ne
theorem is128_path {M : Bytes} (h : M.length < 168) (i : Nat) : is128 (path (.shake128, M, i)) = true := by
  obtain ⟨B, a, b⟩ := path_short h
  rw [b]
  exact bne_iff_ne.2 a
theorem parse_of {d : Dom} {M : Bytes} (h : d = .shake128 → M.length < 168) (i : Nat) : parse (path (d, M, i)) = some (d, M, i) := by
  have k : (if is128 (path (d, M, i)) then Dom.shake128 else .shake256) = d := by
    cases d
    · rw [not128 (path_flat M i)]; rfl
    · rw [is128_path (h rfl)]; rfl
  have s : strip (·.all (· == 0)) (path (d, M, i)) = blocks (rate d) ((padded d M).length / rate d) (padded d M) := by
    obtain ⟨R, e, -, ne, b⟩ := blocks_last d M
    show strip _ (_ ++ _) = _
    rw [b]
    refine strip_end _ _ (Bool.eq_false_iff.2 fun a => ne ?_) (by decide +kernel) i
    simpa using List.all_eq_true.1 a e (by simp)
  have j := blocks_join (rate d) ((padded d M).length / rate d) (padded d M) (by rw [padded_blocks]; exact padded_length d M)
  obtain ⟨Q, e, n, h1, -, h3⟩ := pad_last (rate_pos d) (s := 0x1F) (by decide) M
  have g : guess (path (d, M, i)) = (d, M, i) := by
    unfold guess
    simp only [k, s, j]
    rw [show padded d M = Q ++ [e] from h1, List.dropLast_concat, List.getLastD_concat, h3, strip_end _ _ (by decide) rfl n, List.dropLast_concat,
      ← show padded d M = Q ++ [e] from h1, path, List.length_append, List.length_replicate, Nat.add_sub_cancel_left]
  rw [parse, g, if_pos rfl]
theorem parse_short {M : Bytes} (h : M.length < 168) (i : Nat) : parse (path (.shake128, M, i)) = some (.shake128, M, i) := parse_of (fun _ => h) i
theorem path_parse {p q} (h : parse p = some q) : path q = p := by
  unfold parse at h
  split at h
  · cases h; assumption
  · cases h
theorem parse_kind {p q} (h : parse p = some q) : q.1 = if is128 p then .shake128 else .shake256 := by
  unfold parse at h
  split at h <;> cases h
  rfl
theorem path_blocks {d M i} (h : IsBytes M) : ∀ b ∈ path (d, M, i), b.length = 168 ∧ IsBytes b := fun b hb => by
  rcases List.mem_append.1 hb with k | k
  · exact blocks_fit (by have := rate_cases d; omega) _ _ (by rw [padded_blocks]; exact padded_length d M) (pad_bytes (rate_pos d) (by decide) h) b k
  · rw [(List.mem_replicate.1 k).2]
    exact ⟨List.length_replicate, fun x hx => by rw [(List.mem_replicate.1 hx).2]; decide⟩
theorem path_length (d M i) : (path (d, M, i)).length = (padded d M).length / rate d + i := by
  simp only [path, List.length_append, length_blocks, List.length_replicate]
theorem path_prefix (d M) {i j : Nat} (h : i ≤ j) : path (d, M, i) <+: path (d, M, j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨.replicate k (.replicate 168 0), by simp only [path, List.append_assoc, List.replicate_append_replicate]⟩
theorem parse_nil : parse [] = none := by decide +kernel
theorem asked_start : Sim.start.asked = [] := by
  simp only [Sim.start, Sim.asked, List.flatMap_cons, List.flatMap_nil, shows, parse_nil, List.append_nil]
end MlDsa.Sponge
