import CallerProg.Naming
import CallerProg.More
import Caller.Stmt
/-! A text has one naming at most, and the contract of its test. -/
namespace Threshold.Caller

theorem Naming.text_eq (n : Naming) : n.text =
    str "owner " ++ n.owner ++ 10 :: (str "use " ++ n.use ++ 10 :: (str "family " ++ n.family ++ 10 :: (str "number " ++ dec n.number ++ 10 :: n.rest))) := by
  simp [Naming.text, Naming.fixed]
theorem number_line (d : Nat) : 10 ∉ str "number " ++ dec d := fun m =>
  (List.mem_append.1 m).elim (by decide) fun h => by have := dec_digit d 10 h; omega
/-- **A text has one naming at most.** -/
theorem Naming.unique {n n' : Naming} (h : n.Ok) (h' : n'.Ok) (e : n.text = n'.text) : n = n' := by
  rw [n.text_eq, n'.text_eq] at e
  obtain ⟨e1, e⟩ := line_inj (h.1 _ (by simp [Naming.fixed])).1 (h'.1 _ (by simp [Naming.fixed])).1 e
  obtain ⟨e2, e⟩ := line_inj (h.1 _ (by simp [Naming.fixed])).1 (h'.1 _ (by simp [Naming.fixed])).1 e
  obtain ⟨e3, e⟩ := line_inj (h.1 _ (by simp [Naming.fixed])).1 (h'.1 _ (by simp [Naming.fixed])).1 e
  obtain ⟨e4, e⟩ := line_inj (number_line _) (number_line _) e
  cases n; cases n'
  simp only [Naming.mk.injEq]
  exact ⟨List.append_cancel_left e1, List.append_cancel_left e2, List.append_cancel_left e3, dec_inj (List.append_cancel_left e4), e⟩
theorem named_iff {d : Nat} {t : Bytes} {n : Naming} : named d t = some n ↔ n.Ok ∧ n.number = d ∧ n.text = t := by
  unfold named
  split
  · rename_i h
    obtain ⟨a, b, c⟩ := h.choose_spec
    exact ⟨fun e => Option.some.inj e ▸ ⟨a, b, c⟩, fun ⟨a', _, c'⟩ => congrArg some (Naming.unique a a' (c.trans c'.symm))⟩
  · rename_i h; exact ⟨nofun, fun k => absurd ⟨n, k⟩ h⟩
theorem named_none {d : Nat} {t : Bytes} (h : ∀ n : Naming, n.Ok → n.number = d → n.text ≠ t) : named d t = none := by
  cases e : named d t with
  | none => rfl
  | some n => obtain ⟨a, b, c⟩ := named_iff.1 e; exact absurd c (h n a b)
end Threshold.Caller

namespace Threshold.CCode
open Threshold.Lang Threshold.Caller Classical
variable (O : Oracle)

theorem c_next.spec (o : Nat) (t : Vec) (ho : o ≤ t.size) (ht : t.size < 2 ^ 32) : c_next.Does O [o] [t] fun r _ =>
    (r ≠ 0 → o < r ∧ r ≤ t.size ∧ rd t (r - 1) = 10 ∧ ∀ k, o ≤ k → k < r - 1 → rd t k ≠ 10 ∧ rd t k ≠ 0) ∧
    (r = 0 → ∀ e, o ≤ e → e < t.size → rd t e = 10 → ∃ k, o ≤ k ∧ k < e ∧ (rd t k = 10 ∨ rd t k = 0)) := by
  vc_start; vc
  vc_for (on = 1 ∧ r = 0 ∧ ∀ k, o ≤ k → k < i → rd t k ≠ 10 ∧ rd t k ≠ 0) ∨
    (on = 0 ∧ r = 0 ∧ ∃ j, o ≤ j ∧ rd t j = 0 ∧ ∀ k, o ≤ k → k < j → rd t k ≠ 10) ∨
    (on = 0 ∧ o < r ∧ r ≤ t.size ∧ rd t (r - 1) = 10 ∧ ∀ k, o ≤ k → k < r - 1 → rd t k ≠ 10 ∧ rd t k ≠ 0)
  · exact .inl ⟨rfl, rfl, by omega⟩
  · vc
    · obtain ⟨-, -, h⟩ := inv.resolve_right (by omega)
      exact .inr (.inr ⟨rfl, by omega, by omega, by rw [hr]; exact hc, fun k a b => h k a (by omega)⟩)
    · obtain ⟨-, z, h⟩ := inv.resolve_right (by omega)
      exact .inr (.inl ⟨rfl, z, i, lo_i, hc, fun k a b => (h k a b).1⟩)
    · obtain ⟨y, z, h⟩ := inv.resolve_right (by omega)
      refine .inl ⟨y, z, fun k a b => ?_⟩
      by_cases e : k = i
      · subst e; exact ⟨by assumption, hc⟩
      · exact h k a (by omega)
    · exact .inr (inv.resolve_left (by omega))
  · vc
    rcases inv with ⟨-, z, h⟩ | ⟨-, z, j, a, b, h⟩ | ⟨-, h⟩
    · exact ⟨by omega, fun _ e a b c => absurd c (h e a b).1⟩
    · refine ⟨by omega, fun _ e a' b' c => ⟨j, a, ?_, .inr b⟩⟩
      have := h e a'
      have : e ≠ j := fun y => by subst y; omega
      omega
    · exact ⟨fun _ => h, by omega⟩
theorem c_headed.spec (p o n : Nat) (t : Vec) (hp : p ≤ t.size) (ht : t.size < 2 ^ 32) (ho : o + n ≤ 64) (hw : 10 ∉ (slice c_words.data o n).toList) :
    c_headed.Does O [p, o, n] [t] fun r _ => let w := (slice c_words.data o n).toList
      (r ≠ 0 → ∃ l, (10 ∉ w ++ l ∧ 0 ∉ w ++ l) ∧ t.toList.drop p = w ++ l ++ 10 :: t.toList.drop r ∧ r = p + (w ++ l).length + 1 ∧ r ≤ t.size) ∧
      (r = 0 → ∀ l rest, 10 ∉ w ++ l ∧ 0 ∉ w ++ l → t.toList.drop p ≠ w ++ l ++ 10 :: rest) := by
  generalize hW : (slice c_words.data o n).toList = w at hw
  vc_start; vc
  · rw [hW, ← drop_toList] at h_c_starts
    have s := bit_eq_one.1 (h_c_starts.symm.trans hc)
    obtain ⟨n1, n2⟩ := h_c_next
    refine ⟨fun z => ?_, fun z l rest y e => ?_⟩
    · obtain ⟨a, b, c, d⟩ := n1 z
      have e : t.toList.drop p = (slice t p (r - 1 - p)).toList ++ 10 :: t.toList.drop r := by
        rw [drop_toList, drop_toList, show t.size - p = r - 1 - p + (t.size - r + 1) by omega, toList_slice_add, slice_cons (by omega),
          show p + (r - 1 - p) = r - 1 by omega, c, show r - 1 + 1 = r by omega]
      have f : 10 ∉ (slice t p (r - 1 - p)).toList ∧ 0 ∉ (slice t p (r - 1 - p)).toList := by
        rw [toList_slice_map (by omega)]
        simp only [List.mem_map, List.mem_range, not_exists, not_and]
        exact ⟨fun j hj => (d _ (by omega) (by omega)).1, fun j hj => (d _ (by omega) (by omega)).2⟩
      have g : (slice t p (r - 1 - p)).toList.length = r - 1 - p := by rw [length_toList', size_slice (by omega)]
      generalize (slice t p (r - 1 - p)).toList = L at e f g
      obtain ⟨l, rfl⟩ : w <+: L := by
        rw [e] at s
        rcases List.prefix_or_prefix_of_prefix s (List.prefix_append L _) with y | ⟨u, rfl⟩
        · exact y
        · cases u with
          | nil => simp
          | cons x u =>
            obtain ⟨v, s⟩ := s
            rw [List.append_assoc, List.append_right_inj, List.cons_append, List.cons.injEq] at s
            exact absurd (by simp [s.1]) hw
      exact ⟨l, f, e, by omega, b⟩
    · have g := congrArg List.length e
      have q : ∀ j, rd t (p + j) = (w ++ l ++ 10 :: rest).getD j 0 := fun j => by rw [← e, ← getD_toList]; simp [List.getD_eq_getElem?_getD]
      rw [List.length_drop, length_toList', List.length_append, List.length_cons] at g
      obtain ⟨k, a, b, c⟩ := n2 z (p + (w ++ l).length) (by omega) (by omega) (by rw [q]; simp [List.getD_eq_getElem?_getD])
      obtain ⟨j, rfl⟩ : ∃ j, k = p + j := ⟨k - p, by omega⟩
      rw [q, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega), Option.getD_some] at c
      exact c.elim (fun c => y.1 (c ▸ List.getElem_mem _)) fun c => y.2 (c ▸ List.getElem_mem _)
  · rw [hW, ← drop_toList] at h_c_starts
    exact ⟨fun z => absurd rfl z, fun _ l rest _ e => hc (h_c_starts.trans (bit_pos (by rw [e, List.append_assoc]; exact List.prefix_append ..)))⟩
theorem c_named.spec (d : Nat) (t : Vec) (ht : t.size < 2 ^ 32) (hd : d < 2 ^ 64) (bt : Bnd t 256) : c_named.Does O [d] [t] fun r _ =>
    r ≤ t.size ∧ (r = 0 → named d t.toList = none) ∧ (r ≠ 0 → ∃ n, named d t.toList = some n ∧ t.toList.take r = n.fixed.flatMap (· ++ [10])) := by
  have w1 : (slice c_words.data 0 6).toList = str "owner " := by decide
  have w2 : (slice c_words.data 6 4).toList = str "use " := by decide
  have w3 : (slice c_words.data 10 7).toList = str "family " := by decide
  have w4 : (slice c_words.data 23 7).toList = str "number " := by decide
  have l1 : ∀ n : Naming, n.Ok → 10 ∉ str "owner " ++ n.owner ∧ 0 ∉ str "owner " ++ n.owner := fun n h => h.1 _ (by simp [Naming.fixed])
  have l2 : ∀ n : Naming, n.Ok → 10 ∉ str "use " ++ n.use ∧ 0 ∉ str "use " ++ n.use := fun n h => h.1 _ (by simp [Naming.fixed])
  have l3 : ∀ n : Naming, n.Ok → 10 ∉ str "family " ++ n.family ∧ 0 ∉ str "family " ++ n.family := fun n h => h.1 _ (by simp [Naming.fixed])
  vc_start
  vc_step 1
  vc_cut p ≤ t.size ∧ (p = 0 → named d t.toList = none) ∧ (p ≠ 0 → t.size < 32768 ∧ ∃ a, (10 ∉ str "owner " ++ a ∧ 0 ∉ str "owner " ++ a) ∧
    t.toList = str "owner " ++ a ++ 10 :: t.toList.drop p)
  · vc_split
    · vc_call (c_headed.spec O 0 0 6 t (by omega) ht (by decide) (by decide))
      vc
      rw [w1] at h_c_headed
      obtain ⟨h1, h2⟩ := h_c_headed
      refine ⟨?_, fun z => named_none fun n a _ e => h2 z _ _ (l1 n a) (e.symm.trans n.text_eq), fun z => ⟨hc, ?_⟩⟩
      · by_cases z : p = 0
        · omega
        · obtain ⟨_, _, _, _, _⟩ := h1 z; omega
      · obtain ⟨a, b, c, _⟩ := h1 z; exact ⟨a, b, c⟩
    · vc
      exact ⟨by omega, fun _ => named_none fun n a _ e => hc (by have := a.2; rwa [e, length_toList'] at this), fun z => absurd rfl z⟩
  vc_cut p ≤ t.size ∧ (p = 0 → named d t.toList = none) ∧ (p ≠ 0 → t.size < 32768 ∧ ∃ a b, (10 ∉ str "owner " ++ a ∧ 0 ∉ str "owner " ++ a) ∧
    (10 ∉ str "use " ++ b ∧ 0 ∉ str "use " ++ b) ∧ t.toList = str "owner " ++ a ++ 10 :: (str "use " ++ b ++ 10 :: t.toList.drop p))
  · vc_split
    · obtain ⟨s, a, a1, a2⟩ := hcut.2.2 hc
      vc_call (c_headed.spec O p 6 4 t hcut.1 ht (by decide) (by decide))
      vc
      rw [w2] at h_c_headed
      obtain ⟨h1, h2⟩ := h_c_headed
      refine ⟨?_, fun z => named_none fun n k _ e => h2 z _ _ (l2 n k) (line_inj a1.1 (l1 n k).1 (a2.symm.trans (e.symm.trans n.text_eq))).2, fun z => ⟨s, ?_⟩⟩
      · by_cases z : p = 0
        · omega
        · obtain ⟨_, _, _, _, _⟩ := h1 z; omega
      · obtain ⟨b, b1, b2, _⟩ := h1 z; exact ⟨a, b, a1, b1, b2 ▸ a2⟩
    · vc
      exact ⟨hcut.1, hcut.2.1, fun z => absurd z hc⟩
  vc_cut p ≤ t.size ∧ (p = 0 → named d t.toList = none) ∧ (p ≠ 0 → t.size < 32768 ∧ ∃ a b c, (10 ∉ str "owner " ++ a ∧ 0 ∉ str "owner " ++ a) ∧
    (10 ∉ str "use " ++ b ∧ 0 ∉ str "use " ++ b) ∧ (10 ∉ str "family " ++ c ∧ 0 ∉ str "family " ++ c) ∧
    t.toList = str "owner " ++ a ++ 10 :: (str "use " ++ b ++ 10 :: (str "family " ++ c ++ 10 :: t.toList.drop p)))
  · vc_split
    · obtain ⟨s, a, b, a1, b1, a2⟩ := hcut.2.2 hc
      vc_call (c_headed.spec O p 10 7 t hcut.1 ht (by decide) (by decide))
      vc
      rw [w3] at h_c_headed
      obtain ⟨h1, h2⟩ := h_c_headed
      refine ⟨?_, fun z => named_none fun n k _ e => h2 z _ _ (l3 n k)
        (line_inj b1.1 (l2 n k).1 (line_inj a1.1 (l1 n k).1 (a2.symm.trans (e.symm.trans n.text_eq))).2).2, fun z => ⟨s, ?_⟩⟩
      · by_cases z : p = 0
        · omega
        · obtain ⟨_, _, _, _, _⟩ := h1 z; omega
      · obtain ⟨c, c1, c2, _⟩ := h1 z; exact ⟨a, b, c, a1, b1, c1, c2 ▸ a2⟩
    · vc
      exact ⟨hcut.1, hcut.2.1, fun z => absurd z hc⟩
  vc_split
  · obtain ⟨s, a, b, c, a1, b1, c1, e⟩ := hcut.2.2 hc
    have no : ¬ str "number " ++ dec d ++ [10] <+: t.toList.drop p → named d t.toList = none := fun y => named_none fun n k m q => y (by
      rw [(line_inj c1.1 (l3 n k).1 (line_inj b1.1 (l2 n k).1 (line_inj a1.1 (l1 n k).1 (e.symm.trans (q.symm.trans n.text_eq))).2).2).2, m]
      exact ⟨n.rest, by simp⟩)
    vc_step 3
    obtain ⟨d1, d2, d3, -, d5, d6⟩ := h_c_dec
    have k : (slice (wr (splice (splice (zeros 28) 0 (slice c_words.data 23 (zeros 7).size)) 7 a') (7 + l) 10) 0 (l + 8)).toList = str "number " ++ dec d ++ [10] := by
      rw [← take_toList, show l + 8 = 7 + l + 1 by omega, take_wr_succ (by simp; omega), take_splice (by simp; omega) (by omega), d5, List.take_left' d1.symm,
        take_toList, slice_splice_same sz_a'_0 (by simp), size_zeros, w4]
    have n8 : (str "number " ++ dec d ++ [10]).length = l + 8 := by rw [← k, length_toList', size_slice (by simp; omega)]
    have q : slice t p (l + 8) = slice (wr (splice (splice (zeros 28) 0 (slice c_words.data 23 (zeros 7).size)) 7 a') (7 + l) 10) 0 (l + 8) ↔
        str "number " ++ dec d ++ [10] <+: t.toList.drop p := by
      rw [vec_eq, k, toList_slice, List.prefix_iff_eq_take, n8]; exact eq_comm
    vc
    · exact ⟨by omega, fun _ => no fun y => bit_eq_zero.1 (h_c_same.symm.trans hc) (q.2 y), fun z => absurd rfl z⟩
    · obtain ⟨rest, y⟩ := q.1 (Classical.not_not.1 fun y => hc (h_c_same.trans (bit_neg y)))
      have x : (Naming.mk a b c d rest).text = t.toList := by rw [Naming.text_eq, e, ← y]; simp
      refine ⟨hcut.1, hcut.2.1, fun _ => ⟨⟨a, b, c, d, rest⟩, named_iff.2 ⟨⟨?_, by rw [x, length_toList']; exact s⟩, rfl, x⟩, ?_⟩⟩
      · simp only [Naming.fixed, List.forall_mem_cons]; exact ⟨a1, b1, c1, nofun⟩
      · refine List.append_cancel_right (bs := t.toList.drop p) ?_
        rw [List.take_append_drop]
        exact e.trans (by simp [Naming.fixed])
    · refine ⟨by omega, fun _ => no fun y => hc ?_, fun z => absurd rfl z⟩
      have := y.length_le
      rw [n8, List.length_drop, length_toList'] at this; omega
  · vc
    exact ⟨hcut.1, hcut.2.1, fun z => absurd z hc⟩
end Threshold.CCode
