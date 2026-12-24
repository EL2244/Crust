import Refine.Mqom.Proof.Blocks
/-! Pairs of blocks -/
namespace Refine.Mqom
open Faest hiding Params
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom
variable {P : Params} {p : params.Params} {D : K → K → K}

@[simp] theorem deref_val {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
theorem usize_big : 4294967295 ≤ Usize.max := by have := Usize.bounds_eq; scalar_tac
theorem tab_succ {α : Type} (n : Nat) (g : Nat → α) : tab (n + 1) g = tab n g ++ [g n] := by
  simp [tab, List.range_succ]
@[simp] theorem length_tab {α : Type} (n : Nat) (g : Nat → α) : (tab n g).length = n := by simp [tab]
@[simp] theorem tab_zero {α : Type} (g : Nat → α) : tab 0 g = [] := rfl
theorem toList_eq_tab {α : Type} {n : Nat} (v : Vector α n) (a : α) : v.toList = tab n (v.getD · a) :=
  List.ext_getElem (by simp) fun i h _ => by simp [tab, Vector.getD, show i < n by simpa using h]
theorem pair_make (a b : K) (h) : pair (Array.make 2#usize [a, b] h) = (a, b) := by simp [pair, Array.make]
theorem pair_eq (a : Std.Array K 2#usize) : pair a = (a.val[0]'(by simp), a.val[1]'(by simp)) := by simp [pair]
theorem hidden_eq : params.HIDDEN = 2#usize := by simp [params.HIDDEN]

theorem blockAt_flatMap (m : List K) (rest : Bits) {i : Nat} (hi : i < m.length) :
    blockAt (m.flatMap (toBits ·.val) ++ rest) i = m.getD i 0 := by
  induction m generalizing i with
  | nil => simp at hi
  | cons a m ih =>
    cases i with
    | zero => simp [blockAt, TfCore.ofBits_toBits]
    | succ i =>
      have : (toBits a.val).length = 128 := by simp [toBits]
      have := ih (i := i) (by simpa using hi)
      simp only [blockAt, List.flatMap_cons, List.append_assoc, List.getD_cons_succ] at this ⊢
      rw [← this, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' ‹_›]

theorem tab_blockAt (m : List K) (rest : Bits) : tab m.length (blockAt (m.flatMap (toBits ·.val) ++ rest)) = m :=
  List.ext_getElem (by simp) fun i h h' => by simp [tab, blockAt_flatMap m rest h', h']

def unpair (l : List (K × K)) : List K := l.flatMap fun a => [a.1, a.2]
theorem length_unpair (l) : (unpair l).length = 2 * l.length := by induction l <;> simp_all [unpair]; omega
theorem bits_unpair (l) : l.flatMap pairBits = (unpair l).flatMap (toBits ·.val) := by
  induction l <;> simp_all [unpair, pairBits]
theorem tab_unpair (l : List (K × K)) (rest : List K) :
    (tab l.length fun i => ((unpair l ++ rest).getD (2 * i) 0, (unpair l ++ rest).getD (2 * i + 1) 0)) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    conv => rhs; rw [← ih]
    simp [tab, List.range_succ_eq_map, unpair, Nat.mul_succ, Function.comp_def]

theorem flatMap_slice {α β : Type} (g : α → List β) {k : Nat} (l : List α) (h : ∀ a ∈ l, (g a).length = k) {e : Nat}
    (he : e < l.length) : ((l.flatMap g).drop (k * e)).take k = g l[e] := by
  induction l generalizing e with
  | nil => simp at he
  | cons a l ih =>
    have ha := h a (by simp)
    cases e with
    | zero => simp [List.take_left' ha]
    | succ e =>
      rw [List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' ha]
      exact ih (fun b hb => h b (by simp [hb])) (by simpa using he)

theorem length_flatMap' {α β : Type} (g : α → List β) {k : Nat} (l : List α) (h : ∀ a ∈ l, (g a).length = k) :
    (l.flatMap g).length = k * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h a (by simp), ih fun b hb => h b (by simp [hb]), Nat.mul_succ, Nat.add_comm, -List.length_flatMap]

theorem length_pairBits (l : List (K × K)) : (l.flatMap pairBits).length = 256 * l.length :=
  length_flatMap' _ _ fun _ _ => by simp [pairBits, toBits]

theorem pair_injective {a b : Std.Array K 2#usize} (h : pair a = pair b) : a = b := by
  rw [pair_eq, pair_eq, Prod.mk.injEq] at h
  refine Std.Array.ext _ _ (List.ext_getElem (by simp) fun i hi _ => ?_)
  match i, hi with
  | 0, _ => exact h.1
  | 1, _ => exact h.2
  | n + 2, hi => simp at hi

theorem pairs_spec (b : Slice K) (n : Usize) (h : 2 * n.val ≤ b.val.length) : presignature.pairs b n ⦃ r =>
    r.val.map pair = tab n.val fun i => (b.val.getD (2 * i) 0, b.val.getD (2 * i + 1) 0) ⦄ := by
  unfold presignature.pairs presignature.pairs_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec (Std.Array K 2#usize)) =>
    r.val.map pair = tab k fun i => (b.val.getD (2 * i) 0, b.val.getD (2 * i + 1) 0)) _ _ _ _ (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro i it it' r hi e hr
    have hl : r.val.length = i.val := by simpa using congrArg List.length hr
    simp only [presignature.pairs_loop.body, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, ?_⟩
    have h1 : 2 * i.val + 1 < b.val.length := by omega
    have h0 : 2 * i.val < b.val.length := by omega
    simp [*, tab_succ, pair_make]
  · intro it it' r e hr
    simp [presignature.pairs_loop.body, e, hr]

theorem sum_spec (l : Slice (Std.Array K 2#usize)) : presignature.sum l ⦃ r =>
    pair r = (((l.val.map pair).map (·.1)).sum, ((l.val.map pair).map (·.2)).sum) ⦄ := by
  unfold presignature.sum presignature.sum_loop
  step*
  refine index_loop _ (fun k (r : Std.Array K 2#usize) => pair r =
    ((((l.val.take k).map pair).map (·.1)).sum, (((l.val.take k).map pair).map (·.2)).sum)) _ _ _ _ (by simp)
    (by simp [pair, g_post]) ?_ ?_
  · intro i it it' r hi e hr
    simp only [presignature.sum_loop.body, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, ?_⟩
    have hi' : i.val < l.val.length := by simpa using hi
    rw [pair_eq, Prod.mk.injEq] at hr
    simp only [pair_make, List.take_succ_eq_append_getElem hi', List.map_append, List.sum_append, ← hr.1, ← hr.2]
    simp [*, pair_eq, GF.add_zero]
  · intro it it' r e hr
    simp [presignature.sum_loop.body, e, hr]

/-- `α₀` and `α₁` of each line. -/
def answersOf (lines : Vector (Line P) P.tau) : List K := lines.toList.flatMap fun l => [l.α₀, l.α₁]

theorem split_lines (pk salt) (lines : Vector (Line P) P.tau) : answersOf lines =
    ((assemble pk salt lines).1.alphas.toList.flatMap fun a => [a.1, a.2]) ++ (assemble pk salt lines).2.toList := by
  have h2 := two_le_tau (P := P)
  have : lines.toList.map (fun l => (l.α₀, l.α₁)) = tab (P.tau - 2 + 1 + 1) (answer lines) :=
    List.ext_getElem (by simp; omega) fun i h _ => by simp [tab, answer_of_lt lines (show i < P.tau by simpa using h)]
  have h : answersOf lines = (lines.toList.map fun l => (l.α₀, l.α₁)).flatMap fun a => [a.1, a.2] := by
    simp [answersOf, List.flatMap_map]
  have h' : (Vector.ofFn fun e : Fin (P.tau - 2) => answer lines e).toList = tab (P.tau - 2) (answer lines) :=
    List.ext_getElem (by simp) fun i _ _ => by simp [tab]
  rw [h, this, tab_succ, tab_succ, show P.tau - 2 + 1 = P.tau - 1 by omega]
  simp only [assemble, h']
  simp

theorem split_answers_spec (a : Slice K) (pk salt) {lines : Vector (Line P) P.tau} (h : a.val = answersOf lines) :
    keys.split_answers a ⦃ (s : Slice K) (hid : Std.Array K 4#usize) =>
      s.val = ((assemble pk salt lines).1.alphas.toList.flatMap fun a => [a.1, a.2]) ∧
      hid.val = (assemble pk salt lines).2.toList ⦄ := by
  rw [split_lines pk salt] at h
  generalize List.flatMap _ _ = A at h ⊢
  generalize (assemble pk salt lines).2 = B at h ⊢
  have hl : a.val.length = A.length + 4 := by simp [h]
  unfold keys.split_answers
  rw [hidden_eq]
  step*
  · have := congrArg List.length s_post
    simp at this; scalar_tac
  · have : «public».val = A.length := by scalar_tac
    have h1 : s1.val = B.toList := by simp [s1_post, this, h]
    simp [s3_post, this, h, List.slice, to_slice_mut_back_post, s2_post, Array.from_slice, h1]

end Refine.Mqom
