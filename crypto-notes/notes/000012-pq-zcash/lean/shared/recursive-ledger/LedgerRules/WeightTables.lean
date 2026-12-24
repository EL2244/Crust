import LedgerRules.WeightTerms
/-! The sorting functions and the table of factored sums are those of omG. -/
set_option Elab.async false
set_option maxRecDepth 100000
namespace CompiledCircuits.WeightIdentity
open HiddenChild (srt)
def cp {α : Type} [LinearOrder α] (a b : α) : Ordering := cmp a b
section
variable {α : Type} [LinearOrder α]
theorem cp_lt {a b : α} (h : a < b) : cp a b = .lt := (cmp_eq_lt_iff ..).2 h
theorem cp_gt {a b : α} (h : b < a) : cp a b = .gt := (cmp_eq_gt_iff ..).2 h
theorem cp_eq (a : α) : cp a a = .eq := cmp_self_eq_eq a
variable {c : α → α → Ordering} (hc : ∀ a b, c a b = cp a b)
include hc
theorem ins_ok (a : α) : ∀ l : List α, l.Pairwise (· < ·) → (ins c a l).Pairwise (· < ·) ∧ ∀ x, x ∈ ins c a l ↔ x = a ∨ x ∈ l
  | [], _ => by simp [ins]
  | b :: t, p => by
    have ⟨q, m⟩ := ins_ok a t p.of_cons
    have e : ins c a (b :: t) = Ordering.rec (a :: b :: t) (b :: t) (b :: ins c a t) (c a b) := rfl
    rw [e, hc]; rw [List.pairwise_cons] at p
    rcases lt_trichotomy a b with u | rfl | u
    · rw [cp_lt u]
      exact ⟨.cons (List.forall_mem_cons.2 ⟨u, fun x y => u.trans (p.1 x y)⟩) (.cons p.1 p.2), by simp⟩
    · rw [cp_eq _]; exact ⟨.cons p.1 p.2, by simp⟩
    · rw [cp_gt u]
      exact ⟨.cons (fun x y => ((m x).1 y).elim (· ▸ u) (p.1 x)) q, fun x => by simp only [List.mem_cons, m]; tauto⟩
theorem srtK_ok : ∀ l : List α, (srtK c l).Pairwise (· < ·) ∧ ∀ x, x ∈ srtK c l ↔ x ∈ l
  | [] => ⟨.nil, fun _ => .rfl⟩
  | a :: l => have ⟨p, m⟩ := srtK_ok l; have ⟨q, n⟩ := ins_ok hc a _ p; ⟨q, fun x => (n x).trans (by rw [m, List.mem_cons])⟩
omit hc in
theorem loop_ok {r : α → α → Bool} (hr : ∀ a b, r a b = true ↔ a = b) : ∀ (l : List α) a acc, (a :: l).Pairwise (· ≤ ·) → (a :: acc).Pairwise (· > ·) →
    (List.eraseRepsBy.loop r a l acc).Pairwise (· < ·) ∧ ∀ x, x ∈ List.eraseRepsBy.loop r a l acc ↔ x ∈ a :: l ∨ x ∈ acc
  | [], a, acc, _, q => ⟨List.pairwise_reverse.2 q, by simp [List.eraseRepsBy.loop, or_comm]⟩
  | b :: l, a, acc, p, q => by
    rw [List.eraseRepsBy.loop]; rw [List.pairwise_cons] at p
    cases e : r a b
    · have u : a < b := lt_of_le_of_ne (p.1 b (.head _)) fun z => by rw [(hr a b).2 z] at e; cases e
      have ⟨x, y⟩ := loop_ok hr l b (a :: acc) p.2 (.cons (List.forall_mem_cons.2 ⟨u, fun z m => lt_trans ((List.pairwise_cons.1 q).1 z m) u⟩) q)
      exact ⟨x, fun z => (y z).trans (by simp only [List.mem_cons]; tauto)⟩
    · obtain rfl := (hr a b).1 e
      have ⟨x, y⟩ := loop_ok hr l a acc p.2 q
      exact ⟨x, fun z => (y z).trans (by simp only [List.mem_cons]; tauto)⟩
theorem srtK_eq {le r : α → α → Bool} (hl : ∀ a b, le a b = true ↔ a ≤ b) (hr : ∀ a b, r a b = true ↔ a = b) (l : List α) : (l.mergeSort le).eraseRepsBy r = srtK c l := by
  have s : (l.mergeSort le).Pairwise (· ≤ ·) := (List.pairwise_mergeSort (le := le) (fun a b d p q => (hl a d).2 (((hl a b).1 p).trans ((hl b d).1 q))) (fun a b => by simpa [hl] using le_total a b) l).imp fun {a b} => (hl a b).1
  have m := fun x => (List.mergeSort_perm l le).mem_iff (a := x)
  have k := srtK_ok hc l
  generalize l.mergeSort le = u at s m
  have : (u.eraseRepsBy r).Pairwise (· < ·) ∧ ∀ x, x ∈ u.eraseRepsBy r ↔ x ∈ u := by
    cases u with
    | nil => exact ⟨.nil, fun _ => .rfl⟩
    | cons a u => have := loop_ok hr u a [] s (List.pairwise_singleton ..); exact ⟨this.1, fun x => (this.2 x).trans (by simp)⟩
  exact List.Perm.eq_of_pairwise (fun a b _ _ p q => absurd p q.not_gt) this.1 k.1 ((List.perm_ext_iff_of_nodup (this.1.imp ne_of_lt) (k.1.imp ne_of_lt)).2 fun x => by rw [this.2, m, k.2])
omit hc in
/-- the lexicographic comparison, entry by entry -/
theorem cmp_cons (x y : α) (a b : List α) : cp (x :: a) (y :: b) = (cp x y).then (cp a b) := by
  rcases lt_trichotomy x y with u | rfl | u
  · rw [cp_lt u, cp_lt (List.cons_lt_cons_iff.2 (.inl u))]; rfl
  · rw [cp_eq _]
    rcases lt_trichotomy a b with v | rfl | v
    · rw [cp_lt v, cp_lt (List.cons_lt_cons_iff.2 (.inr ⟨rfl, v⟩))]; rfl
    · rw [cp_eq, cp_eq]; rfl
    · rw [cp_gt v, cp_gt (List.cons_lt_cons_iff.2 (.inr ⟨rfl, v⟩))]; rfl
  · rw [cp_gt u, cp_gt (List.cons_lt_cons_iff.2 (.inl u))]; rfl
end
theorem cmpL_eq : ∀ a b, cmpL a b = cp a b
  | [], [] => (cp_eq _).symm
  | [], _ :: _ => (cp_lt (List.nil_lt_cons ..)).symm
  | _ :: _, [] => (cp_gt (List.nil_lt_cons ..)).symm
  | x :: a, y :: b => by
    rw [cmp_cons, ← cmpL_eq a b]; show cond (Nat.beq x y) (cmpL a b) (cond (Nat.ble x y) .lt .gt) = _
    rcases lt_trichotomy x y with u | rfl | u
    · rw [cp_lt u, Bool.eq_false_iff.2 fun z => u.ne (Nat.eq_of_beq_eq_true z), Nat.ble_eq.mpr u.le]; rfl
    · rw [cp_eq _, Nat.beq_refl]; rfl
    · rw [cp_gt u, Bool.eq_false_iff.2 fun z => u.ne' (Nat.eq_of_beq_eq_true z), Bool.eq_false_iff.2 fun z => u.not_ge (Nat.ble_eq.mp z)]; rfl
theorem cmpLL_eq : ∀ a b, cmpLL a b = cp a b
  | [], [] => (cp_eq _).symm
  | [], _ :: _ => (cp_lt (List.nil_lt_cons ..)).symm
  | _ :: _, [] => (cp_gt (List.nil_lt_cons ..)).symm
  | x :: a, y :: b => by
    rw [cmp_cons, ← cmpLL_eq a b, ← cmpL_eq]; show Ordering.rec (motive := fun _ => Ordering) .lt (cmpLL a b) .gt (cmpL x y) = _; cases cmpL x y <;> rfl
theorem srt1 : (srt : List (List ℕ) → _) = srtK cmpL := funext (srtK_eq cmpL_eq (by simp) (by simp))
theorem srt2 : (srt : List (List (List ℕ)) → _) = srtK cmpLL := funext (srtK_eq cmpLL_eq (by simp) (by simp))
/-- entries a, …, a + n − 1 of the table are what prts gives -/
def Part (a n : ℕ) : Prop := ((tbl.drop a).take n).map (fun x => prtK (srtK cmpL) (srtK cmpLL) Tm.v 20 (srtK cmpL x.1)) = ((tbl.drop a).take n).map (·.2)
/-- closes a = b by reflexivity, leaving the evaluation to the kernel -/
local elab "kernel_rfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (_, a, _) := (← Lean.Meta.whnfD (← Lean.instantiateMVars (← g.getType))).eq? | failure
  g.assign (← Lean.Meta.mkEqRefl a)
theorem p0 : Part 0 32 := by kernel_rfl
theorem p1 : Part 32 17 := by kernel_rfl
theorem p2 : Part 49 1 := by kernel_rfl
theorem p3 : Part 50 1000 := by kernel_rfl
theorem tbl_ok : ∀ x ∈ tbl, OmTransport.prts Tm.v 20 (srt x.1) = x.2 := fun x m => by
  have l : tbl = (tbl.drop 0).take 32 ++ ((tbl.drop 32).take 17 ++ ((tbl.drop 49).take 1 ++ (tbl.drop 50).take 1000)) := by kernel_rfl
  rw [prts_eq, srt1, srt2]; rw [l] at m; simp only [List.mem_append] at m
  rcases m with m | m | m | m
  exacts [List.map_inj_left.1 p0 x m, List.map_inj_left.1 p1 x m, List.map_inj_left.1 p2 x m, List.map_inj_left.1 p3 x m]
end CompiledCircuits.WeightIdentity
