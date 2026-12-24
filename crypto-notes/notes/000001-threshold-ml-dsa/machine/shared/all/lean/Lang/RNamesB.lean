import Lang.RNamesA
/-! Statements. -/
namespace Threshold.Lang.Rust
variable {h : Head} {T : List Table} {C : List Proc}

def word (c : Char) : Bool := c.isAlphanum || c == '_'
theorem unref_word {l : List Char} (w : l.all word = true) : unref l = l ∧ unref ('&' :: l) = l := by
  constructor
  · unfold unref; split
    · exact absurd w (by simp [word])
    · exact absurd w (by simp [word])
    · rfl
  · unfold unref; split
    · next e => cases e; exact absurd w (by simp [word])
    · next e => cases e; rfl
    · next n => exact absurd rfl (n _)
theorem span_ids (hw : ∀ a, a < (h.params ++ h.locals).length → (name (h.arr a).name).toList.all word = true) (top : Bool) (wr : List Nat)
    (out : Bool) (sz : Option Nat) {y : Slice} (i : inY h.vars.length (h.params ++ h.locals).length y = true)
    (t : ∀ t ∈ y.off.tables ++ y.len.tables, t ∈ T) : All h T C (span h top wr out sz y).ids := by
  simp only [inY, Bool.and_eq_true] at i
  have a := Nat.blt_eq.mp i.1.1
  have e : String.ofList (unref (span h top wr out sz y).ref.toList) = name (h.arr y.a).name := by
    have u := unref_word (hw _ a)
    unfold span; dsimp only; rw [String.toList_append]
    split
    · rw [show "".toList = [] from rfl, List.nil_append, u.1, String.ofList_toList]
    · split
      · rw [show "&mut ".toList = ['&', 'm', 'u', 't', ' '] from rfl]; exact String.ofList_toList
      · rw [show "&".toList = ['&'] from rfl, List.singleton_append, u.2, String.ofList_toList]
  rw [List.forall_mem_append] at t
  rw [Span.ids, e]
  exact all_append.2 ⟨all_cons.2 ⟨.arr a, toR_ids _ _ _ i.1.2 t.1⟩, toR_ids _ _ _ i.2 t.2⟩
theorem all_flat {α : Type} {l : List α} {f : α → Ids} (k : ∀ x ∈ l, All h T C (f x)) : All h T C (l.flatMap f) :=
  fun u hu => have ⟨x, hx, m⟩ := List.mem_flatMap.1 hu; k x hx u m
theorem idsAll_eq (l : List E) : E.idsAll l = l.flatMap (·.ids) := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [E.idsAll, ih, List.flatMap_cons]

theorem toS_ids (hw : ∀ a, a < (h.params ++ h.locals).length → (name (h.arr a).name).toList.all word = true) (top : Bool) (muts : List Nat) :
    ∀ (c : Stmt) (sc : List Nat), inS h.vars.length (h.params ++ h.locals).length c = true → (∀ t ∈ c.exprs.flatMap (·.tables), t ∈ T) →
      (∀ q ∈ c.direct, q ∈ C) → All h T C (toS h top muts sc c).1.ids := by
  intro c
  have sp := fun wr out sz y i t => span_ids (T := T) (C := C) hw top wr out sz (y := y) i t
  induction c with
  | skip | stop => intros; exact All.nil
  | seq a b iha ihb =>
    intro sc i t d; simp only [inS, Bool.and_eq_true] at i
    simp only [Stmt.exprs, Stmt.direct, List.flatMap_append, List.forall_mem_append] at t d
    exact all_append.2 ⟨iha _ i.1 t.1 d.1, ihb _ i.2 t.2 d.2⟩
  | set x e =>
    intro sc i t _; simp only [inS, Bool.and_eq_true] at i; simp only [Stmt.exprs, List.flatMap_cons, List.forall_mem_append] at t
    exact all_cons.2 ⟨.var (Nat.blt_eq.mp i.1), update_ids _ _ i.2 t.1⟩
  | reveal x e =>
    intro sc i t _; simp only [inS, Bool.and_eq_true] at i; simp only [Stmt.exprs, List.flatMap_cons, List.forall_mem_append] at t
    exact all_cons.2 ⟨.var (Nat.blt_eq.mp i.1), toR_ids _ _ _ i.2 t.1⟩
  | put a j e =>
    intro sc i t _; simp only [inS, Bool.and_eq_true] at i; simp only [Stmt.exprs, List.flatMap_cons, List.forall_mem_append] at t
    refine all_append.2 ⟨all_cons.2 ⟨.arr (Nat.blt_eq.mp i.1.1), ?_⟩, update_ids _ _ i.2 t.2.1⟩
    rw [index_ids]; exact toR_ids _ _ _ i.1.2 t.1
  | ite c a b iha ihb =>
    intro sc i t d; simp only [inS, Bool.and_eq_true] at i
    simp only [Stmt.exprs, Stmt.direct, List.flatMap_append, List.flatMap_cons, List.forall_mem_append] at t d
    exact all_append.2 ⟨all_append.2 ⟨cond_ids i.1.1 t.1.1, iha _ i.1.2 t.1.2 d.1⟩, ihb _ i.2 t.2 d.2⟩
  | «for» x lo hi b ih =>
    intro sc i t d; simp only [inS, Bool.and_eq_true] at i; simp only [Stmt.exprs, List.flatMap_cons, List.forall_mem_append] at t
    exact all_append.2 ⟨all_append.2 ⟨all_cons.2 ⟨.var (Nat.blt_eq.mp i.1.1.1), toR_ids _ _ _ i.1.1.2 t.1⟩, toR_ids _ _ _ i.1.2 t.2.1⟩,
      ih _ i.2 t.2.2 d⟩
  | call g body res x args arrs _ =>
    intro sc i t d; simp only [inS, Bool.and_eq_true, List.all_eq_true] at i
    simp only [Stmt.exprs, List.flatMap_append, List.forall_mem_append] at t
    refine all_append.2 ⟨all_append.2 ⟨all_cons.2 ⟨.fn (q := ⟨g, body, res⟩) (d _ List.mem_cons_self), ?_⟩, ?_⟩, all_flat fun y hy => ?_⟩
    · cases x with
      | none => exact All.nil
      | some x => exact all_cons.2 ⟨.var (Nat.blt_eq.mp i.1.1), All.nil⟩
    · rw [idsAll_eq]; refine all_flat fun e he => ?_
      obtain ⟨⟨e, v⟩, m, rfl⟩ := List.mem_map.1 he
      have m := (List.of_mem_zip m).1
      exact toR_ids _ _ _ (i.1.2 e m) fun u hu => t.1 u (List.mem_flatMap.2 ⟨e, m, hu⟩)
    · obtain ⟨⟨y, p⟩, m, rfl⟩ := List.mem_map.1 hy
      have m := (List.of_mem_zip m).1
      refine sp _ _ _ y (i.2 y m) fun u hu => t.2 u ?_
      rcases List.mem_append.1 hu with hu | hu
      · exact List.mem_flatMap.2 ⟨y.off, List.mem_flatMap.2 ⟨y, m, by simp⟩, hu⟩
      · exact List.mem_flatMap.2 ⟨y.len, List.mem_flatMap.2 ⟨y, m, by simp⟩, hu⟩
  | xof d y ys =>
    intro sc i t _; simp only [inS, Bool.and_eq_true, List.all_eq_true] at i
    have k : ∀ z ∈ y :: ys, ∀ u ∈ z.off.tables ++ z.len.tables, u ∈ T := fun z m u hu => t u (by
      rcases List.mem_append.1 hu with hu | hu
      · exact List.mem_flatMap.2 ⟨z.off, List.mem_flatMap.2 ⟨z, m, by simp⟩, hu⟩
      · exact List.mem_flatMap.2 ⟨z.len, List.mem_flatMap.2 ⟨z, m, by simp⟩, hu⟩)
    refine all_append.2 ⟨sp _ _ _ y i.1 (k y List.mem_cons_self), all_flat fun z hz => ?_⟩
    obtain ⟨z, m, rfl⟩ := List.mem_map.1 hz
    exact sp _ _ _ z (i.2 z m) (k z (List.mem_cons_of_mem _ m))
  | reveals y z | reply y z =>
    intro sc i t _; simp only [inS, Bool.and_eq_true] at i; simp only [Stmt.exprs, List.flatMap_cons, List.forall_mem_append] at t
    exact all_append.2 ⟨sp _ _ _ y i.1 (List.forall_mem_append.2 ⟨t.1, t.2.1⟩), sp _ _ _ z i.2 (List.forall_mem_append.2 ⟨t.2.2.1, t.2.2.2.1⟩)⟩
  | commit y z b =>
    intro sc i t _; simp only [inS, Bool.and_eq_true] at i; simp only [Stmt.exprs, List.flatMap_cons, List.forall_mem_append] at t
    have w : ∀ a, Nat.blt a (h.params ++ h.locals).length = true → ∀ wr out, All h T C (span h top wr out none (whole a)).ids :=
      fun a ha wr out => sp _ _ _ _ (by simp only [inY, whole, inE, ha, Bool.and_self]) nofun
    have ya := i.1.1; simp only [inY, Bool.and_eq_true] at ya
    refine all_append.2 ⟨?_, all_append.2 ⟨w _ ya.1.1 _ _, w _ i.2 _ _⟩⟩
    split
    · exact All.nil
    · exact all_append.2 ⟨sp _ _ _ y i.1.1 (List.forall_mem_append.2 ⟨t.1, t.2.1⟩), sp _ _ _ z i.1.2 (List.forall_mem_append.2 ⟨t.2.2.1, t.2.2.2.1⟩)⟩
end Threshold.Lang.Rust
