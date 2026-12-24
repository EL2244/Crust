import MoulinTables.Witness.Engine.When.Plan
import MoulinTables.Witness.Engine.Honest.MirrorBook

/-! # After the batch only the items with one name are in use -/
noncomputable section
namespace MoulinTables.Run.When
open Common Common.KeyOnly Finset Function Classical Wire Wire.Witness
open MoulinTables.Honest (only_bind only_map only_call only_mapM only_each leaves_bind leaves_all)
open Run.Honest (filled Soft pick_soft Later)
variable {p : Profile} {α : Type}

def Under (nm : Name) (y : Item) : Prop := y = .attempt nm ∨ y = .kit nm ∨ y = .coin nm
def UnderList (nm : Name) (l : Listing p) : Prop := l.coin = nm ∧ ∀ x ∈ l.positions, x.attempt = nm ∧ x.kit = nm
/-- An open list names `nm` alone, and its requests name at most 16 positions. -/
def UnderOpen (nm : Name) (o : Open p) : Prop := UnderList nm o.view.list ∧ (o.view.steps.map (·.2)).sum ≤ o.chals.length ∧
  (o.view.steps.map (·.2)).sum ≤ 16 ∧ o.view.list.positions.length ≤ 16
/-- Only preparers hold items or lists, and all have the name `nm`. -/
structure Narrowed (nm : Name) (k : Public) (B : Book p) : Prop where
  key : B.key = some k
  made : B.made = Set.univ
  marks : ∀ j y, B.mark j y ≠ none → j ∈ p.preparers ∧ Under nm y
  lists : ∀ j n o, B.lists j n = some o → j ∈ p.preparers ∧ UnderOpen nm o
variable {nm : Name} {k : Public} {B : Book p}
theorem filled_narrowed : Narrowed nm k (filled nm p k) := ⟨rfl, rfl, fun j y h => by
  simp only [filled] at h
  split_ifs at h with a b c
  exacts [⟨a, .inl b⟩, ⟨a, .inr c⟩, (h rfl).elim, (h rfl).elim], nofun⟩
namespace Narrowed
variable (h : Narrowed nm k B)
include h
theorem setMarks (j) {f : Item → Option Mark} (hf : ∀ y, f y ≠ none → j ∈ p.preparers ∧ Under nm y) : Narrowed nm k (B.setMarks j f) :=
  ⟨h.key, h.made, fun i y e => by
    by_cases z : i = j
    · subst z; exact hf y (by simpa [Book.setMarks] using e)
    · exact h.marks i y (by simpa [Book.setMarks, z] using e), h.lists⟩
theorem drop (j) {f : Name → Option (Open p)} (hf : ∀ n o, f n = some o → j ∈ p.preparers ∧ UnderOpen nm o) :
    Narrowed nm k { B with lists := update B.lists j f } :=
  ⟨h.key, h.made, h.marks, fun i n o e => by
    by_cases z : i = j
    · subst z; exact hf n o (by simpa using e)
    · exact h.lists i n o (by simpa [z] using e)⟩
theorem put (j n) {u : Option (Open p)} (hu : ∀ o, u = some o → j ∈ p.preparers ∧ UnderOpen nm o) :
    Narrowed nm k { B with lists := update B.lists j (update (B.lists j) n u) } := h.drop j fun m o e => by
  by_cases z : m = n
  · subst z; exact hu o (by simpa using e)
  · exact h.lists j m o (by simpa [z] using e)
theorem leave (j n keep) : Narrowed nm k (B.leave j n keep) :=
  (h.setMarks j (f := fun y => if B.In j n y then some (if keep y then .free else .spent) else B.mark j y) fun y e => by
    split_ifs at e with a b
    all_goals first | exact h.marks j y e | exact h.marks j y (by rcases a with a | a <;> simp [a])).put j n (u := none) nofun
theorem send (j n) {o : Open p} (hj : j ∈ p.preparers) (ho : UnderOpen nm o) : Narrowed nm k (B.send j n o) :=
  let a := h.put j n (u := some o) fun _ e => Option.some.inj e ▸ ⟨hj, ho⟩; ⟨a.key, a.made, a.marks, a.lists⟩
theorem note (n r) : Narrowed nm k (B.note n r) := ⟨h.key, h.made, h.marks, h.lists⟩
theorem listable {j} {l : Listing p} (a : B.mark j (.coin l.coin) = some .free) (b : ∀ y ∈ l.items, B.mark j y = some .free) :
    j ∈ p.preparers ∧ UnderList nm l := by
  have one (y) (e : B.mark j y = some .free) := h.marks j y (by simp [e])
  refine ⟨(one _ a).1, by simpa [Under] using (one _ a).2, fun x hx => ⟨?_, ?_⟩⟩
  · simpa [Under] using (one (.attempt x.attempt) (b _ (List.mem_flatMap.2 ⟨x, hx, by simp⟩))).2
  · simpa [Under] using (one (.kit x.kit) (b _ (List.mem_flatMap.2 ⟨x, hx, by simp⟩))).2
end Narrowed

/-- A list that is taken names `nm` alone. -/
def Taken (nm : Name) : (x : Call p) → x.Reply → Prop | .list j l, some _ => j ∈ p.preparers ∧ UnderList nm l | _, _ => True
/-- Code that keeps both. -/
def Keeps (nm : Name) (k : Public) (x : Call p) (c : Code p (x.Reply × Book p)) : Prop := Only Soft c ∧ Leaves (fun r => Narrowed nm k r.2 ∧ Taken nm x r.1) c
theorem Keeps.ite {x : Call p} {a b : Code p (x.Reply × Book p)} {c : Prop} [Decidable c] (ha : c → Keeps nm k x a) (hb : Keeps nm k x b) :
    Keeps nm k x (if c then a else b) := by
  split; exacts [ha ‹_›, hb]
theorem Keeps.bind {x : Call p} {c : Code p α} {f : α → Code p (x.Reply × Book p)} (hc : Only Soft c) (hf : ∀ y, Keeps nm k x (f y)) : Keeps nm k x (c >>= f) :=
  ⟨only_bind hc fun y => (hf y).1, (leaves_bind _ _).2 (leaves_all _ fun y => (hf y).2)⟩
theorem Keeps.ite' {x : Call p} {a b : Code p (x.Reply × Book p)} {c : Prop} [Decidable c] (ha : c → Keeps nm k x a) (hb : ¬ c → Keeps nm k x b) :
    Keeps nm k x (if c then a else b) := by
  split; exacts [ha ‹_›, hb ‹_›]
theorem Keeps.bind' {x : Call p} {c : Code p α} {f : α → Code p (x.Reply × Book p)} {P : α → Prop} (hc : Only Soft c) (hl : Leaves P c)
    (hf : ∀ y, P y → Keeps nm k x (f y)) : Keeps nm k x (c >>= f) := by
  induction c with
  | ret a => exact hf a hl
  | draw l g ih => exact ⟨fun b hb => (ih b (hc b hb) (hl b)).1, (leaves_bind (.draw l g) f).2 fun b => by
      have := hl b
      clear ih hc hl
      generalize g b = c at this
      induction c with
      | ret a => exact (hf a this).2
      | draw _ _ ih => exact fun b => ih b (this b)
      | ask _ _ ih => exact fun b => ih b (this b)⟩
  | ask z g ih => exact ⟨⟨hc.1, fun r => (ih r (hc.2 r) (hl r)).1⟩, fun r => (ih r (hc.2 r) (hl r)).2⟩
theorem leaves_length {ι β : Type} (f : ι → Code p β) (l : List ι) : Leaves (·.length = l.length) (l.mapM f) := by
  induction l with
  | nil => rw [List.mapM_nil]; rfl
  | cons a l ih =>
    rw [List.mapM_cons]
    refine (leaves_bind _ _).2 (leaves_all _ fun b => (leaves_bind _ _).2 ?_)
    generalize l.mapM f = c at ih
    induction c with
    | ret a => exact congrArg (· + 1) ih
    | draw _ _ i => exact fun b => i b (ih b)
    | ask _ _ i => exact fun b => i b (ih b)
theorem length_filterMap {β : Type} {l : List (Option β)} (h : none ∉ l) : (l.filterMap id).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | none => simp at h
    | some a => simp only [List.mem_cons, not_or] at h; exact congrArg (· + 1) (ih h.2)
theorem act_keeps (h : Narrowed nm k B) (C D : Finset p.Party) (Q : ℕ) {x : Call p} (hx : Later x) :
    Keeps nm k x (B.act C D Q k x) := by
  cases x <;> first | exact hx.elim | simp only [Book.act]
  · exact ⟨only_map _ (only_call trivial), fun _ => ⟨h, trivial⟩⟩
  · next j a w =>
    refine ⟨trivial, ?_, trivial⟩
    show Narrowed nm k (ite _ _ _)
    split_ifs with c
    · have := h.setMarks j (f := update (B.mark j) (.attempt a) (some .free)) fun y e => by
        by_cases z : y = .attempt a
        · subst z; exact h.marks j _ (by simp [c.1])
        · exact h.marks j y (by simpa [z] using e)
      exact ⟨this.key, this.made, this.marks, this.lists⟩
    · exact h
  · next j l =>
    refine .ite (fun c => ?_) ⟨trivial, h, trivial⟩
    have t := h.listable c.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.1
    have n := (h.setMarks j (f := fun y => if y = .coin l.coin then some .spent else if y ∈ l.items then some (.listed l.coin) else B.mark j y) fun y e => by
      split_ifs at e with a b
      exacts [h.marks j y (by simp [a, c.2.2.2.2.2.2.1]), h.marks j y (by simp [c.2.2.2.2.2.2.2.1 y b]), h.marks j y e]).send j l.coin
      (o := { view := { list := l } }) t.1 ⟨t.2, le_rfl, Nat.zero_le _, c.2.2.2.2.1⟩
    exact .ite (fun _ => ⟨only_map _ (only_call rfl), fun κ => ⟨⟨n.key, n.made, n.marks, n.lists⟩, t⟩⟩) ⟨trivial, n, t⟩
  · next j n toss reply more =>
    cases e : B.lists j n with
    | none => exact ⟨trivial, h, trivial⟩
    | some o =>
      obtain ⟨hj, ho⟩ := h.lists j n o e
      refine .ite (fun c => .bind' (only_mapM (pick_soft _ _ _) _) (leaves_length _ _) fun picks len =>
        .ite' (fun _ => ⟨trivial, h.leave .., trivial⟩) fun no => ?_) ⟨trivial, h, trivial⟩
      have cnt := (length_filterMap no).trans len
      rw [List.length_range'] at cnt
      have := ho.2.1; have := ho.2.2.2; have := c.2.1
      have m := (h.setMarks j (f := fun y => if ∃ x ∈ (o.view.list.positions.drop o.chals.length).take more, y = .kit x.kit then some (.masked n)
        else B.mark j y) fun y e => by
          split_ifs at e with a
          · obtain ⟨x, hx, rfl⟩ := a
            exact ⟨hj, .inr (.inl (congrArg _ (ho.1.2 x (List.mem_of_mem_drop (List.mem_of_mem_take hx))).2))⟩
          · exact h.marks j y e).send j n (o := ⟨⟨o.view.list, if o.view.steps = [] then toss else o.view.toss, o.view.steps ++ [(reply, more)]⟩,
            o.chals ++ picks.filterMap id, o.chals.length⟩) hj ⟨ho.1, by simp only [List.map_append, List.sum_append, List.length_append, cnt]; simp; omega,
            by simp only [List.map_append, List.sum_append]; simp; omega, ho.2.2.2⟩
      generalize Book.send _ _ _ _ = B' at m ⊢
      cases B'.records n with
      | none => exact ⟨trivial, m, trivial⟩
      | some r => exact .ite (fun _ => .bind (only_mapM (fun x : Position × MoulinCores.Chal =>
          show Only Soft (vault (.mask x.1.attempt x.1.kit x.2)) from only_call rfl) _) fun _ => ⟨trivial, m.note .., trivial⟩) ⟨trivial, m, trivial⟩
  · refine ⟨trivial, ?_, trivial⟩
    dsimp only
    split
    · split_ifs
      exacts [h.leave .., h]
    · exact h
  · exact ⟨trivial, h.leave .., trivial⟩
  · next j y =>
    refine ⟨trivial, ?_, trivial⟩
    dsimp only
    split
    · exact h.leave ..
    · exact h.leave ..
    · next e =>
      refine h.setMarks j fun z e' => ?_
      by_cases c : z = y
      · subst c; exact h.marks j _ (by simp [e])
      · exact h.marks j z (by simpa [c] using e')
    · exact h
  · next j =>
    exact ⟨trivial, (h.setMarks j (f := fun y => (B.mark j y).map fun _ => .spent) fun y e => h.marks j y (by simpa using e)).drop j nofun, trivial⟩

/-- Such code reads the table of shifts alone. -/
theorem faint_law (H : Bytes → Out) (key : Key) {c : Code p α} (hc : Only Soft c) (V : Vault p) (sh) :
    lawWith (faint H key) c { V with shifts := sh } =
      (lawWith (faint H key) c { shifts := sh }).map fun r => (r.1, { V with shifts := r.2.shifts }) := by
  induction c generalizing sh with
  | ret a => exact (PMF.pure_map (fun r : α × Vault p => (r.1, ({ V with shifts := r.2.shifts } : Vault p))) (a, { shifts := sh })).symm
  | draw l f ih => exact (bind_congr_support l fun b hb => ih b (hc b hb) sh).trans (PMF.map_bind ..).symm
  | ask y f ih =>
    have one : ∃ μ : PMF (_ × (Toss × Listing p × ℕ → Option Plus)), faint H key y { V with shifts := sh } = μ.map (fun z => (z.1, { V with shifts := z.2 })) ∧
        faint H key y { shifts := sh } = μ.map fun z => (z.1, { shifts := z.2 }) := by
      rcases y with y | y
      · exact ⟨.pure (H y, sh), by rw [PMF.pure_map]; rfl, by rw [PMF.pure_map]; rfl⟩
      · by_cases s : Stays y = false
        · simp only [faint, s, Bool.false_eq_true, if_false]
          exact ⟨.pure (blank y, sh), by rw [PMF.pure_map], by rw [PMF.pure_map]⟩
        · cases y <;> first | exact (s hc.1).elim | skip
          exact ⟨lookUp sh _, rfl, rfl⟩
    obtain ⟨μ, e₁, e₂⟩ := one
    show (faint H key y _).bind _ = ((faint H key y _).bind _).map _
    rw [e₁, e₂, PMF.bind_map, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun z => ih _ (hc.2 _) z.2)

end MoulinTables.Run.When
