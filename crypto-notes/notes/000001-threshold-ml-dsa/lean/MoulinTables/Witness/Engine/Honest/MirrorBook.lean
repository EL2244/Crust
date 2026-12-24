import MoulinTables.Witness.Engine.Honest.Plan
import MoulinTables.Proof.Honest.Guided

/-! # After the batch only the items with the name 0 are in use -/
noncomputable section
namespace MoulinTables.Run.Honest
open Common Common.KeyOnly Finset Function Classical Wire Wire.Witness
open MoulinTables.Honest (only_bind only_map only_call only_mapM only_each leaves_bind leaves_all)
variable {p : Profile} {α : Type}

def Zeroed (y : Item) : Prop := y = .attempt 0 ∨ y = .kit 0 ∨ y = .coin 0
def ZeroList (l : Listing p) : Prop := l.coin = 0 ∧ ∀ x ∈ l.positions, x.attempt = 0 ∧ x.kit = 0
/-- Only preparers hold items or lists, and all names are 0. -/
structure Narrowed (k : Public) (B : Book p) : Prop where
  key : B.key = some k
  made : B.made = Set.univ
  marks : ∀ j y, B.mark j y ≠ none → j ∈ p.preparers ∧ Zeroed y
  lists : ∀ j n o, B.lists j n = some o → j ∈ p.preparers ∧ ZeroList o.view.list
variable {k : Public} {B : Book p}
theorem filled_narrowed : Narrowed k (filled 0 p k) := ⟨rfl, rfl, fun j y h => by
  simp only [filled] at h
  split_ifs at h with a b c
  exacts [⟨a, .inl b⟩, ⟨a, .inr c⟩, (h rfl).elim, (h rfl).elim], nofun⟩
namespace Narrowed
variable (h : Narrowed k B)
include h
theorem setMarks (j) {f : Item → Option Mark} (hf : ∀ y, f y ≠ none → j ∈ p.preparers ∧ Zeroed y) : Narrowed k (B.setMarks j f) :=
  ⟨h.key, h.made, fun i y e => by
    by_cases z : i = j
    · subst z; exact hf y (by simpa [Book.setMarks] using e)
    · exact h.marks i y (by simpa [Book.setMarks, z] using e), h.lists⟩
theorem drop (j) {f : Name → Option (Open p)} (hf : ∀ n o, f n = some o → j ∈ p.preparers ∧ ZeroList o.view.list) :
    Narrowed k { B with lists := update B.lists j f } :=
  ⟨h.key, h.made, h.marks, fun i n o e => by
    by_cases z : i = j
    · subst z; exact hf n o (by simpa using e)
    · exact h.lists i n o (by simpa [z] using e)⟩
theorem put (j n) {u : Option (Open p)} (hu : ∀ o, u = some o → j ∈ p.preparers ∧ ZeroList o.view.list) :
    Narrowed k { B with lists := update B.lists j (update (B.lists j) n u) } := h.drop j fun m o e => by
  by_cases z : m = n
  · subst z; exact hu o (by simpa using e)
  · exact h.lists j m o (by simpa [z] using e)
theorem leave (j n keep) : Narrowed k (B.leave j n keep) :=
  (h.setMarks j (f := fun y => if B.In j n y then some (if keep y then .free else .spent) else B.mark j y) fun y e => by
    split_ifs at e with a b
    all_goals first | exact h.marks j y e | exact h.marks j y (by rcases a with a | a <;> simp [a])).put j n (u := none) nofun
theorem send (j n) {o : Open p} (hj : j ∈ p.preparers) (ho : ZeroList o.view.list) : Narrowed k (B.send j n o) :=
  let a := h.put j n (u := some o) fun _ e => Option.some.inj e ▸ ⟨hj, ho⟩; ⟨a.key, a.made, a.marks, a.lists⟩
theorem note (n r) : Narrowed k (B.note n r) := ⟨h.key, h.made, h.marks, h.lists⟩
theorem listable {j} {l : Listing p} (a : B.mark j (.coin l.coin) = some .free) (b : ∀ y ∈ l.items, B.mark j y = some .free) :
    j ∈ p.preparers ∧ ZeroList l := by
  have one (y) (e : B.mark j y = some .free) := h.marks j y (by simp [e])
  refine ⟨(one _ a).1, by simpa [Zeroed] using (one _ a).2, fun x hx => ⟨?_, ?_⟩⟩
  · simpa [Zeroed] using (one (.attempt x.attempt) (b _ (List.mem_flatMap.2 ⟨x, hx, by simp⟩))).2
  · simpa [Zeroed] using (one (.kit x.kit) (b _ (List.mem_flatMap.2 ⟨x, hx, by simp⟩))).2
end Narrowed

/-- The calls that read no secret on messages. -/
def Soft : Bytes ⊕ Ask p → Prop | .inl _ | .inr (.plus ..) => True | .inr y => Stays y = false
theorem pick_soft (k : Public) (l : Listing p) (κ i) : Only Soft (pick k l κ i) := by
  unfold pick; split
  · trivial
  · exact only_bind (only_call trivial) fun _ => only_bind (only_bind (only_call trivial) fun _ => only_bind (only_call trivial) fun _ => trivial)
      fun _ => only_map _ (only_each fun _ => only_map _ (only_bind (only_call trivial) fun _ => only_bind (only_call trivial) fun _ => trivial))
/-- A list that is taken names 0 alone. -/
def Taken : (x : Call p) → x.Reply → Prop | .list j l, some _ => j ∈ p.preparers ∧ ZeroList l | _, _ => True
/-- Code that keeps both. -/
def Keeps (k : Public) (x : Call p) (c : Code p (x.Reply × Book p)) : Prop := Only Soft c ∧ Leaves (fun r => Narrowed k r.2 ∧ Taken x r.1) c
theorem Keeps.ite {x : Call p} {a b : Code p (x.Reply × Book p)} {c : Prop} [Decidable c] (ha : c → Keeps k x a) (hb : Keeps k x b) :
    Keeps k x (if c then a else b) := by
  split; exacts [ha ‹_›, hb]
theorem Keeps.bind {x : Call p} {c : Code p α} {f : α → Code p (x.Reply × Book p)} (hc : Only Soft c) (hf : ∀ y, Keeps k x (f y)) : Keeps k x (c >>= f) :=
  ⟨only_bind hc fun y => (hf y).1, (leaves_bind _ _).2 (leaves_all _ fun y => (hf y).2)⟩
/-- The calls after the batch. -/
def Later : Call p → Prop | .reclaim .. => True | x => Frame.Late x
theorem act_keeps (h : Narrowed k B) (C D : Finset p.Party) (Q : ℕ) {x : Call p} (hx : Later x) :
    Keeps k x (B.act C D Q k x) := by
  cases x <;> first | exact hx.elim | simp only [Book.act]
  · exact ⟨only_map _ (only_call trivial), fun _ => ⟨h, trivial⟩⟩
  · next j a w =>
    refine ⟨trivial, ?_, trivial⟩
    show Narrowed k (ite _ _ _)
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
      (o := { view := { list := l } }) t.1 t.2
    exact .ite (fun _ => ⟨only_map _ (only_call rfl), fun κ => ⟨⟨n.key, n.made, n.marks, n.lists⟩, t⟩⟩) ⟨trivial, n, t⟩
  · next j n toss reply more =>
    cases e : B.lists j n with
    | none => exact ⟨trivial, h, trivial⟩
    | some o =>
      obtain ⟨hj, ho⟩ := h.lists j n o e
      refine .ite (fun _ => .bind (only_mapM (pick_soft _ _ _) _) fun picks => .ite (fun _ => ⟨trivial, h.leave .., trivial⟩) ?_) ⟨trivial, h, trivial⟩
      have m := (h.setMarks j (f := fun y => if ∃ x ∈ (o.view.list.positions.drop o.chals.length).take more, y = .kit x.kit then some (.masked n)
        else B.mark j y) fun y e => by
          split_ifs at e with a
          · obtain ⟨x, hx, rfl⟩ := a
            exact ⟨hj, .inr (.inl (congrArg _ (ho.2 x (List.mem_of_mem_drop (List.mem_of_mem_take hx))).2))⟩
          · exact h.marks j y e).send j n (o := ⟨⟨o.view.list, if o.view.steps = [] then toss else o.view.toss, o.view.steps ++ [(reply, more)]⟩,
            o.chals ++ picks.filterMap id, o.chals.length⟩) hj ho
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
theorem faint_shifts (H : Bytes → Out) (key : Key) {c : Code p α} (hc : Only Soft c) (V : Vault p) (sh) :
    ∀ r ∈ (lawWith (faint H key) c { V with shifts := sh }).support, r.2 = { V with shifts := r.2.shifts } ∧
      (r.1, { shifts := r.2.shifts }) ∈ (lawWith (faint H key) c { shifts := sh }).support := by
  induction c generalizing sh with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨rfl, mem_lawWith_pure.2 rfl⟩
  | draw l f ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact (ih b (hc b hb) sh r hr).imp_right fun e => (PMF.mem_support_bind_iff ..).2 ⟨b, hb, e⟩
  | ask y f ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have one : ∃ sh', b.2 = { V with shifts := sh' } ∧ (b.1, { shifts := sh' }) ∈ (faint H key y { shifts := sh }).support := by
      rcases y with y | y
      · rw [(PMF.mem_support_pure_iff ..).1 hb]; exact ⟨sh, rfl, (PMF.mem_support_pure_iff ..).2 rfl⟩
      · by_cases s : Stays y = false
        · simp only [faint, s, Bool.false_eq_true, if_false] at hb ⊢
          rw [(PMF.mem_support_pure_iff ..).1 hb]; exact ⟨sh, rfl, (PMF.mem_support_pure_iff ..).2 rfl⟩
        · cases y <;> first | exact (s hc.1).elim | skip
          obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
          exact ⟨z.2, rfl, (PMF.mem_support_map_iff ..).2 ⟨z, hz, rfl⟩⟩
    obtain ⟨sh', e, m⟩ := one
    rw [e] at hr
    exact (ih _ (hc.2 _) sh' r hr).imp_right fun e => (PMF.mem_support_bind_iff ..).2 ⟨_, m, e⟩

end MoulinTables.Run.Honest
