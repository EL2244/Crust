import MoulinTables.Witness.Two.Engine.Honest.Plan
import MoulinTables.Proof.Honest.Guided

/-! # After the batch only the items with one name are in use -/
noncomputable section
namespace MoulinTables.Two.Run.Honest.Mirror
open Common Common.KeyOnly Finset Function Classical SeedEngine
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Wire.Witness _root_.MoulinTables.Two.Wire.Clerk
open MoulinTables.Honest (only_bind only_map only_call only_mapM only_each leaves_bind leaves_all)
variable {p : Profile} {α : Type} (nm : Name) (cm : Set (p.Party × Name))

/-- A mark lies at a preparer and on an item with the name `nm`. An attempt is in use only after the Commit of its holder. -/
def Fine (j : p.Party) (y : Item) (o : Option Mark) : Prop :=
  o = none ∨ j ∈ p.preparers ∧ (y = .coin nm ∨ y = .attempt nm ∧ (o = some .waits ∨ o = some .spent ∨ (j, nm) ∈ cm))
/-- An open list names `nm` alone, its holder has committed, and its counts fit. -/
def Fits (j : p.Party) (o : Open p) : Prop := j ∈ p.preparers ∧ (j, nm) ∈ cm ∧ o.view.list.coin = nm ∧ (∀ x ∈ o.view.list.positions, x.attempt = nm) ∧
  o.sent = o.view.steps.sum ∧ o.sent ≤ o.view.list.positions.length ∧ o.view.list.positions.length ≤ 16
structure Narrowed (k : Public) (B : Book p) : Prop where
  key : B.key = some k
  made : B.made = Set.univ
  marks : ∀ j y, Fine nm cm j y (B.mark j y)
  lists : ∀ j n o, B.lists j n = some o → Fits nm cm j o
variable {nm cm} {k : Public} {B : Book p}
theorem Fine.any {j y m} (h : Fine nm cm j y (some m)) (a : m ≠ .waits) (b : m ≠ .spent) (o) : Fine nm cm j y o := by
  rcases h with h | ⟨hj, h | ⟨e, h | h | h⟩⟩
  exacts [(nomatch h), .inr ⟨hj, .inl h⟩, (a (Option.some.inj h)).elim, (b (Option.some.inj h)).elim, .inr ⟨hj, .inr ⟨e, .inr (.inr h)⟩⟩]
theorem Fine.spent {j y m} (h : Fine nm cm j y (some m)) : Fine nm cm j y (some .spent) := by
  rcases h with h | ⟨hj, h | ⟨e, -⟩⟩
  exacts [(nomatch h), .inr ⟨hj, .inl h⟩, .inr ⟨hj, .inr ⟨e, .inr (.inl rfl)⟩⟩]
theorem Fine.attempt {j a m} (h : Fine nm cm j (.attempt a) (some m)) : j ∈ p.preparers ∧ a = nm ∧ (m ≠ .waits → m ≠ .spent → (j, nm) ∈ cm) := by
  rcases h with h | ⟨hj, h | ⟨e, h⟩⟩
  exacts [(nomatch h), (nomatch h), ⟨hj, Item.attempt.inj e, fun a b => h.elim (fun h => (a (Option.some.inj h)).elim) fun h =>
    h.elim (fun h => (b (Option.some.inj h)).elim) id⟩]
theorem Fine.coin {j a m} (h : Fine nm cm j (.coin a) (some m)) : a = nm := by
  rcases h with h | ⟨-, h | ⟨e, -⟩⟩
  exacts [(nomatch h), Item.coin.inj h, (nomatch e)]
theorem filled_narrowed : Narrowed nm cm k (filled nm p k) := ⟨rfl, rfl, fun j y => by
  simp only [filled]
  split_ifs with a b c
  exacts [.inr ⟨a, .inr ⟨b, .inl rfl⟩⟩, .inr ⟨a, .inl c⟩, .inl rfl, .inl rfl], nofun⟩
namespace Narrowed
variable (h : Narrowed nm cm k B)
include h
theorem grow {cm'} (e : cm ⊆ cm') : Narrowed nm cm' k B := ⟨h.key, h.made, fun j y => (h.marks j y).imp_right fun x => x.imp_right fun x =>
  x.imp_right fun x => x.imp_right fun x => x.imp_right fun x => x.imp_right fun x => e x, fun j n o x => (h.lists j n o x).imp_right fun x => x.imp_left fun x => e x⟩
theorem at' {j y m} (e : B.mark j y = some m) : Fine nm cm j y (some m) := e ▸ h.marks j y
theorem setMarks (j) {f : Item → Option Mark} (hf : ∀ y, Fine nm cm j y (f y)) : Narrowed nm cm k (B.setMarks j f) :=
  ⟨h.key, h.made, fun i y => by
    by_cases z : i = j
    · subst z; simpa [Book.setMarks] using hf y
    · simpa [Book.setMarks, z] using h.marks i y, h.lists⟩
theorem drop (j) {f : Name → Option (Open p)} (hf : ∀ n o, f n = some o → Fits nm cm j o) : Narrowed nm cm k { B with lists := update B.lists j f } :=
  ⟨h.key, h.made, h.marks, fun i n o e => by
    by_cases z : i = j
    · subst z; exact hf n o (by simpa using e)
    · exact h.lists i n o (by simpa [z] using e)⟩
theorem put (j n) {u : Option (Open p)} (hu : ∀ o, u = some o → Fits nm cm j o) :
    Narrowed nm cm k { B with lists := update B.lists j (update (B.lists j) n u) } := h.drop j fun m o e => by
  by_cases z : m = n
  · subst z; exact hu o (by simpa using e)
  · exact h.lists j m o (by simpa [z] using e)
theorem leave (j n keep) : Narrowed nm cm k (B.leave j n keep) :=
  (h.setMarks j (f := fun y => if B.mark j y = some (.listed n) then some (if keep y then .free else .spent) else B.mark j y) fun y => by
    by_cases a : B.mark j y = some (.listed n)
    · rw [if_pos a]; exact (h.at' a).any nofun nofun _
    · rw [if_neg a]; exact h.marks j y).put j n (u := none) nofun
theorem send (j n) {o : Open p} (ho : Fits nm cm j o) : Narrowed nm cm k (B.send j n o) :=
  let a := h.put j n (u := some o) fun _ e => Option.some.inj e ▸ ho; ⟨a.key, a.made, a.marks, a.lists⟩
theorem note (n r) : Narrowed nm cm k (B.note n r) := ⟨h.key, h.made, h.marks, h.lists⟩
end Narrowed

/-- The calls that read no secret on messages. -/
def Soft : Bytes ⊕ Ask p → Prop | .inl _ | .inr (.plus ..) => True | .inr y => Stays y = false
theorem pick_soft (k : Public) (l : Listing p) (κ i) : Only Soft (pick k l κ i) := by
  unfold pick; split
  · trivial
  · exact only_bind (only_call trivial) fun _ => only_bind (only_bind (only_call trivial) fun _ => only_bind (only_call trivial) fun _ => trivial)
      fun _ => only_map _ (only_each fun _ => only_map _ (only_bind (only_call trivial) fun _ => only_bind (only_call trivial) fun _ => trivial))
theorem picks_soft {R : Rings p} (W : Desk R) (l : Label p) : Only Soft (W.picks l) := by
  cases l with
  | step v =>
    rw [Desk.picks]
    cases W.book.key with
    | none => trivial
    | some k => exact only_mapM (fun i => only_map _ (pick_soft ..)) _
  | _ => trivial
variable (nm cm) in
/-- A list that is taken names `nm` as its coin. -/
def Taken : (x : Call p) → x.Reply → Prop | .list j l, some _ => j ∈ p.preparers ∧ l.coin = nm | _, _ => True
variable (nm cm) in
/-- Code that keeps both. -/
def Keeps (k : Public) (x : Call p) (c : Code p (x.Reply × Book p)) : Prop := Only Soft c ∧ Leaves (fun r => Narrowed nm cm k r.2 ∧ Taken nm x r.1) c
theorem Keeps.ite {x : Call p} {a b : Code p (x.Reply × Book p)} {c : Prop} [Decidable c] (ha : c → Keeps nm cm k x a) (hb : Keeps nm cm k x b) :
    Keeps nm cm k x (if c then a else b) := by
  split; exacts [ha ‹_›, hb]
theorem Keeps.bind {x : Call p} {c : Code p α} {f : α → Code p (x.Reply × Book p)} (hc : Only Soft c) (hf : ∀ y, Keeps nm cm k x (f y)) :
    Keeps nm cm k x (c >>= f) := ⟨only_bind hc fun y => (hf y).1, (leaves_bind _ _).2 (leaves_all _ fun y => (hf y).2)⟩
variable (cm) in
/-- The calls after the batch. -/
def Later : Call p → Prop | .reclaim .. => True | .take j a _ => (j, a) ∈ cm | x => Frame.Late x
theorem act_keeps (h : Narrowed nm cm k B) (C D : Finset p.Party) (Q : ℕ) {x : Call p} (hx : Later cm x) : Keeps nm cm k x (B.act C D Q k x) := by
  cases x <;> first | exact hx.elim | simp only [Book.act]
  · exact ⟨only_map _ (only_call trivial), fun _ => ⟨h, trivial⟩⟩
  · next j a w =>
    refine ⟨trivial, ?_, trivial⟩
    show Narrowed nm cm k (ite _ _ _)
    split_ifs with c
    · have t := (h.at' c.1).attempt
      have := h.setMarks j (f := update (B.mark j) (.attempt a) (some .free)) fun y => by
        by_cases z : y = .attempt a
        · subst z; rw [update_self]; exact .inr ⟨t.1, .inr ⟨congrArg _ t.2.1, .inr (.inr (t.2.1 ▸ hx))⟩⟩
        · rw [update_of_ne z]; exact h.marks j y
      exact ⟨this.key, this.made, this.marks, this.lists⟩
    · exact h
  · next j l =>
    refine .ite (fun c => ?_) ⟨trivial, h, trivial⟩
    obtain ⟨-, -, -, ne, len, -, co, ps⟩ := c
    have one (x) (hx : x ∈ l.positions) := (h.at' (ps x hx).2.1).attempt
    obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil l.positions fun e => ne (by simp [e])
    have t : j ∈ p.preparers ∧ l.coin = nm := ⟨(one x₀ hx₀).1, (h.at' co).coin⟩
    generalize hB : Book.send _ j l.coin _ = B'
    have n : Narrowed nm cm k B' := by
      subst hB
      refine (h.setMarks j fun y => ?_).send j l.coin
        ⟨t.1, (one x₀ hx₀).2.2 nofun nofun, t.2, fun x hx => (one x hx).2.1, rfl, Nat.zero_le _, by simpa using len⟩
      split_ifs with a b
      · exact a ▸ (h.at' co).spent
      · obtain ⟨_, ha, rfl⟩ := b
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
        exact (h.at' (ps x hx).2.1).any nofun nofun _
      · exact h.marks j y
    exact .ite (fun _ => ⟨only_map _ (only_call rfl), fun κ => ⟨⟨n.key, n.made, n.marks, n.lists⟩, t⟩⟩) ⟨trivial, n, t⟩
  · next j n toss more =>
    cases e : B.lists j n with
    | none => exact ⟨trivial, h, trivial⟩
    | some o =>
      obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := h.lists j n o e
      refine .ite (fun c => .bind (only_mapM (pick_soft _ _ _) _) fun picks => .ite (fun _ => ⟨trivial, h.leave .., trivial⟩) ?_) ⟨trivial, h, trivial⟩
      have m := h.send j n (o := ⟨⟨o.view.list, if o.view.steps = [] then toss else o.view.toss, o.view.steps ++ [more]⟩, o.sent + more⟩)
        ⟨a₁, a₂, a₃, a₄, by simp [a₅], c.1, a₇⟩
      generalize Book.send _ _ _ _ = B' at m ⊢
      refine ⟨trivial, ?_, trivial⟩
      dsimp only
      cases B'.records n with
      | none => exact m
      | some r => simp only [Option.elim_some]; split_ifs <;> first | exact m.note .. | exact m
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
    · next e =>
      refine h.setMarks j fun z => ?_
      by_cases c : z = y
      · subst c; rw [update_self]; exact (h.at' e).spent
      · rw [update_of_ne c]; exact h.marks j z
    · exact h
  · next j =>
    refine ⟨trivial, (h.setMarks j (f := fun y => (B.mark j y).map fun _ => .spent) fun y => ?_).drop j nofun, trivial⟩
    cases e : B.mark j y with
    | none => exact .inl rfl
    | some m => exact (h.at' e).spent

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

end MoulinTables.Two.Run.Honest.Mirror
