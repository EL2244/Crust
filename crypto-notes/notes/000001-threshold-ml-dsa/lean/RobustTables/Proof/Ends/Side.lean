import RobustTables.Proof.Ends.Plan

/-! # What the record of lists and the record of revealed items keep -/
noncomputable section
namespace RobustTables.Ends
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinTables.Wire.Ends (State post early outerMove Kept Inv Picked Goes half Sends bodies leave_marks one_marks sends_list sends_step goes
  fair_half done_le position_list position_at)
open Firm hiding State step
open Book
variable {p : Profile} {X : Firm p} {C C' F : Finset p.Party} {Q : ℕ} {key : Key} {g : Bytes → Out} {U U' : Spare} {S S' : Seen p} {s s' : State X.R}
namespace Records

/-- The call has a party send on a view. -/
def Loud : (x : Call p) → x.Reply → Prop | .list .., some _ | .step .., some _ => True | _, _ => False
/-- Each other call keeps the views and the shifts, and only a pass marks a new item. -/
theorem calm {B B' : Book p} {V V' x r} (go : Goes g key (half key) C F Q B V x r B' V') (q : ¬ Loud x r) :
    B'.called = B.called ∧ (∀ z y, V.shifts z = some y → V'.shifts z = some y) ∧
      ∀ j y, B'.mark j y ≠ none → B.mark j y ≠ none ∨ x = .hold j y := by
  cases go with
  | list | complete | step | masks => exact (q trivial).elim
  | plus _ gr => exact ⟨rfl, gr.2, fun _ _ e => .inl e⟩
  | shut _ _ gr => exact ⟨rfl, gr.2, fun _ _ e => .inl ((leave_marks ..).1 e)⟩
  | reclaim | close | spendIn => exact ⟨rfl, fun _ _ e => e, fun _ _ e => .inl ((leave_marks ..).1 e)⟩
  | @hold j y =>
    refine ⟨rfl, fun _ _ e => e, fun l z e => ?_⟩
    by_cases a : l = j ∧ z = y
    · exact .inr (by rw [a.1, a.2])
    · refine .inl ?_
      rw [setMarks_mark] at e
      split_ifs at e with b
      · subst b; rwa [update_of_ne fun c => a ⟨rfl, c⟩] at e
      · exact e
  | take a => exact ⟨rfl, fun _ _ e => e, fun l z e => .inl ((one_marks B _ (by simp [a]) l z).1 e)⟩
  | spend a => exact ⟨rfl, fun _ _ e => e, fun l z e => .inl ((one_marks B _ a l z).1 e)⟩
  | @restart j =>
    refine ⟨rfl, fun _ _ e => e, fun l z e => .inl ?_⟩
    replace e : (B.setMarks j fun y => (B.mark j y).map fun _ => .spent).mark l z ≠ none := e
    rw [setMarks_mark] at e
    split_ifs at e with b
    · subst b; simpa using e
    · exact e
  | _ => exact ⟨rfl, fun _ _ e => e, fun _ _ e => .inl e⟩

theorem used_after (U : Spare) (x : Call p) : U.used ⊆ (U.after x).used := by
  cases x <;> first | exact Set.subset_insert .. | exact subset_rfl
theorem apart_after {x : Call p} (h : ∀ y ∈ U.used, y ∉ U.shown) (l : U.Lets x) : ∀ y ∈ (U.after x).used, y ∉ (U.after x).shown := by
  cases x with
  | hold | commit => exact fun y e => e.elim (fun e => e ▸ l) (h y)
  | _ => exact h

/-- A step in which nobody sends on a view. -/
theorem quiet (h : Side key g U S s) (called : s'.desk.book.called = s.desk.book.called) (body : s'.body = s.body)
    (sh : ∀ z y, s.vault.shifts z = some y → s'.vault.shifts z = some y) (used : ∀ j y, s'.desk.book.mark j y ≠ none → y ∈ U'.used)
    (apart : ∀ y ∈ U'.used, y ∉ U'.shown) : Side key g U' S s' := by
  refine ⟨fun j n o e => ?_, called ▸ h.all, used, apart⟩
  obtain ⟨a, b, c, d, f⟩ := h.seen j n o e
  rw [called, body]
  exact ⟨a, b, c, d.grown sh, f⟩
/-- A message on a view. -/
theorem sends (h : Side key g U S s) {B' V' j v chals} (t : Sends C g key s B' V' j v chals) {l : Label p}
    (hl : ∀ k n i, ¬ (k = j ∧ n = v.list.coin) → bodies s.body j l k n i = s.body k n i) (k' : Kept C g key (Wire.Ends.after s B' V' j l))
    (e : ∀ k c, S' k c = if k = j ∧ c = v.list.coin then B'.lists k c else S k c) : Side key g U S' (Wire.Ends.after s B' V' j l) := by
  have up {i w} (e : w ∈ s.desk.book.called i) : w ∈ B'.called i := (t.called i w).2 (.inr e)
  refine ⟨fun k n o a => ?_, fun k w a => ?_, fun k y a => h.used k y ((t.marks k y).1 a), h.apart⟩
  · rw [e] at a
    split_ifs at a with b
    · obtain ⟨a₁, a₂, a₃, a₄, a₅, -, a₇⟩ := k'.lists k n o a
      exact ⟨a₁, a₂, a₃, a₄, a₅, a₇⟩
    · obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := h.seen k n o a
      refine ⟨a₁, up a₂, fun w c d => ?_, a₄.grown t.grown.2, a₅, fun i hi => ?_⟩
      · rcases (t.called k w).1 c with ⟨rfl, rfl⟩ | c
        exacts [(b ⟨rfl, d.symm⟩).elim, a₃ w c d]
      · obtain ⟨w, w₁, w₂, w₃⟩ := a₆ i hi
        exact ⟨w, (hl k n i b).trans w₁, up w₂, w₃⟩
  · rw [e]
    split_ifs with b
    · rw [t.lists, if_pos b]; nofun
    · rcases (t.called k w).1 a with ⟨rfl, rfl⟩ | a
      exacts [(b ⟨rfl, rfl⟩).elim, h.all k w a]

theorem side_call (k : Kept C g key s) (h : Side key g U S s) {x : Call p} (named) (hx : U.Lets x) {r B' V'}
    (go : Goes g key (half key) C C' Q s.desk.book s.vault x r B' V') : let n := s.desk.note named B' x r
    match n.2 with
    | none => Side key g (U.after x) S { s with desk := n.1, vault := V' }
    | some (j, l, _) => Kept C g key { s with desk := n.1, vault := V', body := bodies s.body j l } →
      Side key g (U.after x) (fun a c => if listOf x = some (a, c) then n.1.book.lists a c else S a c)
        { s with desk := n.1, vault := V', body := bodies s.body j l } := by
  by_cases q : Loud x r
  swap
  · obtain ⟨a, b, c⟩ := calm go q
    have nb := (Wire.Ends.Real.note_facts s.desk named B' x r).1
    have n : (s.desk.note named B' x r).2 = none := by
      cases x with
      | list | step => cases r with | none => rfl | some _ => exact (q trivial).elim
      | _ => rfl
    simp only [n]
    refine quiet h (by rw [← a]; exact congrArg Book.called nb) rfl b (fun j y e => ?_) (apart_after h.apart hx)
    rcases c j y (nb ▸ e) with e | rfl
    exacts [used_after U x (h.used j y e), Set.mem_insert ..]
  have one {j a : p.Party} {n c : Name} : ((some (j, n) : Option (p.Party × Name)) = some (a, c)) ↔ a = j ∧ c = n := by
    simp only [Option.some.injEq, Prod.mk.injEq]; exact and_congr eq_comm eq_comm
  have st {j o toss reply more} (k n i) (e : ¬ (k = j ∧ n = (next o toss reply more).list.coin)) :
      bodies s.body j (.step (next o toss reply more)) k n i = s.body k n i := if_neg fun z => e ⟨z.1, z.2.1⟩
  cases go with
  | refused => cases x <;> exact q.elim
  | list t => exact fun k' => sends h (sends_list k t rfl rfl rfl rfl rfl rfl) (fun _ _ _ _ => rfl) k' fun _ _ => if_congr one rfl rfl
  | @complete j l κ t =>
    exact fun k' => sends (l := .list l) h (sends_list (B' := { (s.desk.book.listed j l).note l.coin { list := l, toss := κ } with
      signed := l.msg :: s.desk.book.signed }) k t rfl rfl rfl rfl rfl rfl) (fun _ _ _ _ => rfl) k' fun _ _ => if_congr one rfl rfl
  | step ho sp gr hc pk =>
    have u := sends_step k ho sp gr hc pk rfl rfl rfl rfl rfl rfl
    have c := (k.lists _ _ _ ho).1
    have e := u.lists _ _ |>.trans (if_pos ⟨rfl, c.symm⟩)
    simp only [Desk.note, e, Option.map_some]
    exact fun k' => sends h u st k' fun _ _ => if_congr (one.trans (by rw [← c])) rfl rfl
  | @masks j n toss reply more o chals _ _ _ ho sp gr hc pk =>
    have u (r) := sends_step (B' := (s.desk.book.stepped j n o toss reply more chals).note n r) k ho sp gr hc pk rfl rfl rfl rfl rfl rfl
    have c := (k.lists _ _ _ ho).1
    have e (r) := (u r).lists _ _ |>.trans (if_pos ⟨rfl, c.symm⟩)
    simp only [Desk.note, e, Option.map_some]
    exact fun k' => sends h (u _) st k' fun _ _ => if_congr (one.trans (by rw [← c])) rfl rfl
  | _ => exact q.elim
end Records
open Records

theorem partSide : PartSide := fun p X N C C' Q key g τ H hH x U S s t k h lets o ho k' => by
  have run {F y t o} (e : o ∈ (lawWith H ((Book.step C F Q y s.desk.book).serve (early (fun z => post (.inl z)) key) s.vault) t).support) :
      Goes g key (half key) C F Q s.desk.book s.vault y o.1.1.1 o.1.1.2 o.1.2 := by
    rw [Wire.Ends.Real.law_early g key hH] at e
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 e
    exact goes (fair_half key) k.keyed y _ hw
  have still {F y r B' V'} (go : Goes g key (half key) C F Q s.desk.book s.vault y r B' V') (q : ¬ Loud y r) (nh : ∀ j z, y ≠ .hold j z) {s' : State X.R}
      (a : s'.desk.book = B') (b : s'.body = s.body) (c : s'.vault = s.vault) : Side key g U S s' := by
    obtain ⟨d, -, e⟩ := calm go q
    exact quiet h (a ▸ d) b (c ▸ fun _ _ e => e) (fun j z m => h.used j z ((e j z (a ▸ m)).resolve_right (nh j z))) h.apart
  cases x with
  | hash z => obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 ho; exact h
  | commit j a =>
    simp only [outerBy] at ho
    split at ho
    swap
    · rw [mem_lawWith_pure.1 ho]; exact h
    obtain ⟨w, hw, ho⟩ := mem_lawWith_seq.1 ho
    have go := run hw
    split at ho
    swap
    · rw [mem_lawWith_pure.1 ho]; exact h
    split at ho
    all_goals
      obtain ⟨y, -, ho⟩ := mem_lawWith_seq.1 ho
      obtain ⟨u, -, ho⟩ := mem_lawWith_seq.1 ho
      rw [mem_lawWith_pure.1 ho]
      exact still go id (fun _ _ e => by cases e) rfl rfl rfl
  | «show» j n i c =>
    simp only [outerBy, outerMove] at ho
    cases e : s.desk.kitAt j n i with
    | none => rw [e] at ho; rw [mem_lawWith_pure.1 ho]; exact h
    | some κ =>
      cases e' : s.body j n i with
      | none => rw [e, e'] at ho; rw [mem_lawWith_pure.1 ho]; exact h
      | some v =>
        rw [e, e', Option.elim, Option.elim] at ho
        obtain ⟨w, -, ho⟩ := mem_lawWith_seq.1 ho
        split at ho
        · obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 ho
          exact still (run hu) id (fun _ _ e => by cases e) rfl rfl rfl
        · rw [mem_lawWith_pure.1 ho]; exact h
  | call x named =>
    simp only [outerBy, outerMove, if_pos lets.2] at ho
    obtain ⟨w, hw, ho⟩ := mem_lawWith_seq.1 ho
    have c := side_call k h named lets.1 (run hw)
    dsimp only at c
    generalize s.desk.note named w.1.1.2 x w.1.1.1 = m at c ho
    obtain ⟨W, _ | ⟨j, l, chals⟩⟩ := m
    · rw [mem_lawWith_pure.1 ho]
      simpa only [past, noted, Core.after, Option.isSome_none, Bool.false_eq_true, false_and, if_false] using c
    · obtain ⟨u, -, rfl⟩ := mem_lawWith_map.1 ho
      simpa only [past, noted, Core.after, Option.isSome_some, true_and] using c k'

theorem partPeek : PartPeek := fun p X C key g U S s B j n o i h t e hi => by
  obtain ⟨-, a₂, -, -, a₅, a₇⟩ := t.seen j n o e
  obtain ⟨v, v₁, v₂, v₃, v₄, v₅⟩ := a₇ i hi
  obtain ⟨b₀, -, -, -, -, b₁, -, -, -, b₂, -⟩ := h.1.called j _ v₂
  have lt : i.val < v.list.positions.length := v₅.2.trans_le ((done_le _).trans b₂)
  have wh := (h.2.steps j v).2 ⟨v₄, v₂⟩
  refine ⟨v, v₁, v₃, mem_sdiff.2 ⟨b₀, (mem_sdiff.1 (h.1.marks j _ (b₁ _ (.inl rfl))).1).2⟩, fun _ => ⟨wh, v₅⟩, ?_⟩
  obtain ⟨J, hJ⟩ := Option.ne_none_iff_exists'.1 (mt (h.2.jobs (.step v)).1.1 (ne_empty_of_mem wh))
  refine ⟨J, hJ, ?_⟩
  rw [((h.2.jobs _).2 J hJ).1, ← position_list v₃]
  exact if_pos (.inr (Listing.mem_items.2 ⟨i, Listing.at_kit (position_at lt)⟩))

end RobustTables.Ends
