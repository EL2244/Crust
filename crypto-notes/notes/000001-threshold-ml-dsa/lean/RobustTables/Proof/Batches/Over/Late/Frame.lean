import RobustTables.Proof.Batches.Over.Late.Points

/-! # After the message: the relation after a step, and the move from the step -/
noncomputable section
namespace RobustTables.Batch.Over.Late
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
open MoulinCores (Chal coupled_maps coupled_binds)
open RobustTables.After (Wires Lates secs secsOf padded lockOf bodyOf streamOf tagsOf)
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {ε : ℝ}
  {E : Extra (F.setting C C')} {X : Rules F C C'} {N : ℕ} {g : Fns Y E} {key : Key} {c : Guess F} {υ : F.Dg → Finset p.Party → F.Rounds} {ω : Drawn F}

/-- The functions for the code after the message. -/
def rear (g : Ora Y) : (z : (Bytes ⊕ Table F.R) ⊕ Y.firm.After) → Two (Two (fun _ => Out) Table.Val) After.Val z := fun z => g (.inl z)
/-- The record of the holders, with the points of the party that acts as named points. -/
def mineAt (s : Home Y) (a : Option p.Party) : Y.firm.Held := { s.held with desk := { s.held.desk with named := fun y => a.map (s.mine · y) } }
/-- The record with other made items and other named points. -/
abbrev other (W H : Y.firm.Held) : Y.firm.Held :=
  { H with desk := { H.desk with book := { H.desk.book with made := W.desk.book.made }, named := W.desk.named } }
/-- The records and vaults of the two sides after a step. -/
structure Went (B : Book p) (W : Y.firm.Held) (V : Vault p) (a b : Y.firm.Held × Vault p) : Prop where
  vault : b.2 = { V with shifts := a.2.shifts }
  held : b.1 = other W a.1
  keeps : Run.Late.Keeps B a.1.desk.book
  seen : ∀ j n o, a.1.seen j n = some o → Kept a.1.desk.book j n o
variable (X N g key c υ ω) in
/-- The step has one law on own points and on named points. -/
def Steps (x : Y.firm.Step) : Prop := ∀ l r, Rel X g key c υ ω l r →
  Coupled (fun a b => a.1 = b.1 ∧ Went l.1.held.desk.book r.2.2.1 r.2.2.2 a.2 b.2) 1 0
    (fixed (rear g.left) (step C (actor x).toFinset N (key.1, 0) x (mineAt l.1 (actor x), { shifts := l.1.shifts })))
    (fixed (rear g.right) (step C C'.1 N key x r.2.2))

/-! ## Stages -/
/-- The step restarts the party. -/
def Hits (x : Y.firm.Step) (j : p.Party) : Prop := ∃ m, x = .call (.restart j) m
def fade (x : Y.firm.Step) (st : p.Party → Name → Firm.Stage) : p.Party → Name → Firm.Stage := fun j b => if Hits x j ∧ st j b ≠ .fresh then .gone else st j b
theorem note_late (G : Y.firm.Front) (x : Y.firm.Step) : G.note ∅ (.late x) = { G with stage := fade x G.stage } := by
  by_cases h : ∃ j, Hits x j
  · obtain ⟨j, m, rfl⟩ := h
    show ({ G with stage := _ } : Y.firm.Front) = _
    congr 1
    funext l b
    by_cases e : l = j
    · subst e
      have : Hits (.call (.restart l) m : Y.firm.Step) l := ⟨m, rfl⟩
      simp only [update_self, fade, this, true_and]
      split_ifs <;> simp_all
    · have : ¬ Hits (.call (.restart j) m : Y.firm.Step) l := fun ⟨_, a⟩ => by cases a; exact e rfl
      simp only [update_of_ne e, fade, this, false_and, if_false]
  · have e : fade x G.stage = G.stage := funext₂ fun j b => if_neg fun a => h ⟨j, a.1⟩
    rw [e]
    cases x with
    | call y m => cases y <;> first | rfl | exact (h ⟨_, _, rfl⟩).elim
    | _ => rfl
theorem matches_shifts {o : Ora Y} {V : Vault p} {j m n y} (h : Matches C' o V j m n y) (sh) : Matches C' o { V with shifts := sh } j m n y := by
  cases y <;> exact h
theorem namedFor_shifts (k y r) (V : Vault p) (a z sh) : namedFor (F := F) (C := C) (C' := C') k y r { V with shifts := sh } a z = namedFor k y r V a z := by
  cases z <;> rfl
theorem kept_marks {B B' : Book p} {j n o} (h : Kept B j n o) (m : ∀ j y, B'.mark j y ≠ none ↔ B.mark j y ≠ none) : Kept B' j n o :=
  ⟨h.1, (m _ _).2 h.2.1, fun y hy => (m _ _).2 (h.2.2.1 y hy), h.2.2.2⟩

/-- The relation after a step. -/
theorem rel_after {s : Home Y} {e : Eng E} {r : Copy Y E} {G : Y.firm.Front} {W : Y.firm.Held} {V : Vault p} (h : Rel X g key c υ ω (s, e) (r, G, W, V))
    (x : Y.firm.Step) {a b : Y.firm.Held × Vault p} (w : Went s.held.desk.book W V a b) :
    Rel X g key c υ ω ({ s with
        held := { a.1 with desk := { a.1.desk with named := fun _ => none } }, shifts := a.2.shifts, front := s.front.note ∅ (.late x) }, e)
      (r.note (.late x), G.note ∅ (.late x), b) := by
  obtain ⟨W', V'⟩ := b
  obtain ⟨H, U⟩ := a
  obtain ⟨rfl, rfl, k, seen⟩ := w
  have cp := h.copied; have nt := h.noted; have st := h.stocked; have fr := h.fronts; have dk := h.desks
  dsimp only at cp nt st fr dk k seen
  simp only [Copy.note, note_late]
  refine ⟨h.linked, h.sim, h.sound, h.twin, { cp with stage := ?_, keyed := ?_, key := ?_ }, { nt with runs := ?_ }, ⟨st.made, st.recorded, st.values⟩,
    { fr with stage := ?_, audits := ?_, chose := ?_, dealer := ?_, named := ?_, has := ?_ }, ⟨rfl, k.made.trans dk.all, rfl, dk.named, ?_, ?_⟩⟩
  all_goals dsimp only
  · rw [cp.stage]
  · rw [k.keyed]; exact cp.keyed
  · rw [k.key]; exact cp.key
  · rw [k.key]; exact nt.runs
  · intro j b
    obtain ⟨a₁, a₂, a₃⟩ := fr.stage j b
    by_cases u : Hits x j
    · simp only [fade, u, true_and]
      refine ⟨fun z => ?_, ?_, ?_⟩
      · split_ifs at z with q
        · simp at z
        · rw [a₁ z]; simp
      all_goals split_ifs <;> simp_all
    · simp only [fade, u, false_and, if_false]; exact ⟨a₁, a₂, a₃⟩
  · intro j b K a z
    refine fr.audits j b K a ?_
    unfold fade at z; split_ifs at z; exact z
  · intro j b z
    refine fr.chose j b ?_
    unfold fade at z; split_ifs at z; exact z
  · rw [k.key, k.keyed]; exact fr.dealer
  · simp only [namedFor_shifts]; exact fr.named
  · intro j y hy
    obtain ⟨a₁, a₂, a₃, a₄, n, a₅, a₆, a₇⟩ := fr.has j y hy
    refine ⟨a₁, k.key ▸ a₂, ?_, ?_, n, a₅, matches_shifts a₆ _, fun a q => ⟨fun z => (a₇ a q).1 (z.imp (fun z => ?_) (k.marks _ _).1), (a₇ a q).2⟩⟩
    · unfold fade; split_ifs; exacts [nofun, a₃]
    · unfold fade; split_ifs; exacts [nofun, a₄]
    · unfold fade at z; split_ifs at z; exact z
  · exact fun j y z => dk.marks j y ((k.marks j y).1 z)
  · exact fun j n o z => z.elim (k.lists j n o) (seen j n o)

/-- A move after the message, from its step. -/
theorem agree_of {x : Y.firm.Step} (hx : Stays (.late x : Y.firm.Move)) (h : Steps X N g key c υ ω x) : Agree X N g key c υ ω (.move (.late x)) := by
  rintro ⟨s, e⟩ ⟨r, G, W, V⟩ R
  have eL : left X N g key υ (.move (.late x)) (s, e) =
      (fixed (rear g.left) (step C (actor x).toFinset N (key.1, 0) x (mineAt s (actor x), { shifts := s.shifts }))).map fun a => (some a.1, { s with
        held := { a.2.1 with desk := { a.2.1.desk with named := fun _ => none } }, shifts := a.2.2.shifts, front := s.front.note ∅ (.late x) }, e) := by
    simp only [left, turn, if_pos hx, moved, stepped, runL_map, runL_party, fixed_lift, PMF.map_comp]; rfl
  have mv : Firm.move C C'.1 N key (.late x) (G, W, V) = (fun a => (a.1, G.note ∅ (.late x), a.2)) <$> lift (step C C'.1 N key x (W, V)) := by
    cases x with
    | call y m => cases y <;> first | rfl | exact hx.elim
    | _ => rfl
  have eR : ahead X N g key true ω (.move (.late x)) (r, G, W, V) =
      (fixed (rear g.right) (step C C'.1 N key x (W, V))).map fun b => (some b.1, r.note (.late x), G.note ∅ (.late x), b.2) := by
    simp only [ahead, right, Copy.move, if_pos hx, Copy.moved, runR_map]
    erw [runR_relay]
    simp only [mv, fixed_map, fixed_lift, PMF.map_comp]; rfl
  rw [eL, eR]
  exact Coupled.map ((h _ _ R).mono (fun a b z => .inr ⟨congrArg some z.1, rel_after R x z.2⟩) le_rfl le_rfl)
theorem agree_gone {x : Y.firm.Step} (hx : ¬ Stays (.late x : Y.firm.Move)) : Agree X N g key c υ ω (.move (.late x)) := by
  rintro ⟨s, e⟩ ⟨r, w⟩ R
  simp only [left, turn, if_neg hx, runL_pure, ahead, right, Copy.move, runR_pure, PMF.pure_map]
  exact .pure (.inr ⟨rfl, R⟩)

end RobustTables.Batch.Over.Late
