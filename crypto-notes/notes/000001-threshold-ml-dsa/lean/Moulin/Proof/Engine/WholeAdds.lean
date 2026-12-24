import Moulin.Proof.Engine.WholeCalls
open Common.Hop Moulin.Proof.Box MoulinUnaided.Box
noncomputable section
namespace MoulinUnaided.Whole.Parts.Layouts
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Act Move Down Point Val Opened Reader Top Mid plain layer opens Piece)
open Quantum (Yields yields_bind)
open Moulin.Proof.Box (X)
variable {G : Setup} {α β γ : Type}

theorem yields_of {Q : Type} {R : Q → Type} {p : Prog Q R β} {P : β → Prop} (h : Leaves P p) : Yields p P := by
  induction p with
  | ret b => exact h
  | draw q f ih => exact fun b _ => ih b (h b)
  | ask x f ih => exact ⟨le_rfl, fun r => ih r (h r)⟩
theorem leaves_if {Q : Type} {R : Q → Type} {p p' : Prog Q R β} {P : β → Prop} {b : Prop} {i : Decidable b}
    (h : Leaves P p) (h' : Leaves P p') : Leaves P (@ite _ b i p p') := by cases i <;> assumption
theorem leaves_then {Q : Type} {R : Q → Type} {p : Prog Q R β} {f : β → Prog Q R γ} {P : γ → Prop}
    (h : ∀ b, Leaves P (f b)) : Leaves P (p >>= f) := leaves_bind (leaves_true p) fun b _ => h b
def tally (s : State G) : ℕ := s.reports.length + s.stored.length
def Adds (s : State G) (o : Option (Msg × State G)) : Prop := ∀ y ∈ o, tally y.2 ≤ tally s + 1
variable (s : State G)
theorem adds_none : Adds s none := nofun
theorem adds_some {m s'} (h : tally s' ≤ tally s + 1 := by first | exact Nat.le_succ _ | exact le_rfl) : Adds s (some (m, s')) :=
  fun _ e => by cases e; exact h
theorem adds_if {o o'} {b : Prop} {i : Decidable b} (h : Adds s o) (h' : Adds s o') : Adds s (@ite _ b i o o') := by
  cases i <;> assumption
theorem adds_step (r j u x) : Leaves (Adds s) (s.step r j u x) := by
  unfold State.step
  dsimp only
  split
  iterate 4 exact adds_some s
  · exact adds_if s (adds_some s) (adds_none s)
  · refine leaves_if ?_ (adds_none s)
    cases ‹Then G›
    exacts [fun _ _ => adds_some s, adds_if s (adds_some s) (adds_none s), adds_some s, fun _ => adds_some s,
      adds_if s (adds_some s) (adds_none s)]
  · exact adds_if s (adds_some s (Nat.succ_add _ _).le) (adds_none s)
  · exact leaves_if (leaves_then fun _ => adds_some s) (adds_none s)
  · exact adds_some s
  · exact adds_none s
theorem adds_follow (r j u L) : Leaves (Adds s) (s.follow r j u L) := by
  unfold State.follow
  split
  exacts [leaves_if (fun _ => adds_some s) (adds_none s), adds_if s (adds_some s) (adds_none s), adds_none s]
theorem adds_turn (u c a x) : Leaves (Adds s) (s.turn u c a x) := by
  unfold State.turn
  dsimp only
  split
  exacts [leaves_then fun _ => adds_if s (adds_some s) (adds_some s), adds_some s, adds_some s, adds_none s]
theorem adds_unpad (u c a) : Adds s (s.unpad u c a) := by
  unfold State.unpad
  split
  iterate 3 exact adds_if s (adds_some s) (adds_none s)
  exact adds_none s
theorem adds_inRun (r) {f : Box.Run G → X (Option (Msg × State G))} (h : ∀ u, Leaves (Adds s) (f u)) :
    Leaves (fun y => tally y.2 ≤ tally s + 1) (s.inRun r f) := by
  refine leaves_bind (P := Adds s) (by cases s.runs[r]?; exacts [adds_none s, h _]) ?_
  rintro (_ | y) hy
  exacts [Nat.le_succ _, hy y rfl]
theorem adds_inWave (c) {f : Box.Run G → Request G → X (Option (Msg × State G))} (h : ∀ u a, Leaves (Adds s) (f u a)) :
    Leaves (fun y => tally y.2 ≤ tally s + 1) (s.inRequest c f) := by
  unfold State.inRequest
  cases s.requests[c]?
  exacts [Nat.le_succ _, adds_inRun s _ fun u => h u _]
theorem adds_answer (x : Box.Call G) : Leaves (fun y => tally y.2 ≤ tally s + 1) (Box.answer x s) := by
  cases x with
  | ora z => exact fun _ => Nat.le_succ _
  | toss ρ v => exact leaves_if (fun _ => Nat.le_succ _) (Nat.le_succ _)
  | look => exact Nat.le_succ _
  | net r j x => exact adds_inRun s r fun u => adds_step ..
  | relay r j L => exact adds_inRun s r fun u => adds_follow ..
  | turn n x => exact adds_inWave s n fun u a => adds_turn ..
  | unpad n => exact adds_inWave s n fun u a => adds_unpad s u n a
  | keygen N => simp only [Box.answer]; split; exacts [fun _ _ => Nat.le_succ _, Nat.le_succ _]
  | batch P key nb x => simp only [Box.answer]; split; exacts [fun _ _ _ _ => Nat.le_succ _, Nat.le_succ _]
  | reshare P key N => simp only [Box.answer]; split; exacts [fun _ _ _ => Nat.le_succ _, Nat.le_succ _]
theorem adds_around (last : α → State G → X Bool) (x : Moulin.Engine.Top (face G)) (w) :
    Yields ((after last).around x w) fun r => True ∧ tally r.2.1 ≤ tally w.1 + (asks x).toNat := by
  rcases x with (y | _ | _) | _ | ⟨rid, x⟩
  · exact yields_bind.2 ((yields_of (adds_answer _ _)).imp fun _ h => ⟨trivial, h⟩)
  · exact yields_of (leaves_if (fun _ => ⟨trivial, Nat.le_succ _⟩) ⟨trivial, Nat.le_succ _⟩)
  · exact yields_bind.2 ((yields_serve (c := fun _ => true) tally (fun _ => True)
      (fun y s _ => (yields_of (adds_answer s y)).imp fun _ h => ⟨trivial, h⟩)
      (translate_calls (n := 1) (fun _ _ => le_rfl) _ fun _ _ => le_rfl) trivial).imp fun _ h => h)
  · exact fun _ _ => ⟨trivial, le_rfl⟩
  · refine yields_bind.2 ((yields_of (P := fun r => tally r.2 ≤ tally w.1 + 1)
      (leaves_if ?_ (Nat.le_succ _))).imp fun _ h => ⟨trivial, h⟩)
    split
    exacts [Nat.le_succ _, fun _ _ _ => Nat.le_succ _, fun _ => Nat.le_succ _]
theorem expand_calls {c : Ora → Bool} (l : List (Party G × StoredShare)) :
    Law.Calls c (l.mapM fun x => (x.2, ·) <$> (call (Ora.a x.2.rho) : X _)) l.length := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    rw [List.mapM_cons]
    exact calls_le (Shared.Gauss.Core.calls_map _ (calls_one _)) (fun _ => calls_add (m := 0) ih fun _ => trivial) (by simp [add_comm])
theorem small {last : α → State G → X Bool} (hl : ∀ a s, Law.Calls (fun _ => true) (last a s) (1024 + tally s)) :
    Small (after last) Ask.isOra 1024 (tally ·.1) where
  toOpen := open_face
  plain := ⟨fun | .up ⟨.ora z, _⟩ => call z | .up x => (Box.answer x.1 .init).bind (.ret ·.1) | .coin .. => pure none | .gate .. => pure none,
    by
      rintro (⟨x, hx⟩ | _ | _) s h <;> try cases h
      cases x <;> try cases h
      exact ⟨rfl, rfl, Nat.one_pos, fun _ => trivial⟩⟩
  init := rfl
  calls := around_calls last
  adds := adds_around last
  last a s := hl a s.1
end MoulinUnaided.Whole.Parts.Layouts
