import MoulinTables.ReadsOn.Statement
import MoulinTables.Statement.Engine.Joined
import MoulinTables.Proof.Keys.Hosts
import Fips204.ReadsOn.Proof.Hosted
noncomputable section
namespace MoulinTables.ReadsOn
open Common Common.KeyOnly SeedEngine SeedEngine.Setting _root_.ReadsOn Run Run.Frame Classical
open Wire (Table With look)
open MoulinCores (Costs costs_iff)
open Counted (bind_leaves serve_kept costs_each costs_mapM)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {Q Z β α : Type} {A : Q → Type} {B : Z → Type}

/-- The calls of H, among those of the engine and of the private oracles. -/
abbrev onH {Q T : Type} (z : (Q ⊕ Bytes) ⊕ T) : ℕ := (Sum.elim (Sum.elim (fun _ => false) fun _ => true) (fun _ => false) z).toNat
theorem costs_port (x : Prog Q A α) : Costs onH (port (F := F) x) 0 := by
  refine Costs.via (c := fun _ => 0) ?_ (.zero x 0)
  exact fun _ => Costs.call (le_refl 0)
theorem costs_forM {Q γ : Type} {R : Q → Type} {c : Q → ℕ} {f : γ → Prog Q R Unit} (h : ∀ i, Costs c (f i) 0) (l : List γ) : Costs c (l.forM f) 0 := by
  induction l with
  | nil => trivial
  | cons x l ih => exact (h x).bind (fun _ => ih) le_rfl
attribute [local irreducible] each in
theorem costs_send (m : Mine F.R) (j chals M y l) : Costs onH (m.send C j chals M y l : F.Code Q A _) 0 := by
  have k (z) : Costs onH (look z : F.Code Q A _) 0 := Costs.call le_rfl
  refine (k _).bind (fun _ => Costs.bind (a := 0) (b := 0) ?_ (fun _ => trivial) le_rfl) le_rfl
  cases l with
  | step v =>
    refine Costs.bind (a := 16 * 0) (b := 0) (costs_each fun _ => ?_) (fun _ => Costs.bind (a := 16 * 0) (b := 0) (costs_each fun _ => ?_) (fun _ => Costs.pure _ 0) le_rfl) le_rfl
    exacts [.ite (k _).map trivial, .ite (k _) trivial]
  | _ => trivial
theorem step_short (D : Finset p.Party) (N x) {K : Book p} (h : Counted.Short K) :
    Costs (Sum.elim (fun _ => 1) fun _ => 0) (Book.step C D N x K) 544 ∧ Common.Leaves (Counted.Short ·.2) (Book.step C D N x K) :=
  Keys.step_three C D N (j := 1) (a := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => Nat.zero_le _) le_rfl x h
theorem still_short (D : Finset p.Party) (N x) {K : Book p} (h : Counted.Short K) : Counted.Short (still C D N K x) := by
  have := (step_short (C := C) D N x h).2
  unfold still
  split
  · next r e => rw [e] at this; exact this
  · exact h
theorem fold_short (N j) (l : List Item) {K : Book p} (h : Counted.Short K) : Counted.Short (l.foldl (fun K y => still C C'.1 N K (.hold j y)) K) := by
  induction l generalizing K with
  | nil => exact h
  | cons y l ih => exact ih (still_short _ _ _ h)
/-- The price of a move in calls of H. -/
def price : Bytes ⊕ F.Turn C C' Z → ℕ | .inl _ => 1 | .inr (.late _) => 544 | _ => 0
variable (N : ℕ) (E : Ports F C C' Q A Z β B) (key : Key) (υ : F.Dg → F.Rounds)
theorem turn_kept (x : F.Turn C C' Z) (t : F.Home) (h : Counted.Short t.desk.book) :
    Costs onH (turn N E key υ x t) (price (.inr x)) ∧ Common.Leaves (Counted.Short ·.2.desk.book) (turn N E key υ x t) := by
  have both {γ : Type} {c : Prop} {_ : Decidable c} {n} {u v : F.Code Q A (γ × F.Home)} (a : Costs onH u n ∧ Common.Leaves (Counted.Short ·.2.desk.book) u)
      (b : Costs onH v n ∧ Common.Leaves (Counted.Short ·.2.desk.book) v) : Costs onH (if c then u else v) n ∧ Common.Leaves (Counted.Short ·.2.desk.book) (if c then u else v) := by
    split <;> assumption
  cases x with
  | hash z => exact ⟨Costs.map (.call le_rfl), Hop.leaves_map _ fun _ => h⟩
  | key named ring =>
    exact both ⟨trivial, h⟩ (both ⟨(costs_forM (fun _ => costs_port _) _).bind (b := 0) (fun _ => trivial) le_rfl, KeyOnly.leaves_bind _ fun _ => h⟩ ⟨trivial, h⟩)
  | fix k => exact both ⟨trivial, h⟩ ⟨(costs_port _).map, Hop.leaves_map _ fun _ => h⟩
  | read rid => exact ⟨trivial, h⟩
  | draw j => exact both ⟨trivial, h⟩ ⟨(costs_port _).map, Hop.leaves_map _ fun g => by dsimp only; split_ifs <;> exact h⟩
  | start j x => exact both ⟨(costs_port _).map, Hop.leaves_map _ fun g => by dsimp only; split <;> exact h⟩ ⟨trivial, h⟩
  | collect j n =>
    simp only [turn]
    cases t.runs j n with
    | none => exact ⟨trivial, h⟩
    | some r => exact ⟨(costs_port _).map, Hop.leaves_map _ fun out => by cases out; exacts [h, fold_short N j _ h]⟩
  | commit j a =>
    refine both ⟨fun _ _ => (costs_send ..).bind (b := 0) (fun _ => trivial) le_rfl, KeyOnly.leaves_bind _ fun _ => KeyOnly.leaves_bind _ fun _ => ?_⟩ ⟨trivial, h⟩
    show Counted.Short (if _ then _ else _)
    split_ifs <;> exact h
  | «show» j n i k =>
    refine ⟨trivial, ?_⟩
    show Counted.Short (Home.desk (Prod.snd (if _ then _ else _))).book
    split_ifs
    exacts [still_short _ _ _ h, h]
  | late x =>
    obtain ⟨a, b⟩ := step_short (C := C) C'.1 N x h
    refine both ⟨Costs.bind (b := 0) (Costs.serve ?_ a _) (fun r => ?_) le_rfl, Hop.leaves_bind (Keys.leaves_serve b _ _) fun r e => ?_⟩ ⟨trivial, h⟩
    · rintro (z | z) V
      exacts [Costs.map (.call le_rfl), .ite (.sample _ _) trivial]
    · dsimp only
      split
      exacts [(costs_send ..).map, trivial]
    · obtain ⟨⟨r, K⟩, V⟩ := r
      have b : (t.desk.note (fun _ => {}) K x r).1.book = K := by unfold Wire.Desk.note; split <;> rfl
      dsimp only
      generalize t.desk.note (fun _ => {}) K x r = u at b
      obtain ⟨W', _ | ⟨j, l, c⟩⟩ := u
      · subst b; exact e
      · subst b; exact Hop.leaves_map _ fun _ => e
  | engine z => exact ⟨(costs_port _).map, Hop.leaves_map _ fun _ => h⟩
theorem with_kept (ν) (x : F.Turn C C' Z) (t : F.Home) (h : Counted.Short t.desk.book) :
    Costs onH (turnWith ν N E key υ x t) (price (.inr x)) ∧ Common.Leaves (Counted.Short ·.2.desk.book) (turnWith ν N E key υ x t) := by
  have a := turn_kept N E key υ x t h
  cases x
  case commit j a =>
    simp only [turnWith]
    split
    · refine ⟨fun _ _ => (costs_send ..).bind (b := 0) (fun _ => trivial) le_rfl, KeyOnly.leaves_bind _ fun _ => KeyOnly.leaves_bind _ fun _ => ?_⟩
      show Counted.Short (if _ then _ else _)
      split_ifs <;> exact h
    · exact ⟨trivial, h⟩
  all_goals exact a
theorem costs_hashed (z) : Costs onH (hashed z : F.Code Q A _) 1 := Costs.call le_rfl
theorem costs_accepts (pk M σ) : Costs onH (accepts hashed 55 pk M σ : F.Code Q A _) 4 :=
  .of_calls (Prog.Calls.accepts (k := 1) (fun _ => Prog.Calls.call_one _) ..)
theorem priced {P : F.MailPlayer C C' α} {h h' h'' m b : ℕ} (c : MailCalls P h h' h'' m b) : Costs price P (h + 544 * m) :=
  ((Costs.of_calls c.1).add ((Costs.of_calls c.2.2.2.1).times 544)).mono (by rintro (z | z | _ | _ | _ | _ | _ | _ | _ | _ | _ | z) <;> simp [price]) le_rfl

theorem step : Step := fun p F C C' X N P h h' h'' m b c => by
  have e : Frame.play N (F.mailPorts C C') P = aside (fun _ => unif Common.Out) (body N P) := by
    unfold Frame.play body
    refine congrArg _ (congrArg _ (congrArg _ (funext fun key => congrArg _ (funext fun w => ?_))))
    congr 2
    funext x s; cases x <;> rfl
  rw [onMessages, e]
  refine ⟨rfl, within_hosted _ alone (calls_aside (costs_iff.1 fun key _ υ _ => ?_))⟩
  show Costs onH (Prog.serve _ P _ >>= _) _
  refine Costs.bind (b := 4) (serve_kept (I := fun t : F.Home => Counted.Short t.desk.book) ?_ (priced c) _ fun _ _ _ e => nomatch e)
    (fun r => (costs_accepts ..).bind (b := 0) (fun _ => trivial) le_rfl) le_rfl
  rintro (z | x) t i
  exacts [⟨(costs_hashed z).map, Hop.leaves_map _ fun _ => i⟩, turn_kept N _ key υ x t i]
theorem lead_of (l : UnforgeableOnEngine) : Lead := fun p F C C' X N P k h h' h'' m b ε a j n c =>
  let s := (step p F C C' X N P h h' h'' m b c).2; let y := l p F C C' X N P k h h' h'' m b ε a j n c
  ⟨s.mono (add_le_add y.1 le_rfl), s.mono (add_le_add y.2 le_rfl)⟩
end MoulinTables.ReadsOn
