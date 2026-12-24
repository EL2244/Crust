import RobustTables.Statement.RequestsAbove
import RobustTables.Proof.Requests
import RobustTables.Proof.Chain.Shown.Count
import RobustTables.Proof.Both.Counts
import RobustTables.Proof.Joined.Game.Counts

/-! # Accounts and the run for `u`: the simulators pass requests on one for one -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Function Classical Firm
open MoulinCores (Costs costs_iff)
namespace Requests
variable {p : Profile} {X : Firm p} {α : Type}

/-- Both counts, with their weights. -/
theorem weighed {Z : Type} {V : Bytes ⊕ Z → Type} {A : Prog (Bytes ⊕ Z) V α} {o : Bytes ⊕ Z → Bool} {c : Bytes ⊕ Z → ℕ} {h r : ℕ} (hh : Law.Calls Sum.isLeft A h)
    (hr : Law.Calls o A r) (e : (∀ z, c (.inl z) ≤ 1) ∧ ∀ x, c (.inr x) ≤ 1088 * (o (.inr x)).toNat) : Costs c A (h + 1088 * r) :=
  ((costs_iff.2 hh).add ((costs_iff.2 hr).times 1088)).mono (by
    rintro (z | x)
    · exact (e.1 z).trans (Nat.le_add_right ..)
    · exact (e.2 x).trans (Nat.le_add_left ..)) le_rfl
attribute [local irreducible] Costs Law.Calls in
theorem hashed {C C' : Finset p.Party} {A : KeyShown → X.Player (Bytes × Sig)} {n} (hA : ∀ w, Costs onMoves (A w) n) : ForgerHashes C C' A n :=
  fun Q ν μ k => costs_iff.1 (costs_all C C' Q ν μ hA k)

namespace OnSworn
open Firm.Ledger Sworn.Counting
variable {Y : X.Ledger} {C : Finset p.Party} (C' : Finset p.Party)
def onDeeds : Bytes ⊕ Y.Deed C → ℕ | .inl _ => 1 | .inr (.move x) => 1088 * x.Requests.toNat | _ => 0
abbrev onInner : Y.Inner C → ℕ := Sum.elim onMoves fun _ => 0
theorem priced (F : X.Front) : Priced (falsePorts (Y := Y) (C := C) F) onInner 0 0 0 0 0 where
  early z := costs_play _ le_rfl
  late z := costs_play _ le_rfl
  extra z := by
    cases z with
    | pad l y k => exact (costs_own _ le_rfl).bind (b := 0) (fun _ => Costs.ite (costs_play _ le_rfl).map (costs_own _ le_rfl)) le_rfl
    | _ => exact costs_own _ le_rfl
  keys := costs_own _ le_rfl
  name j y := costs_own _ le_rfl
  sketch j y := costs_own _ le_rfl
  summary z := costs_own _ le_rfl
  world src side := (costs_own (n := 0) _ le_rfl).bind (fun _ => costs_foldlM (a := 0) (fun _ y => (costs_play _ le_rfl).map) _ _) (zero_add _).le
  told j y := by cases y <;> exact costs_play _ le_rfl
  holds j n l := costs_play _ le_rfl
theorem costs_unsworn {A : Y.Player C α} {n} (hA : Costs onDeeds A n) : Costs onMoves (unsworn C' A) n := by
  rw [Sworn.unsworn_eq]
  refine After.costs_aside _ ((Costs.sample _ 0).bind (fun k => Costs.bind (a := n) (b := 0) (costs_lowered (fun r g y => costs_own _ le_rfl) (Costs.serve ?_ hA _) _ _)
    (fun _ => trivial) le_rfl) (zero_add _).le)
  have rest (x : Y.Deed C) (s : X.Front × Set Item × Prop) (O) (m) : Costs (atop Y C onInner 0) ((fun r => (r.1, s, r.2)) <$> deed C' (falsePorts s.1) s.1 O True x) m :=
    ((costs_deed (priced s.1) C' s.1 O 0 True x).le (by simp)).map
  rintro (z | x) ⟨⟨F, made⟩, O⟩
  · exact (costs_port (x := lift (call _)) ⟨le_rfl, fun _ => trivial⟩).map
  · cases x with
    | move x =>
      refine Costs.ite trivial ?_
      cases x with
      | name y m k => exact (costs_port (costs_play (n := 0) _ le_rfl)).map
      | _ => exact (costs_port (costs_play _ le_rfl)).map
    | _ => exact rest _ (F, made) O _
end OnSworn

section Run
open Firm.Course Run.Note
variable {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} (U : Sets p.Party p.f)
def onRun : Y.Calls C → ℕ | .inl _ => 1 | .inr (.inl x) => 1088 * x.Requests.toNat | _ => 0
abbrev overRun : ((Bytes ⊕ X.Move) ⊕ Y.Extra C) ⊕ Y.Tool C → ℕ := Sum.elim (Sum.elim onMoves fun _ => 0) fun _ => 0
theorem costs_running (F v T) (x : Y.Turn C) : Costs overRun (running U F v T x : Y.Over C _ (Two (fun _ => Out) Firm.Move.Reply) _) 0 :=
  ((Costs.of_calls (calls_running (U := U) (o := Sum.elim (Sum.elim (fun _ => true) fun _ => false) fun _ => false) F v T (fun _ => rfl) (fun _ => rfl) (n := 0) x
    (by cases x <;> simp [Run.Note.Covers]))).times 1088).mono (by
      rintro (((z | z) | z) | z)
      · simp [onMoves]
      · cases e : z.Requests <;> simp [onMoves, e]
      all_goals exact Nat.zero_le _) le_rfl
theorem costs_down (x : Bytes ⊕ X.Move) : Costs overRun (lift (lift (call (R := Two (fun _ => Out) (Move.Reply (X := X))) x)) : Y.Over C _ _ _) (onMoves x) :=
  ⟨le_rfl, fun _ => trivial⟩
theorem costs_tooled {σ : Type} {x : Y.Over C (Bytes ⊕ X.Move) (Two (fun _ => Out) Firm.Move.Reply) σ} {n} (h : Costs overRun x n) (s) :
    Costs onMoves (tooled drawnTools s x) n := by
  refine After.costs_aside _ (Costs.map (Costs.serve ?_ h _))
  rintro (z | c | x) s
  · exact (Costs.call le_rfl).map
  · exact (Costs.sample _ _).map
  · refine Costs.map (Costs.via (c := fun _ => 0) (fun z => ?_) (Costs.zero _ 0))
    exact ⟨le_rfl, fun _ => trivial⟩
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem costs_moved {Q σ : Type} {R : Q → Type} {c : Q → ℕ} {play : (x : X.Move) → σ → Prog Q R (x.Reply × σ)} (h : ∀ x s, Costs c (play x s) (1088 * x.Requests.toNat))
    (x : X.Move) (s : σ) : Costs c (moved Y play x s) (1088 * x.Requests.toNat) ∧ Costs c (shownMoved Y play x s) (1088 * x.Requests.toNat) := by
  constructor
  · unfold moved; split
    exacts [trivial, h _ _, (h _ _).map, h _ _]
  · unfold shownMoved; split
    exacts [trivial, h _ _]
theorem costs_unrun {P : Y.Player C α} {n} (hP : Costs onRun P n) : Costs onMoves (unrun U P) n := by
  refine Costs.map (costs_tooled (Costs.serve ?_ hP _) _)
  rintro (z | x | x) s
  · exact (costs_down (.inl z)).map
  · exact (costs_moved (fun x _ => (costs_down (.inr x)).map) x _).1.map
  · refine (costs_running U _ _ _ x).bind (b := 0) (fun r => ?_) le_rfl
    obtain ⟨r, T, _ | y⟩ := r
    · trivial
    · exact (costs_down (.inr (.pass ..))).map.map
theorem costs_unshown {P : Y.Player C α} {n} (hP : Costs onRun P n) : Costs onMoves (unshown U P) n := by
  refine Costs.map (costs_tooled (Costs.serve ?_ hP _) _)
  rintro (z | x | x) s
  · exact (costs_down (.inl z)).map
  · exact (costs_moved (fun x _ => (costs_down (.inr x)).map) x _).2.map
  · refine (costs_running U _ _ _ x).bind (b := 0) (fun r => ?_) le_rfl
    obtain ⟨r, T, _ | y⟩ := r
    · trivial
    · exact (costs_down (.inr (.pass ..))).map.map
theorem costs_unpassed {P : Y.Player C α} {n} (hP : Costs onRun P n) : Costs onRun (P.via unpassed) n := by
  refine Costs.via (fun x => ?_) hP
  unfold unpassed; split
  · trivial
  · exact Costs.call le_rfl
end Run

namespace OnBoth
open Firm.Joint
open Both.Counting
open RobustTables.Sworn.Counting (costs_foldlM)
variable {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} (U : Sets p.Party p.f)
def onDeeds : Bytes ⊕ J.Deed C → ℕ | .inl _ => 1 | .inr (.move (.inl x)) => 1088 * x.Requests.toNat | _ => 0
abbrev onInner : J.Inner C → ℕ := Sum.elim onRun fun _ => 0
theorem priced (B : J.Board) : Priced (falsePorts (J := J) (C := C) B) onInner 0 0 0 0 0 where
  early z := costs_play _ le_rfl
  late z := costs_play _ le_rfl
  extra z := by
    cases z with
    | pad l y k => exact (costs_own _ le_rfl).bind (b := 0) (fun _ => Costs.ite (costs_play _ le_rfl).map (costs_own _ le_rfl)) le_rfl
    | _ => exact costs_own _ le_rfl
  keys := costs_own _ le_rfl
  name j y := costs_own _ le_rfl
  sketch j y := costs_own _ le_rfl
  summary z := costs_own _ le_rfl
  world src runs side := (costs_own (n := 0) _ le_rfl).bind (fun _ => (costs_foldlM (a := 0) (fun _ y => (costs_play _ le_rfl).map) _ _).map) (zero_add _).le
  told j y := by cases y <;> exact costs_play _ le_rfl
  holds j n l := costs_play _ le_rfl
  chain z := costs_play _ le_rfl
theorem costs_unsworn {A : J.Player C α} {n} (hA : Costs onDeeds A n) : Costs onRun (unsworn U A) n := by
  rw [Both.unsworn_eq]
  refine (After.costs_aside _ ((Costs.sample _ 0).bind (fun k => Costs.bind (a := n) (b := 0) (costs_lowered (fun r g y => costs_own _ le_rfl) (Costs.serve ?_ hA _) _ _)
    (fun _ => trivial) le_rfl) (zero_add _).le))
  have rest (x : J.Deed C) (s : J.Board × Set Item × Prop) (O) (m) : Costs (atop J C onInner 0) ((fun r => (r.1, s, r.2)) <$> deed U (falsePorts s.1) s.1 O True x) m :=
    ((costs_deed (priced s.1) U s.1 O 0 True x).le (by simp)).map
  rintro (z | x) ⟨s, O⟩
  · exact (costs_port (x := call _) ⟨le_rfl, fun _ => trivial⟩).map
  · cases x with
    | move x =>
      refine (costs_port ?_).map
      rcases x with x | x
      · cases x with
        | name y m k => exact (costs_play (n := 0) _ le_rfl).map.map
        | _ => exact Costs.ite trivial (costs_play _ le_rfl).map.map
      · exact (costs_play (n := 0) _ le_rfl).map.bind (b := 0) (fun r => ((costs_recorded (priced s.1) s.1 x r.1).le (by simp)).bind (b := 0) (fun _ => trivial) le_rfl) le_rfl
    | _ => exact rest _ s O _
end OnBoth

namespace OnJoined
open Firm.Knit
open Knitting.Counting
open RobustTables.Sworn.Counting (costs_foldlM)
variable {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} (U : Sets p.Party p.f)
def onDeeds : Bytes ⊕ J.Deed C → ℕ | .inl _ => 1 | .inr (.move (.inl x)) => 1088 * x.Requests.toNat | _ => 0
abbrev onInner : J.Inner C → ℕ := Sum.elim onRun fun _ => 0
theorem priced (B : J.Board) : Priced (falsePorts (J := J) (C := C) B) onInner 0 0 0 0 0 where
  early z := costs_play _ le_rfl
  late z := costs_play _ le_rfl
  extra z := by
    cases z with
    | pad l y k => exact (costs_own _ le_rfl).bind (b := 0) (fun _ => Costs.ite (costs_play _ le_rfl).map (costs_own _ le_rfl)) le_rfl
    | _ => exact costs_own _ le_rfl
  keys := costs_own _ le_rfl
  name j y := costs_own _ le_rfl
  sketch j y := costs_own _ le_rfl
  summary z := costs_own _ le_rfl
  world src runs side := (costs_own (n := 0) _ le_rfl).bind (fun _ => (costs_foldlM (a := 0) (fun _ y => (costs_play _ le_rfl).map) _ _).map) (zero_add _).le
  told j y := by cases y <;> exact costs_play _ le_rfl
  holds j n l := costs_play _ le_rfl
  chain z := costs_play _ le_rfl
theorem costs_unsworn {A : J.Player C α} {n} (hA : Costs onDeeds A n) : Costs onRun (unsworn U A) n := by
  rw [Knitting.unsworn_eq]
  refine costs_unpassed (After.costs_aside _ ((Costs.sample _ 0).bind (fun k => Costs.bind (a := n) (b := 0) (costs_lowered (fun r g y => costs_own _ le_rfl) (Costs.serve ?_ hA _) _ _)
    (fun _ => trivial) le_rfl) (zero_add _).le))
  have rest (x : J.Deed C) (s : J.Board × Set Item × Prop) (O) (m) : Costs (atop J C onInner 0) ((fun r => (r.1, s, r.2)) <$> deed U (falsePorts s.1) s.1 O True x) m :=
    ((costs_deed (priced s.1) U s.1 O 0 True x).le (by simp)).map
  rintro (z | x) ⟨s, O⟩
  · exact (costs_port (x := call _) ⟨le_rfl, fun _ => trivial⟩).map
  · cases x with
    | move x =>
      refine (costs_port ?_).map
      rcases x with x | x
      · cases x with
        | name y m k => exact (costs_play (n := 0) _ le_rfl).map.map
        | _ => exact Costs.ite trivial (costs_play _ le_rfl).map.map
      · exact (costs_play (n := 0) _ le_rfl).map.bind (b := 0) (fun r => ((costs_recorded (priced s.1) s.1 x r.1).le (by simp)).bind (b := 0) (fun _ => trivial) le_rfl) le_rfl
    | _ => exact rest _ s O _
end OnJoined
end Requests
open Requests

attribute [local irreducible] Costs Law.Calls ForgerHashes
theorem swornRequests : SwornRequests := fun _ _ _ _ C' _ _ _ hh hr => hashed fun w => OnSworn.costs_unsworn C'
  (weighed (hh w) (hr w) ⟨fun _ => le_rfl, fun x => by cases x <;> exact le_rfl⟩)
theorem runRequests : RunRequests := fun _ _ _ _ _ _ U _ _ _ hh hr => hashed fun w => costs_unrun U
  (weighed (hh w) (hr w) ⟨fun _ => le_rfl, fun x => by cases x <;> exact le_rfl⟩)
theorem bothRequests : BothRequests := fun _ _ _ _ _ _ U _ _ _ hh hr => hashed fun w => costs_unrun U (OnBoth.costs_unsworn U
  (weighed (hh w) (hr w) ⟨fun _ => le_rfl, fun x => by rcases x with (_ | _) | _ <;> exact le_rfl⟩))
theorem joinedRequests : JoinedRequests := fun _ _ _ _ _ _ U _ _ _ hh hr => hashed fun w => costs_unshown U (OnJoined.costs_unsworn U
  (weighed (hh w) (hr w) ⟨fun _ => le_rfl, fun x => by rcases x with (_ | _) | _ <;> exact le_rfl⟩))

end RobustTables
