import Gyre.Records.Proof.Seats
import Gyre.Records.Statement.Simulator
import Gyre.Keyed.Proof.Count
/-! # How often the parties' code asks for a challenge -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice)
open Gyre.Keyed (Key closed Digest Long spread start inlay closed_calls calls_bind0 calls_bindL calls_each0 calls_elim calls_foldlM calls_mapM)
variable {p : Setup} {π : Primitives} {α β : Type}

/-- The calls for a challenge. -/
def isG : Service p.N π ⊕ In p π → Bool | .inr (.deal ..) | .inr (.coin ..) => true | _ => false
theorem use0 (x : Service p.N π) (n) : (use x).Calls isG n := Prog.Calls.call_zero rfl _
theorem ask1 (x : In p π) : (ask x).Calls isG 1 := Prog.Calls.call_one _
variable (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem signedBy0 (i m s n) : (signedBy enc i m s).Calls isG n := calls_elim _ trivial fun _ => use0 _ _
theorem tagsOn0 (x : Proc p π) (sid y n) : (tagsOn x sid y).Calls isG n :=
  calls_each0 fun _ => calls_elim _ trivial fun _ => calls_bind0 (.call_zero rfl _) fun _ => .map (.call_zero rfl _)
theorem valid0 (x : Proc p π) (sid y τ n) : (valid enc x sid y τ).Calls isG n := .map <| calls_each0 fun _ => by
  split
  · exact calls_bind0 (.call_zero rfl _) fun _ => .map (.call_zero rfl _)
  · exact signedBy0 ..
  · trivial
theorem part0 (x : Proc p π) (sid V G v a) : (part x sid V G v a).Calls isG 0 := calls_foldlM (fun _ _ =>
  calls_bind0 (.call_zero rfl _) fun _ => calls_bind0 (.call_zero rfl _) fun _ =>
    calls_bind0 (.call_zero rfl _) fun _ => .pure _ _) _ _
theorem masked0 (b) (c : π.kem.CT × Key) (sid : Batch p π) (i l κ k n) : (masked b c sid i l κ k).Calls isG n := .map (.call_zero rfl _)
theorem linkTo0 (σ : Drawn p π) (a i u ek n) : (linkTo σ a i u ek).Calls isG n :=
  linkTo_ind (P := (·.Calls isG n)) (.pure _ _) (fun _ _ => use0 ..) (fun _ _ => use0 ..) ..
theorem checkRecord0 (u) (R : Record p π) (links n) : (checkRecord enc u R links).Calls isG n :=
  .map (calls_each0 fun _ => signedBy0 ..)
theorem admit0 (σ n) (x : Proc p π) (M e a b c) : (checkList enc σ n x M e a b c).Calls isG 0 :=
  calls_bind0 (calls_each0 fun _ => calls_elim _ trivial fun _ => signedBy0 ..) fun _ =>
  calls_bind0 (calls_each0 fun _ => signedBy0 ..) fun _ =>
  calls_bind0 (calls_each0 fun _ => .ite (.pure _ _) (.ite (linkTo0 ..) (.pure _ _))) fun _ => trivial
theorem publish_calls (x : Proc p π) (M e links k coins mine κ item gamma sigma n) (h : ∀ w, (gamma w).Calls isG n) :
    (publish enc x M e links k coins mine κ item gamma sigma).Calls isG n :=
  calls_bind0 (calls_each0 fun _ => calls_elim _ trivial fun _ => .map (masked0 ..)) fun _ =>
  calls_bindL (h _) fun _ => calls_bind0 (use0 ..) fun _ => trivial
theorem deal1 (σ n) (x : Proc p π) (M e a b) : (deal enc σ n x M e a b).Calls isG 1 :=
  calls_bind0 (.sample _ _) fun _ => calls_bind0 (admit0 ..) fun _ => by
    split
    · exact calls_bind0 (calls_each0 fun _ => .call_zero rfl _) fun _ =>
        calls_bind0 (calls_each0 fun _ => .map (.call_zero rfl _)) fun _ => publish_calls enc _ _ _ _ _ _ _ _ _ _ _ _ fun _ => ask1 _
    · trivial
theorem unmask0 (x : Proc p π) (sid i w a) : (unmask x sid i w a).Calls isG 0 := by
  have := @use0 p π
  unfold unmask; dsimp only
  repeat' first | exact Prog.Calls.pure _ _ | exact Prog.Calls.sample _ _ | exact closed_calls _ _ | exact Prog.Calls.call_zero rfl _ | assumption | apply this | apply calls_bind0 | apply Prog.Calls.map | apply calls_each0 | intro _ | split
theorem testN (x : Proc p π) (sid D h s a) : (test enc x sid D h s a).Calls isG p.N := by
  unfold test
  refine calls_bind0 (calls_each0 fun _ => calls_elim _ (.pure _ _) fun _ => signedBy0 ..) fun _ => ?_
  split; · exact .pure _ _
  refine calls_bindL ((Prog.Calls.each (a := 1) fun _ => calls_elim _ (.pure _ _) fun _ =>
    .map (ask1 _)).mono (by omega)) fun _ => ?_
  split; · exact .pure _ _
  refine .ite (.pure _ _) ?_
  refine calls_bind0 (calls_each0 fun _ => calls_elim _ (.pure _ _) fun _ => unmask0 ..) fun _ => ?_
  refine .ite ?_ ?_
  · exact calls_bind0 (calls_each0 fun _ => .ite (use0 ..) (.pure _ _)) fun _ => .pure _ _
  · refine calls_bind0 (calls_each0 fun _ => ?_) fun _ => .pure _ _
    split
    · exact .map (.call_zero rfl _)
    · exact .pure _ _
theorem reach0 (σ) (x : Proc p π) (R n) : (reach σ x R).Calls isG n :=
  .map (calls_each0 fun _ => .ite (linkTo0 ..) (.pure _ _))
theorem hand0 (x : Proc p π) (sid V links share n) : (hand enc x sid V links share).Calls isG n :=
  calls_bind0 (calls_each0 fun _ => calls_elim _ (.pure _ _) fun _ => .map (.call_zero rfl _)) fun _ =>
    calls_bind0 (use0 ..) fun _ => .pure _ _
theorem gather0 (b j) (sid : Batch p π) (V gifts n) : (gather enc b j sid V gifts).Calls isG n := calls_each0 fun _ => by
  split; swap; · exact .pure _ _
  refine calls_bind0 (signedBy0 ..) fun _ => ?_
  split; swap; · exact .pure _ _
  exact calls_bind0 (use0 ..) fun _ => calls_bind0 (.call_zero rfl _) fun _ => .pure _ _
theorem arrive0 (σ j) (sid : Batch p π) (V links gifts n) : (arrive enc σ j sid V links gifts).Calls isG n := by
  unfold arrive
  split; swap; · exact .pure _ _
  dsimp only
  split; swap; · exact .pure _ _
  exact calls_bind0 (checkRecord0 ..) fun _ => .ite (.map (gather0 ..)) (.pure _ _)
theorem stepN (n) (x : Proc p π) (sid e mv s) : (step enc Γ H E n x sid e mv s).Calls isG p.N := by
  have one (y : In p π) : (ask y).Calls isG p.N := (ask1 y).mono x.party.pos
  have parts (f : ℕ → Code p π (List Fq)) (l : List ℕ) (h : ∀ a, (f a).Calls isG 0) : (l.mapM f).Calls isG p.N :=
    (calls_mapM h l).mono (by omega)
  unfold step; dsimp only
  repeat' first
    | with_reducible first
      | exact Prog.Calls.pure _ _ | exact closed_calls _ _ | exact part0 .. | exact tagsOn0 .. | exact valid0 .. | exact testN ..
      | exact masked0 .. | exact signedBy0 .. | exact use0 .. | exact one _ | exact reach0 .. | exact hand0 .. | apply parts | apply Prog.Calls.map
      | apply calls_bind0 | apply calls_elim | intro _
    | split
theorem driveN (mv) (s : State p π) : (drive enc Γ H E mv s).Calls isG p.N := by
  have dl (σ n) (x : Proc p π) (M e a b) : (deal enc σ n x M e a b).Calls isG p.N := (deal1 enc σ n x M e a b).mono x.party.pos
  unfold drive
  repeat' first
    | with_reducible first
      | exact Prog.Calls.pure _ _ | exact closed_calls _ _ | exact use0 .. | exact stepN .. | exact dl ..
      | exact checkRecord0 .. | exact arrive0 ..
      | apply Prog.Calls.map | apply calls_bind0 | apply calls_elim | intro _
    | split | (dsimp only; split)
end Gyre.Records
