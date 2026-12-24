import Rime.Estimates.Proof.KeyGeneration.NameTool
import Rime.Estimates.Repair.Proof.MovePlan
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Keygen (Asks asks_bind asks_via via_congr via_via via_ite)
variable {G : Setting} {T : Signer G} {β γ : Type}
def Quiet : Still.Call T ⊕ Spot G → Prop
  | .inr (.key _) | .inr (.wrap ..) | .inr (.pad _) => False
  | _ => True
def Keeps (R : (y : Still.Call T ⊕ Spot G) → Mid T (Two Still.Call.Reply Spot.Ans y)) : Prop := ∀ y, Quiet y → R y = call y
variable {R : (y : Still.Call T ⊕ Spot G) → Mid T (Two Still.Call.Reply Spot.Ans y)}
theorem via_self' (p : Mid T β) : p.via call = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
theorem via_quiet (hR : Keeps R) {p : Mid T β} (h : Asks Quiet p) : p.via R = p :=
  (via_congr (fun y q => hR y q) h).trans (via_self' p)
theorem asks_map {c : Still.Call T ⊕ Spot G → Prop} {p : Mid T β} (f : β → γ) (h : Asks c p) : Asks c (f <$> p) :=
  asks_bind h fun _ => trivial
theorem asks_below (x : Still.Call T) : Asks Quiet (below x : Mid T _) := ⟨trivial, fun _ => trivial⟩
theorem asks_side {c : Spot G} (h : Quiet (T := T) (.inr c)) : Asks Quiet (side c : Mid T _) := ⟨h, fun _ => trivial⟩
theorem asks_route (h : Home G) (z : Ora T) : Asks Quiet (route h z) := by
  unfold route; split <;> exact ⟨trivial, fun _ => trivial⟩
theorem asks_text {α : Type} (h : Home G) (p : Y T α) : Asks Quiet (text h p) := asks_via (asks_route h) _
theorem asks_mapM {α : Type} {c : Still.Call T ⊕ Spot G → Prop} {l : List α} {f : α → Mid T β} (h : ∀ a, Asks c (f a)) :
    Asks c (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact asks_bind (h a) fun _ => asks_bind ih fun _ => trivial
theorem via_mapM {α : Type} {l : List α} (f : α → Mid T β) : (l.mapM f).via R = l.mapM fun a => (f a).via R := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, Hop.via_bind, ih, Hop.via_pure]

variable (lv : ℕ) (s : Over G)
theorem asks_checked {r : RecoveryData G} {no : β} {f : Dig → Over G → Mid T (β × Over G)} (hf : ∀ g s, Asks Quiet (f g s)) :
    Asks Quiet (checked lv s r no f) := by
  unfold checked
  refine asks_bind ?_ fun o => ?_
  · cases s.params with
    | none => trivial
    | some p => exact asks_text _ _
  · rcases o with _ | g
    · trivial
    · dsimp only; split_ifs; exacts [trivial, hf _ _]
theorem asks_shut (k : ℕ) (gid : Dig) (j : ℕ) (secret : Bytes) : Asks Quiet (shut lv s k gid j secret : Mid T _) :=
  asks_bind (asks_side trivial) fun _ => asks_bind (asks_side trivial) fun _ => trivial
theorem asks_unshut (k : ℕ) (gid : Dig) (j : ℕ) (b : Box) (tail : Bytes) : Asks Quiet (unshut lv s k gid j b tail : Mid T _) := by
  unfold unshut; split_ifs
  · trivial
  · exact asks_bind (asks_side trivial) fun _ => trivial
  · exact asks_bind (asks_side trivial) fun _ => asks_map _ (asks_side trivial)
theorem asks_cover (k : ℕ) (gid : Dig) (q : Party G) (n : ℕ) : Asks Quiet (cover' lv s k gid q n : Mid T _) := by
  unfold cover'; split_ifs
  · dsimp only; split
    · exact asks_bind (asks_map _ (asks_below _)) fun _ => asks_bind (asks_side trivial) fun _ => trivial
    · exact asks_bind trivial fun _ => asks_bind (asks_side trivial) fun _ => trivial
  · exact asks_bind (asks_below _) fun _ => asks_bind (asks_shut ..) fun _ => trivial
theorem asks_labour (h : Home G) (gid : Dig) (x : Work G) : Asks Quiet (labour lv s h gid x : Mid T _) := by
  cases x with
  | mend y => exact asks_map _ ⟨trivial, fun _ => trivial⟩
  | shut j secret => exact asks_map _ (asks_shut ..)
  | unshut j b tail => exact asks_map _ (asks_unshut ..)
theorem asks_pairOf (k : ℕ) (gid : Dig) (q : Party G) : Asks Quiet (pairOf k gid q : Mid T _) := asks_map _ ⟨trivial, fun _ => trivial⟩
end Rime.Estimates.Repair.Moves
