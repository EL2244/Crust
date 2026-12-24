import Rime.Estimates.Proof.ExpandA.Plan
open Common.Hop
noncomputable section
namespace Rime.Estimates.Wide.Hid
open Classical Function Common
variable {I Q α Z β : Type} {R : Q → Type} {V : Z → Type}
abbrev Told (V : Z → Type) : Hide.Call Z (Spot ⊕ Z) → Type := Hide.Call.Reply V (With V)
def route : Bool → (z : Spot ⊕ Z) → Prog (Hide.Call Z (Spot ⊕ Z) ⊕ Empty) (Two (Told V) Nothing) (With V z)
  | true, z => .ask (.inl (.ask z)) .ret
  | false, .inl p => .ask (.inl (.look (.inl p))) .ret
  | false, .inr z => .ask (.inl (.send z)) .ret
def toHide {S : Type} (o : Q → Bool) (f : Prog (Spot ⊕ Z) (With V) (I × S))
    (h : (x : Q) → S → Prog (Spot ⊕ Z) (With V) (R x × S)) (l : α → S → Prog (Spot ⊕ Z) (With V) Bool) :
    Layer I R α Unit (Told V) Bool :=
  ⟨S, Empty, Nothing, fun _ => pure (), fun _ => f.via (route false), fun x s => (h x s).via (route (o x)),
    fun a s => (l a s).via (route false)⟩
def strip {Q' Q'' : Type} {R' : Q' → Type} {R'' : Q'' → Type} (r : (x : Q') → Prog Q'' R'' (R' x)) :
    (x : Q' ⊕ Empty) → Prog Q'' R'' (Two R' Nothing x) | .inl x => r x | .inr e => e.elim
theorem aside_via {Q' Q'' : Type} {R' : Q' → Type} {R'' : Q'' → Type} (ν) (r : (x : Q') → Prog Q'' R'' (R' x))
    (p : Prog (Q' ⊕ Empty) (Two R' Nothing) β) :
    (aside ν p).via r = p.via (strip r) := by
  unfold aside
  generalize (fun _ => none : Tab Nothing) = T
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    rcases x with x | e
    · exact congrArg (r x >>= ·) (funext ih)
    · exact e.elim
theorem calls_expands {p : Prog (Key ⊕ Z) (Apart V) β} {w : ℕ} (h : Law.Calls Sum.isLeft p w) :
    Law.Calls Sum.isLeft (p.via expands) (30 * w) :=
  calls_via h fun
    | .inl _ => calls_each (n := 5) fun _ => calls_each (n := 1) fun _ => calls_add (m := 0) (calls_one _) fun _ => trivial
    | .inr _ => ⟨le_rfl, fun _ => trivial⟩
end Rime.Estimates.Wide.Hid
