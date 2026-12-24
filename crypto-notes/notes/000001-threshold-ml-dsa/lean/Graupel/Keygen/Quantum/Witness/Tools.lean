import Graupel.Keygen.Quantum.Proof.Reduces
import Quantum.Lift.Witness.Lift
/-! # Witnesses and controls for the tools -/
noncomputable section
namespace Graupel.Keygen.Quantum.Witness
open Classical Common _root_.Quantum

abbrev Bit : Fin 2 → Type := fun _ => ZMod 2
/-- A layer that answers a call at x by g (f x), for two private functions f and g. -/
def factored : Layer Unit Bit (ZMod 2) Unit Nothing (ZMod 2) :=
  ⟨Unit, Fin 2 ⊕ ZMod 2, fun _ => ZMod 2, fun _ => unif _, fun _ => pure ((), ()),
    fun x s => .ask (.inr (.inl x)) fun a => .ask (.inr (.inr a)) fun b => .ret (b, s), fun a _ => pure a⟩
/-- A layer that passes each call on and writes it down. -/
def logging : Layer Unit Bit (ZMod 2) Unit Bit (ZMod 2) :=
  ⟨List (Fin 2), Empty, Nothing, fun _ => .pure (), fun _ => pure ((), []), fun x l => .ask (.inl x) fun r => .ret (r, x :: l), fun a _ => pure a⟩
/-- An extractor that answers by f, writes each call down, and looks a preimage up in this list before it searches. -/
def extractor {X Y : Type} [Nonempty X] (f : X → Y) : Layer Unit (fun _ : X => Y) Y Unit Nothing X :=
  behind (fun x l => pure (f x, x :: l)) [] fun r => (r.2.find? fun x => f x = r.1).getD (Function.invFun f r.1)
/-- **The premises can be met.** The shadow of Deutsch's algorithm acts with one quantum call, a layer with two private calls passes,
and it makes a quantum program of that algorithm. -/
def Met : Prop := Acts (fun _ => true) 1 1 0 Wit.deutsch.shadow ∧ Passes factored (fun _ => true) (fun _ => false) 2 0 0 ∧
  Runs factored (fun _ => false) Wit.deutsch 2 1 1 0
/-- **Controls.** That shadow does not act with one classical call alone. The layer needs both private calls. A layer that writes calls
down does not pass, and neither does the extractor. A routine that calls a private oracle on an answer from below does not lean, and one
reduction that outputs a constant has no layer as its code. -/
def Refused : Prop := ¬ Acts (fun _ => true) 0 0 1 Wit.deutsch.shadow ∧ (∀ w m, ¬ Passes factored (fun _ => true) (fun _ => false) 1 w m) ∧
  (∀ k w m, ¬ Passes logging (fun _ => true) (fun _ => true) k w m) ∧
  (∀ (X Y : Type) [Nonempty X] (f : X → Y) k w m, ¬ Passes (extractor f) (fun _ => true) (fun _ => false) k w m) ∧
  (∀ k, ¬ Leans (R' := Bit) (V := fun _ : ZMod 2 => ZMod 2) (fun _ => true) (.ask (.inl 0) fun a => .ask (.inr a) .ret) k) ∧
  ∀ L o o' k w m, ¬ Is L (fun (_ : Unit → Prog (Fin 2) Bit (ZMod 2)) (_ : Unit) => (pure 0 : Prog (Fin 2) Bit (ZMod 2))) o o' k w m

theorem caps : Wit.deutsch.Caps (fun _ => true) 1 1 1 0 :=
  ⟨Wit.deutsch_holds.1.1, fun i => (Wit.deutsch_holds.1.2 i).mono (fun _ ⟨_, hx, e⟩ => e ▸ ⟨hx, one_pos, fun _ => trivial⟩) le_rfl le_rfl le_rfl⟩
theorem passes : Passes factored (fun _ => true) (fun _ => false) 2 0 0 :=
  ⟨fun x _ _ => ⟨.ask (.inr (.inl x)) fun a => .ask (.inr (.inr a)) .ret, ⟨two_pos, fun _ => ⟨one_pos, fun _ => trivial⟩⟩, rfl⟩,
    ⟨fun _ => True, fun _ => trivial, fun _ _ hx => absurd rfl hx, fun _ _ _ => trivial⟩,
    fun _ => True, fun _ => trivial, fun _ _ hx => absurd rfl hx, fun _ _ _ => trivial⟩
theorem met : Met := ⟨.of_caps caps, passes, passes.runs (M := 0) ⟨caps, fun _ => calls_none _⟩⟩
theorem refused : Refused := by
  refine ⟨fun ⟨B, c, e⟩ => LiftWitness.oneQuery.2 B _ c fun σ g s _ => e () σ g s, fun w m u => ?_, fun k w m u => ?_, fun X Y _ f k w m u => ?_,
    fun k u => (u.2 0).elim nofun, fun L o o' k w m ⟨e, _⟩ => ?_⟩
  · obtain ⟨f, a, e⟩ := u.marked 0 () rfl
    rcases f with b | _ | ⟨x, j⟩ <;> first | cases e | skip
    obtain ⟨rfl, e'⟩ := Prog.ask.inj e
    have end' (p : Prog (Empty ⊕ factored.Z) (Two Nothing factored.V) (ZMod 2)) (b : Leans (fun _ => false) p 0) : ∃ y, p = .ret y := by
      rcases p with y | _ | ⟨y | y, _⟩
      exacts [⟨y, rfl⟩, b.elim, y.elim, absurd b.1 (lt_irrefl 0)]
    obtain ⟨y, hy⟩ := end' _ (a.2 (0 : ZMod 2))
    cases (congrFun (eq_of_heq e') (0 : ZMod 2)).trans (congrArg (Prog.bind · _) hy)
  · obtain ⟨f, -, e⟩ := u.marked 0 [] rfl
    rcases f with b | _ | ⟨x, j⟩ <;> first | cases e | skip
    obtain ⟨rfl, e'⟩ := Prog.ask.inj e
    have := congrFun (eq_of_heq e') 0
    generalize j 0 = p at this
    cases p <;> cases this
  · obtain ⟨g, -, e⟩ := u.marked (Classical.arbitrary X) ((), []) rfl
    cases g <;> cases e
  · have := congrFun (e fun _ => .draw (.pure ()) fun _ => .ret 0) ()
    unfold Layer.run at this
    rcases h : L.first () with _ | _ | ⟨_ | _, _⟩ <;> rw [h] at this <;> cases this
end Graupel.Keygen.Quantum.Witness
