import MoulinMajority.Counted.Proof.Coordinator.Plan
import MoulinMajority.Counted.Proof.Programs.LawSame
import MoulinMajority.Proof.Approvals.JoinPath
import MoulinMajority.Proof.PostPlan
import MoulinMajority.Proof.Simulation.ShapeDigest
open Common Cost MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.Counted.Cheaters.Up
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Common MoulinMajority.Counted.Programs MoulinMajority.Counted.Programs.Flat
open Moulin.Engine (nth)
open Quantum (Same)
open Common (Layer Nothing Sends)
open Moulin.Proof.Box (X)
variable {G : Setup} {α β γ σ I I' Q Q' α' Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

inductive Fed (A : (x : Q) → R x → Prop) : Prog Q R β → β → Prop
  | ret {a} : Fed A (.ret a) a
  | ask {x k r a} : A x r → Fed A (k r) a → Fed A (.ask x k) a
variable {A : (x : Q) → R x → Prop}
theorem Fed.bind {p : Prog Q R β} {k : β → Prog Q R γ} {a c} (h : Fed A p a) (u : Fed A (k a) c) : Fed A (p.bind k) c := by
  induction h with
  | ret => exact u
  | ask e _ ih => exact .ask e (ih u)
theorem Fed.of_eq {p : Prog Q R β} {a b} (e : a = b) (h : Fed A p a) : Fed A p b := e ▸ h
theorem Fed.each : ∀ {n : ℕ} {f : Fin n → Prog Q R β} {v : Fin n → β}, (∀ i, Fed A (f i) (v i)) → Fed A (Common.each n f) v
  | 0, _, v, _ => Subsingleton.elim _ v ▸ Fed.ret
  | _ + 1, _, v, h => (h 0).bind ((Fed.each fun i => h i.succ).bind (Fin.cons_self_tail v ▸ .ret))
theorem Fed.down {F : (z : Z) → V z} {p : Prog Q R β} {a} (h : Fed A p a) :
    Returns A F (p.via fun y => call (R := Two R V) (Sum.inl y)) a := by
  induction h with
  | ret => exact .ret
  | ask e _ ih => exact .down e ih
theorem Fed.serve {B : (x : Q') → R' x → Prop} {F : (z : Z) → V z} {h : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ)} {s : σ}
    {p : Prog Q R β} {a} (e : Fed (fun x r => Returns B F (h x s) (r, s)) p a) : Returns B F (p.serve h s) (a, s) := by
  induction e with
  | ret => exact .ret
  | ask e _ ih => exact e.bind ih

theorem via_run (g : (x : Q) → Prog Q' R' (R x)) (B : I → Prog Q R α) :
    (⟨Unit, Empty, Nothing, (·.elim), fun i => pure (i, ()), fun x s => (·, s) <$> (g x).via fun y => call (Sum.inl y), fun a _ => pure a⟩ :
      Layer I R α I R' α).run B = fun i => (B i).via g := by
  funext i
  change aside _ (Prog.bind ((B i).serve (fun z (s : Unit) => (·, s) <$> (g z).via fun y => call (R := Two _ Nothing) (Sum.inl y)) ()) _) = _
  rw [serve_unit, ← _root_.Cost.via_via]
  refine (congrArg (aside _) ((bind_bind _ _ _).trans (Sim.bind_ret _))).trans ?_
  exact (congrArg (Prod.fst <$> ·) (keeps_below ..)).trans ((bind_bind _ _ _).trans (Sim.bind_ret _))
def Reads (L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α I' R' α') : Prop := ∀ s F, ∃ (T : Dig → Omega → Weights) (U : (f : Fun) → f.Ans),
  (∀ rid ω, Programs.Yields L s Never F (.ora (.tie rid ω)) (T rid ω)) ∧ ∀ f, Programs.Yields L s Never F (.fn f) (callVal T f (U f))

open MoulinMajority.OnBytes (Play Aim End front tested met)
variable {k : Kit G} {f : LayerOutput G (End G) → α}
theorem gateBy_run (D : (Party G → Bytes) → Prog (Approvals.Call G) Approvals.Reply (End G)) :
    (gateBy k f).run D = fun i => f <$> (approvalLayer k fun o : End G => tested o.1).run D i := by
  funext i
  rw [Join.gate_run]
  refine Eq.trans (congrArg (aside _) ?_) (Linking.Mch.aside_via _ _)
  refine Eq.symm ((congrArg (Prog.via _) (bind_bind _ _ _)).trans ((_root_.Cost.via_bind _ _ _).trans ?_))
  rw [Programs.via_serve]
  exact congrArg (Prog.bind _) (funext fun r => _root_.Cost.via_bind _ _ _)
theorem right_bind {Z₀ : Type} {V₀ : Z₀ → Type} (g : β → Prog (Q' ⊕ Z) (Two R' V) γ) (p : Prog (Q' ⊕ Z) (Two R' V) β) :
    right (V₀ := V₀) (p.bind g) = (right p).bind fun a => right (g a) := by
  induction p with
  | ret => rfl
  | draw l g ih => exact congrArg _ (funext ih)
  | ask x g ih => cases x <;> exact congrArg _ (funext ih)
end MoulinMajority.Counted.Cheaters.Up
