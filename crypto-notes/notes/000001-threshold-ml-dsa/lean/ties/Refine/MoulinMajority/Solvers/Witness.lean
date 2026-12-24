import Refine.MoulinMajority.Solvers.Statement
/-! # Control: a circuit whose count is too low does not act as its solver -/
noncomputable section
namespace Refine.MoulinMajority.Solvers
open Common _root_.MoulinMajority _root_.MoulinMajority.Algorithms MoulinMajority.Reduction Shared.Games _root_.Moulin.Proof Refine.Moulin
variable {G : Setup}
/-- A layer that makes one marked call and says true, and an attacker that makes no call. -/
def dflt : (x : ByteMove G) → x.Reply
  | .ora z => z.law.support_nonempty.choose | .fn f => f.law.support_nonempty.choose
  | .committee .. | .outside .. | .start .. | .reply .. | .abort .. | .sign .. | .hedge .. | .refused .. => none
def toy (G : Setup) : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) Unit Unit (fun _ : Unit => Unit) Bool where
  σ := Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := .ask (.inl ()) fun _ => .ret (fun _ => [], ())
  host x s := .ret (dflt x, s)
  last _ _ := .ret true
def idle (G : Setup) : Quantum.Attacker (Party G → Bytes) (Call G) Call.Reply Unit :=
  ⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1, fun _ => .ret ()⟩
/-- At the count 0 the claim on circuits fails for the run of that layer, and at the count 1 the circuit acts as the run. -/
def CountBinds : Prop := ∀ (G : Setup) (k : Kit G), let L := (Moulin.relay k Unit).comp (toy G)
  (∀ q d v, ¬ AtCircuit k (toy G) (fun _ => true) (idle G) q d 0 (L.run (idle G).shadow) v) ∧
  ∀ (V : Type) [Fintype V] [AddCommGroup V] c i, Quantum.SameOnTables (fun _ => true) (L.run (idle G).shadow i)
    (aside L.ν ((Hop.general (V := V) L (fun _ => true) (idle G) false 1 2 c).shadow i))
theorem countBinds : CountBinds := fun G k => ⟨fun q d v => by
  rintro ⟨⟨V, _, _, code, side, c1, c2⟩, all⟩
  obtain ⟨⟨-, -, -, -, t⟩, -⟩ := all V code side c1 c2 false
  have e := t () Unit (fun _ s => .pure ((), s)) () fun _ s _ => ⟨(), rfl⟩
  have e' : (PMF.pure ((), ())).bind (fun r : Unit × Unit => PMF.pure (true, r.2)) = PMF.pure (false, ()) := e
  rw [PMF.pure_bind] at e'
  have := congrArg (fun p : PMF (Bool × Unit) => p (true, ())) e'
  simp at this, fun _ _ _ _ _ _ _ _ _ => rfl⟩
end Refine.MoulinMajority.Solvers
