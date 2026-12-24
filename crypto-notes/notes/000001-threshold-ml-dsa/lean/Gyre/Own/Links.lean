import Gyre.Own.Quantum
import Gyre.Party.Quantum.Proof.Stays
import Gyre.Party.Many.Quantum.Proof.Stays
import Gyre.Records.Quantum.Proof.Stays
import Gyre.Prf.Records.Bytes.Statement
import Quantum.Lift.Keyed
/-! # Short masks at their own width, against quantum queries on real links

The quantum bounds on real links name a circuit for each term of MLWE: with private oracles in `Joins` and `ByCircuits` of `Gyre.Keyed.Quantum`,
`Gyre.Records.Quantum` and `Gyre.Party.Many.Quantum`, and with a keyed family in their place in `Gyre.Prf`. Each has a twin that reads a sample at the masks' width.
So the `NG N` terms of these bounds are terms of decision MLWE at that width, by solvers with the same queries and layers and, with private oracles, the same classical calls. -/
noncomputable section
namespace Gyre.Own
open Common Classical Quantum
open Gyre.Engine (Setup mlweLayer privately mlwe_same run_mlwe)
open Gyre.Keyed (Digest)
open Gyre.Keyed.Typed.Lifted (circuit played Frugal)
open Gyre.Party.Bridge (mat prims)
open Gyre.Prf.Links (Free)

section
variable (H : Bytes → Out) (E : Rho → Mat) (L : ℕ) {I Q α : Type} {R : Q → Type} (A : Attacker I Q R α)
  (on : Layer I R α Online.Key (Two (World.plain H E).R fun _ : Online.Ask => Online.Shown) (Bytes × Sig))
/-- Around `A` and the code `on`, cut after `n` classical calls, the circuit for attempt `τ` on ML-DSA-65's instance and the circuit at the masks' width have one advantage. -/
def Even (n τ : ℕ) : Prop := let W := World.plain H E
  W.mlwe65 (Function.curry (played A on (mlweLayer H E L false τ) n)) = W.mlwe width (Function.curry (played A on (maskLayer H E L false τ) n))
/-- This holds with private oracles, where the circuit at the masks' width has `q` queries of 5 values in `d` layers and `n` classical calls, and with each keyed
family in their place, where it has the same queries and layers and holds no oracle. -/
def Twins (q d n : ℕ) : Prop := ∀ τ, (Even H E L A on n τ ∧ (circuit A on (maskLayer H E L false τ) n).Caps (privately _ _) 5 q d n) ∧
  ∀ F : Family on.V, Even H E L A (keyed on F) 0 τ ∧ Free A (keyed on F) (maskLayer H E L false τ) q d
end

/-- The typed party with one record, at the count of `Gyre.Keyed.Typed.Lifted.Joins`. -/
def OneTyped : Prop := open Keyed.Typed Keyed.Typed.Lifted in ∀ (p : Setup) (π : Keyed.Primitives) enc mat H E
  (A : Attacker (Keyed.Public p.N π) (In p π ⊕ Move p π) (RT p π) (Digest × Bytes × Sig)) (N L a q d h g : ℕ),
  A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.shadow k) a) →
  Twins H E L A (onlineLayer (p := p) (π := π) enc mat H E g N) q d (2 ^ 27 * busy p * (a + 2) + 5 * h)
/-- The typed party with many records and resharing, at the count of `Gyre.Records.Typed.Lifted.Joins`. -/
def ManyTyped : Prop := open Records.Typed Records.Typed.Lifted in ∀ (p : Setup) (π : Records.Primitives) [Inhabited π.kem.EK] enc mat H E
  (A : Attacker (Records.Public p.N π) (In p π ⊕ Move p π) (RT p π) (Digest × Bytes × Sig)) (N L a q d h g : ℕ),
  A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.shadow k) a) →
  Twins H E L A (onlineLayer (p := p) (π := π) enc mat H E g N) q d (spent p * (a + 2) + 5 * h)
/-- The party on bytes with one record, around the circuit of `Gyre.Party.Lifted.StaysQuantum`, on each table `t` of the translator. -/
def OneOnBytes : Prop := open Party Party.Lifted in ∀ (p : Setup) κ H E Ends (A : Attacker (List Bytes) Move Move.Reply (Bytes × Bytes × Sig))
  (N L a F G q d h g : ℕ) t y, p.Ok → A.Caps isHash 1 q d h → (∀ k, Sends (A.shadow k) a F G) → let h' := own p a F + h
  Twins H E L ((A.inside (code (p := p) κ H E false Ends t)).trimmed Sum.isLeft y h')
    (Keyed.Typed.Lifted.onlineLayer (p := p) (π := prims κ) Bridge.enc (mat E) H E g N) q d (2 ^ 27 * Keyed.Typed.Lifted.busy p * (Bridge.movesOf p a G + 2) + 5 * h')
/-- The party on bytes with many records, around the circuit and at the count of `Gyre.Party.Many.Lifted.ByCircuits`. -/
def ManyOnBytes : Prop := open Party.Many Party.Many.Lifted in ∀ (p : Setup) κ K H E Ends (A : Circuit p) (N L a F G q d h g : ℕ) t y,
  A.Caps isHash 1 q d h → (∀ k, Lifted.Sends (A.shadow k) a F G) → let h' := own p a F + h
  Twins H E L ((A.inside (code κ K H E false Ends t)).trimmed Sum.isLeft y h')
    (Records.Typed.Lifted.onlineLayer (p := p) (π := primitives p κ K) enc (mat E) H E g N) q d
    (Records.Typed.Lifted.spent p * (movesOf a G + 2) + 5 * h')
/-- The term that `m` bounds in `Gyre.Prf.Records.TotalOnBytes`, under each key `k` of the table, is the advantage of the circuit at the masks' width. -/
def InTotal : Prop := open Party.Many Party.Many.Lifted Prf.Records in ∀ (p : Setup) κ K H E Ends (A : Circuit p) (N L a F G q d h g τ : ℕ) k,
  A.Caps isHash 1 q d h → (∀ k, Lifted.Sends (A.shadow k) a F G) → let π := primitives p κ K; let B := worded κ K H E false Ends A (own p a F + h) k
  let on := keyed (Records.Typed.Lifted.onlineLayer (p := p) (π := π) enc (mat E) H E g N) (forForgers p π)
  mlweTerm enc (mat E) H E false B (forForgers p π) N L g τ = (World.plain H E).mlwe width (Function.curry (played B on (maskLayer H E L false τ) 0)) ∧
    Free B on (maskLayer H E L false τ) q d

theorem twins_of {H E L} {I Q Q' α : Type} {R : Q ⊕ Q' → Type} {A : Attacker I (Q ⊕ Q') R α} {on B} {c a q d h : ℕ}
    (u : Frugal Sum.isLeft B on 5 c) (caps : A.Caps Sum.isLeft 1 q d h) (ha : ∀ k, Law.Calls Sum.isRight (A.shadow k) a) :
    Twins H E L A on q d (c * (a + 2) + 5 * h) := fun τ => by
  have sends : Sends Sum.isLeft A.shadow a := by
    unfold Sends
    rw [show (fun x : Q ⊕ Q' => !x.isLeft) = Sum.isRight from funext fun x => by cases x <;> rfl]; exact ha
  have even {C : Online.Forger (.plain H E)} {P P'} (e : ∀ j, Same ((mlweLayer H E L false τ).run C j) (P j))
      (e' : ∀ j, Same ((maskLayer H E L false τ).run C j) (P' j)) :
      (World.plain H E).mlwe65 (Function.curry P) = (World.plain H E).mlwe width (Function.curry P') := by
    refine Eq.trans (Eq.symm ?_) (((terms _).1 false L C τ).trans ?_)
    · exact mlwe_same _ _ fun a t => by have := e (a, t); rwa [run_mlwe] at this
    · exact mlwe_same _ _ fun a t => by have := e' (a, t); rwa [run_masks] at this
  have s := u.stays _ _ _ _ (mlweLayer H E L false τ) (inferInstanceAs (IsEmpty Empty)) A q d h a caps sends
  have s' := u.stays _ _ _ _ (maskLayer H E L false τ) (inferInstanceAs (IsEmpty Empty)) A q d h a caps sends
  refine ⟨⟨even s.2 s'.2, s'.1⟩, fun F => ?_⟩
  have k := ((Lift.keyed _ _ _ _ _ _ _ _ on F).1 A Sum.isLeft q d h 5 caps u.point).2
  have f := k _ _ _ _ (mlweLayer H E L false τ) (Classical.arbitrary Prop) 0 (inferInstanceAs (IsEmpty Empty))
  have f' := k _ _ _ _ (maskLayer H E L false τ) (Classical.arbitrary Prop) 0 (inferInstanceAs (IsEmpty Empty))
  exact ⟨even f.2.2 f'.2.2, f'.1, f'.2.1⟩
theorem oneTyped : OneTyped := fun _ _ enc mat H E _ N _ _ _ _ _ g caps ha =>
  twins_of (Keyed.Typed.Lifted.online_frugal enc mat H E g N) caps ha
theorem manyTyped : ManyTyped := fun p π _ enc mat H E _ N _ _ _ _ _ g caps ha =>
  have fr : Frugal Sum.isLeft (Records.Typed.Lifted.online enc mat H E g N) (Records.Typed.Lifted.onlineLayer (p := p) (π := π) enc mat H E g N) 5
      (Records.Typed.Lifted.spent p) := Records.Typed.Lifted.online_frugal enc mat H E Engine.gyre Engine.askOnline g N
  twins_of fr caps ha
theorem oneOnBytes : OneOnBytes := fun p κ H E Ends A N L a F G q d h g t y ok caps hs =>
  have s := Party.Lifted.staysQuantum false p κ H E Ends A a F G q d h t y ok caps hs
  oneTyped p _ _ _ H E _ N L _ q d _ g s.1 fun k => (s.2 k).2
theorem manyOnBytes : ManyOnBytes := fun p κ K H E Ends A N L a F G q d h g t y caps hs =>
  have s := Party.Many.Lifted.staysQuantum false p κ K H E Ends A a F G q d h t y caps hs
  manyTyped p _ _ _ H E _ N L _ q d _ g s.1 fun k => (s.2 k).2
theorem inTotal : InTotal := fun p κ K H E Ends A N L a F G q d h g τ _ caps hs =>
  (manyOnBytes p κ K H E Ends A N L a F G q d h g _ _ caps hs τ).2 _
end Gyre.Own
