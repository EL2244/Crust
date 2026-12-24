import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.StoresStatement
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Filed.CallerStatement
/-! # Helped Moulin: a false key file and a start on none, on one path each

No machine is corrupt on these paths, so no chosen key passes through a file. No path has a file that names a stored share and is false by its bytes alone, and `Witness/JoinStatement` has such a file in one step. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open Common Common.Threshold Shared.Games Moulin.Proof
/-- At chosen tables, a file whose report names no stored share meets the goal of Filed/Statement in both games, after a key generation. In the proof H is constant. -/
def FalseFiled : Prop := ∃ (G : Setup) (K : MoulinHelped.Kem) (o : _) (l : _) (a : Filing), G.Ok ∧ (∀ ρ, 0 < G.threshold ρ) ∧ RealKem.Sized K ∧ Even K ∧ K.fail = 0 ∧
  Fits G (2 ^ 128 + 5 * (2 ^ 59 - 3)) ((2 ^ 59 - 3) + G.n) ∧ ∃ y ∈ (fixed o ((vetting K G).play G.corrupt fun _ => sending K l)).support,
    y ∈ (fixed o ((Model.static fun c => c.T - 1 : Model (onBytes K G)).play G.corrupt fun _ => sending K l)).support ∧ (∀ about, ¬ Reports y.2 about a.report) ∧
    ∀ cap ∈ [Capped, Caps], fixed o (falseFile Reports cap a y.2) = .pure True
/-- Behind the caller, a file that has passed the tests and shows no stored share sends an honest new party astray in one step, also where only the bytes differ. -/
def Misleads : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (o : (z : Octet G) → Octet.Ans G z) (s : Filed.Notes) (c : Config (onBytes K G)) i run p task period seed key old new (f : Filing),
  let name := ((decodeParts task).getD []).getD 5 []
  (∀ z, z ∈ s.seen ↔ ∃ j run x y notes, .step j run x y notes ∈ c.log.events ∧ y.stored = some z.2.1 ∧ y.name = z.1 ∧ y.about = z.2.2) → ¬ c.log.Corrupt i → f.about = old →
  Filed.Holds f.report name key → (¬ ∃ z ∈ s.seen, Filed.Shows old f.report z) →
  ∀ r ∈ (fixed o ((Filed.starting false i run (fun k => .open p task period seed (some k) old new) (name, key, old) f s).serve
    (Model.static fun c => c.T - 1 : Model (onBytes K G)).answer c)).support, Filed.Astray r.2.log
/-- With no caller, at chosen tables, a new party opens a process on a part that nobody stored, within the budget and the caps. -/
def Strays : Prop := ∃ (G : Setup) (K : MoulinHelped.Kem) (o : _) (x : Party G × Bid), G.Ok ∧ RealKem.Sized K ∧ Even K ∧ K.fail = 0 ∧
  ∃ y ∈ (fixed o ((Model.static fun c => c.T - 1 : Model (onBytes K G)).play G.corrupt fun _ => sending K [x])).support, let c := RealKem.plain (asRead y.2)
    Filed.Astray y.2.log ∧ Budget c.log ∧ Caps c.log ∧ ∃ p, ((c.state x.1).2.procs p).isSome
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
