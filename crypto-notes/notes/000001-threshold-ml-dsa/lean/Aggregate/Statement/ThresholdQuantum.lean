import Aggregate.Statement.Threshold
import Aggregate.Statement.Quantum
/-! # The threshold reading, for quantum adversaries

The reduction of `Statement.Threshold` turns a quantum adversary of the threshold game into a quantum adversary of the
aggregate with the same counts. This step loses nothing. `Quantum.TwoLayer`, `ByPosition`, `FlatDigest` and `Flat` then
bound that adversary, under their premises and with their losses: the count of honest keys, and for `ByPosition`
the count of places too. Only the proof's hash is queried in superposition, and the limits of `Statement.Quantum` hold
here. The reduction decides the rules of the model `M`, so their cost is part of its cost. The adversary gets table and
salt whole. The encoding is one to one, so a text holds its list of members and is too long for forms with short
messages. `Statement.QuantumThreshold` has the form with hashed requests, for adversaries that read by calls. -/
noncomputable section
namespace Aggregate.Silent
open Classical Common Common.Threshold Function Form _root_.Quantum Aggregate.Quantum
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}
  [Fintype F.proof.In] [AddCommGroup F.proof.Out] {W : Type} [Fintype W] {K : ℕ} {encode whole}

/-- A quantum program that makes moves of the threshold game. -/
abbrev Mover (S : Threshold.Scheme (types F U) F.proof.In fun _ => F.proof.Out) (W : Type) [Fintype W] (K : ℕ) :=
  Tree (regs F.proof.In F.proof.Out W K) (Move S) Move.Reply (Forgery (types F U))
/-- Each layer is the plain query of the hash. -/
def Mover.Plain {S} : Mover (F := F) (U := U) S W K → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Plain (k b)
  | .ask _ k => ∀ r, Plain (k r)
  | .act _ _ k => ∀ o, Plain (k o)
  | .layer _ f k => (∀ c, f c = call (Move.oracle c)) ∧ Plain k
variable (M : Model (scheme F U encode whole)) (C : Finset (Fin U)) (ψ : (regs F.proof.In F.proof.Out W K).Basis → ℂ)
  (t : (types F U).Pub × (Fin U → Option (Γ.PK × Γ.SK)) → Mover (scheme F U encode whole) W K)
/-- The same reduction, around a quantum program. -/
def reduceQuantum : Quantum.Adversary F U W K := ⟨ψ, fun pk T s₀ => after (seize pk C.toList) fun st =>
  (t ((pk, T, s₀), st)).serve (relay M pk) (fun a _ => .ret a.sig) ⟨(pk, T, s₀), C.toList.map .corrupt⟩⟩
/-- **Threshold unforgeability, quantum,** for forms with no registration call: level 1, or level 4 if the set of signers
is signed, against `q` queries in `d` layers and `n` classical calls of the hash. -/
def UnforgeableQuantum : Prop := ∀ q d n, Injective encode → mass ψ = 1 →
  (∀ x, (t x).Plain ∧ (t x).Caps Move.isOracle ⊤ q d n) → (reduceQuantum M C ψ t).Meets q d n ∧
    M.adv (.random fun _ => unif F.proof.Out) C (M.unanswered (if whole then 4 else 1)) (fun x => (t x).shadow ψ) ≤
      advantage (reduceQuantum M C ψ t).shadow.machine
end Aggregate.Silent
