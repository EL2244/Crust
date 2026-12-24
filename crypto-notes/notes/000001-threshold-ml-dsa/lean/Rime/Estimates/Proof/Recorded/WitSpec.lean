import Rime.Estimates.Proof.Recorded.Spec
import Rime.Estimates.Proof.Rest
/-! # Suites 7 and 11: witnesses for the verdict on the challenge hash, on records under a fixed hash -/
noncomputable section
namespace Rime.Estimates.Recorded
open Classical Finset Shared.Games Common
variable {G : Setting}
/-- No signature is trivial. -/
def Never : Notion G := fun _ _ _ => False
/-- The notion that asks for the flag of one honest signer, where Released asks for all. -/
def Once : Notion G := fun l msg has => ∃ (S : SignerSet G) (ct : Dig) (k : ℕ),
  (∃ j, (j, .bind S ct msg) ∈ l) ∧ ∃ j ∈ S.1, Honest j ∧ Gave l has j ct k
/-- The verdict under the hash that always answers o. -/
def at' (o : Out) (p : P Bool) (b : Bool) : Prop := fixed (fun _ => o) p = PMF.pure b
/-- One string wins with no records, loses under the records of a session, and wins again without the record of one honest
signer. -/
def Bites : Prop := ∀ (G : Setting) (S : SignerSet G) (k : PK), ∀ i ∈ S.1, ∀ j ∈ S.1, i ≠ j → Honest i → Honest j →
  ∃ (o : Out) (y : Bytes) (l : Log G), let l' := l.filter fun e => ¬ (e.1 = j ∧ e.2 matches .answer ..)
    at' o (verdict (G := G) Released call k [] [] [] y) true ∧ at' o (verdict Released call k l [] [] y) false ∧
    at' o (verdict Released call k l' [] [] y) true ∧ at' o (verdict Once call k l' [] [] y) false
/-- The verdict reads Verify, the binding of the session and the hash. -/
def Tests : Prop := ∀ (G : Setting) (S : SignerSet G) (k : PK), ∀ j ∈ S.1, Honest j → ∃ y : Bytes,
  at' 1 (verdict (G := G) Released call k [] [] [] y) true ∧ at' 0 (verdict (G := G) Released call k [] [] [] y) false ∧
  ∃ l : Log G, at' 1 (verdict Released call k l [] [] y) false ∧
    at' 1 (verdict Released call k (l.filter fun e => ¬ e.2 matches .bind ..) [] [] y) true ∧
    ∃ g : Bytes → Out, fixed g (verdict Released (call (R := fun _ => Out)) k l [] [] y) = PMF.pure true
end Rime.Estimates.Recorded
