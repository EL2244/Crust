import Sylvanite.Spec.Math.Quantum.ClientDefs
import Sylvanite.Spec.Final.Sylvanite
import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Proof.Math.Ring.Params
import Sylvanite.Proof.Math.Hash
import Sylvanite.Proof.Math.Pack
import Sylvanite.Proof.Math.Oracle.Split
import Sylvanite.Spec.Final.Quantum
import Sylvanite.Proof.Math.Final.Core
/-! The parties with ideal coins, and the one-shot claim to which the client cores reduce. -/
open ENNReal
namespace Sylvanite.Seeding
variable {S : Suite} (Z : Seeding S)

/-- Counts the queries of the key proof. -/
def wPk : Z.Q → ℕ | .inl (.inr (.inr _)) => 1 | _ => 0
/-- Counts the strings and the queries of the key proof. -/
def wKey {Bq : Type} : Bq ⊕ Z.Q → ℕ := Sum.elim (fun _ => 1) Z.wPk

theorem wKey_le {Bq : Type} (q : Bq ⊕ Z.Q) : Z.wKey q ≤ 1 := by
  rcases q with _ | ((_ | _ | _) | _) <;> simp [wKey, wPk]

end Sylvanite.Seeding

namespace Sylvanite.Final
open Function (partialInv)
open Suite Seeding Quantum
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec)

/-- `attempts` with Blind on ideal coins. -/
noncomputable def ideal : Parties C N ℕ :=
  { attempts W with
    blind := fun ck info inputs _ =>
      match partialInv W.tag info, partialInv W.inputs inputs with
      | some t, some xs => (fun r => (r.1, r.2.map fun o => (W.req o.1, o.2))) <$>
          (C.seeding N).lift ((C.suite N).blindN ck t xs)
      | _, _ => pure (0, none) }

open Classical in
/-- The key has no good witness, or some input is hashed to zero or to the opposite of the tag's key. -/
noncomputable def unfit {S : Suite} (Good : S.P.PkWit → Prop) (ck : S.ClientKey) (t : S.H.Tag)
    (xs : S.Inputs) : S.M Bool :=
  if ¬ ∃ w : S.P.PkWit, w.Encrypts ck.K ∧ Good w then pure true else do
  let some h := S.H.toH (← hash (.ht ck.kid t)) | pure false
  let x ← forFin fun i => S.H.toX <$> hash (.h1 ck.kid t (xs i))
  pure (decide (∃ i, x i = 0 ∨ S.P.tagKey (S.keyOf Good ck.K) h + x i = 0))

/-- A key with its proof, a tag and inputs. -/
abbrev Claim (S : Suite) := (PubKey S.H × S.pk.Proof) × S.H.Tag × S.Inputs

/-- The key is accepted and unfit. -/
noncomputable def judge {S : Suite} (Good : S.P.PkWit → Prop) : Option (Claim S) → S.M Bool
  | none => pure false
  | some c => do
    let some ck ← S.checkKey c.1.1 c.1.2 | pure false
    unfit Good ck c.2.1 c.2.2

variable (C N) in
/-- No quantum program of `T` queries makes a claim that holds, except with probability `ε T`. -/
def ClaimCore (Good : P.PkWit → Prop) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (M : Reg (TQ C N)) (B : (qrom (TR C N) M).Prog (Option (Claim (C.suite N)))) (T : ℕ),
    B.Cost (Sum.elim (qrom (TR C N) M).cost fun _ => 1) T →
    Pr ((qrom (TR C N) M).run (B >>= fun c =>
      Model.hon (liftR ((C.seeding N).lift (judge (S := C.suite N) Good c))))) (· = true) ≤ ε T

variable (C N) in
/-- The same with a second count `h`: superposition queries, strings and the key proof's queries. -/
def ClaimCore₂ (Good : P.PkWit → Prop) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (M : Reg (TQ C N)) (B : (qrom (TR C N) M).Prog (Option (Claim (C.suite N)))) (h T : ℕ),
    B.Cost (Sum.elim (qrom (TR C N) M).cost (C.seeding N).wKey) h →
    B.Cost (Sum.elim (qrom (TR C N) M).cost fun _ => 1) T →
    Pr ((qrom (TR C N) M).run (B >>= fun c =>
      Model.hon (liftR ((C.seeding N).lift (judge (S := C.suite N) Good c))))) (· = true) ≤ ε h T

end Sylvanite.Final
