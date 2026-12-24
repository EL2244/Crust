import Consensus.Statement.Proved
import Aggregate.Proof.Games
/-! # A form of proof that meets the premises of safety on proofs -/
noncomputable section
namespace Consensus.Witness.Proved
open Classical Aggregate
open Common (Bytes NoDraw)

/-- The proof that shows the signatures themselves, if told to check them, and else accepts all. -/
def shown (S : Suite) (checks : Prop) : ProofSystem (List (Bytes × Bytes)) where
  In := Unit
  Out := Unit
  Wit := Bytes × Bytes → Bytes
  Pf := Bytes × Bytes → Bytes
  rel x w := ∀ e ∈ x, S.verify e.1 e.2 (w e)
  verify x π := pure (checks → ∀ e ∈ x, S.verify e.1 e.2 (π e))
  extract _ _ π := π
def plain (S : Suite) (checks : Prop) : Form S.scheme (noDigest Bytes) where
  Stmt := List (Bytes × Bytes)
  Sub := List (Bytes × Bytes)
  List' := Empty
  Salt := Unit
  proof := shown S checks
  hashed _ := False
  admitted _ _ _ := True
  stmt _ _ o := o
  asserts o := o
  place _ _ := ()
  cover _ _ := {()}
  digest _ w e := w e
  unpack _ _ s := s

/-- The verifier draws nothing and extraction never fails. The client passes a covered claim on to the chain if each
signature verifies, and else drops it. -/
theorem passes (G : Setting) : let P := shown (S G) True
    (∀ x π, NoDraw (P.verify x π)) ∧ P.Extracts 0 ∧
    ∀ T s c o π st, Proved.Covers G (F := plain (S G) True) c o →
      (P.rel o π → Proved.client G (F := plain (S G) True) T s (.submit c o π) st =
        (fun _ => ((), st)) <$> Common.call (.inr c)) ∧
      (¬ P.rel o π → Proved.client G (F := plain (S G) True) T s (.submit c o π) st = pure ((), st)) := by
  refine ⟨fun _ _ => trivial, fun _ P _ => ?_, fun T s c o π ⟨l, t⟩ h => ⟨fun r => ?_, fun r => ?_⟩⟩
  · have key : ∀ p : Prop, ((True → p) ∧ ¬ p) = False := fun p => eq_false fun h => h.2 (h.1 trivial)
    simp only [ProofSystem.cheats, shown, Aggregate.chance_eq, Aggregate.bind_eq, Aggregate.pure_eq,
      Aggregate.serve_ret, Aggregate.ret_bind, wp_bind, wp_ret, key]
    simp [Aggregate.ind, Aggregate.wp_const]
  · exact if_pos (c := (True → _) ∧ _) (h := _) ⟨fun _ => r, trivial, h⟩
  · exact if_neg (c := (True → _) ∧ _) (h := _) fun x => r (x.1 trivial)
/-- **A control.** A verifier that checks nothing passes each covered claim on, signed or not. -/
theorem unchecked (G : Setting) : ∀ T s c o π st, Proved.Covers G (F := plain (S G) False) c o →
    Proved.client G (F := plain (S G) False) T s (.submit c o π) st = (fun _ => ((), st)) <$> Common.call (.inr c) :=
  fun _ _ _ _ _ ⟨_, _⟩ h => if_pos (c := (False → _) ∧ _) (h := _) ⟨False.elim, trivial, h⟩

end Consensus.Witness.Proved
