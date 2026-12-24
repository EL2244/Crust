import Refine.RimeOpen.Statement.Keys
import Refine.RimeOpen.Statement.Fair
import Refine.RimeOpen.Statement.Bound
import Rime.OpenForm.Statement.Solvers
import Refine.RimeOpen.Statement.Numbers
/-! # Rime's open form, as the crate rime computes it

The claims on the calls of the translated crate on a key of the open form (suite 9): key generation, relay and recovery
(Statement/Keys), a signer's session (Statement/Calls) and the coordinator's (Statement/Judge). A party's calls give the
replies and states of Rime/Model/OpenForm.lean and of Rime/Model/Protocol.lean at the open setting, less the model's four
checks on zero outputs. In key generation this asks that returned signatures verify, and the code refuses where a seed gives no identity or session key. The
model has no relay, no coordinator and no reasons. The tie defines these, and takes the
coordinator's tests from Rime/Proof/OpenForm/Spec.lean. Statement/Fair says when the coordinator convicts no honest
signer, and Statement/Host, with a claim of its own, says whom request_pair spares. The crate keeps the calls of sessions private, and Statement/Face, with a
claim of its own too, says how the public calls wrap them. Statement/FaceRun follows whole runs of these. Statement/Game plays the forgery game with the private calls, and Statement/Bound carries the bound of the proof's
inner game to it. Statement/Framed, with claims of its own, plays that game with the public calls of the signer. Rime/OpenForm/Statement/Solvers.lean counts the calls of the reductions.

The calls return on all incoming bytes in the translators' model of vectors, where memory does not run out, and on inputs
of the caller that leave Room. Handles that signers send must leave Room too. The coordinator of the masked form, the calls of batch.rs after Batch::begin,
verify_stamped and the module parts have no claim on
such a key. -/
noncomputable section
namespace Rime.Tie.OpenTie
open Classical Aeneas Aeneas.Std Result Rust rime Rime.Encoding
open Common hiding fixed

/-- All calls, for each line of the open form, each instance of the outside calls and each description that a game accepts. -/
def Refines : Prop := ∀ [rime.Ext] (φ : Fns), ∀ ℓ ∈ lines, ∀ (κ : Caps (rowOf ℓ).n) (O : Oracles φ κ), Computes φ O → Refused ∧
  ∀ (p : Description (G φ κ)) (d : Slice U8), Names p → bytes d.val = paramsBytes (wire φ κ) p →
    describe.description_id d ⦃ a => dig a = hk O (.description p) ⦄ ∧
    (∀ (t : U8) (label : Slice U8) (keys : Slice (alloc.vec.Vec U8)), t.val = ℓ.t → bytes label.val = p.name →
      Each keys.val (parties _) (fun j => B.bytes (n := 2592) (p.keys j)) →
      describe.describe_with .Open65 ⟨false, false, 0#u16⟩ t label keys ⦃ x => x.val = d.val ⦄ ∧
        describe.describe .Open65 false t label keys ⦃ x => x.val = d.val ⦄) ∧
    Joins O p ∧ ∃ (R : KeyLinks φ κ) (S : Links φ κ), Keys O p d R ∧ Relays O p d R ∧
      (∀ x g a, R.signer x g a → Signs O S x g a) ∧ ∀ y g, R.group y g → ∃ J, Judges O g J y
/-- The claim of the open form. -/
def Claim : Prop := Refines ∧ Fairness ∧ Code.Identifies ∧ Code.Carries ∧ Code.Unique ∧ Code.Points ∧ Code.Lifts ∧ Outer.Lifts ∧ Code.Bounded ∧
  Code.Numbers ∧ Outer.Figures ∧ Code.Judged ∧ Outer.Solvers
end Rime.Tie.OpenTie
