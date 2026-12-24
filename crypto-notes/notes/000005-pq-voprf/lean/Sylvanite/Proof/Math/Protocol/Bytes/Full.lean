import Sylvanite.Spec.Math.Protocol.Bytes.Full
import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Proof.Math.Ring.Params
import Sylvanite.Proof.Math.Hash
import Sylvanite.Proof.Math.Pack
import Sylvanite.Proof.Math.Oracle.Bridge
/-!
Lemmas for the bridge from typed hash queries to strings: the value of a read, and of a typed program with reads
substituted.
-/
namespace Sylvanite

namespace Bridge
variable {Bq A Q : Type} {R : Q → Type} (β : Bridge Bq A Q R)

theorem val_read [Nonempty A] (O : Bq → A) (q : Q) :
    (β.read q).val (R := RB Bq A) O = some (β.typedFn O q) := by
  classical
  have : ∀ is, (β.readList q is).val (R := RB Bq A) O =
      some fun j => if j ∈ is then O (β.enc ⟨q, j⟩) else Classical.arbitrary A := by
    intro is
    induction is with
    | nil => simp [readList]
    | cons i is ih =>
      simp only [readList, Comp.val, Comp.val_map, ih, Option.map_some]
      congr 1; funext j
      by_cases h : j = i
      · subst h; simp
      · simp [h]
  simp [read, this, typedFn]

/-- A program over strings computes what the typed program computes under `typedFn`. -/
theorem val_subst_read [Nonempty A] (O : Bq → A) {α} (c : Comp Q R α) :
    (c.subst β.read).val (R := RB Bq A) O = c.val (β.typedFn O) :=
  Comp.val_subst _ _ _ (β.val_read O) c
end Bridge

end Sylvanite
