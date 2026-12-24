import Sylvanite.Proof.Math.Uc.QRuns
import Sylvanite.Proof.Math.Uc.QMixPassCopy
/-! The tariffs on strings: the blocks of one stream are charged once. -/
namespace Sylvanite.Final
open Sylvanite.Comp Bridge

/-- A tariff on hash queries, extended to an adversary's effects and calls. -/
def Model.tariff {Q K G : Type} {R : Q → Type} (M : Model Q R) (t : Tariff Q K) (w : G → ℕ) :
    Tariff ((M.E ⊕ Q) ⊕ G) K where
  cls | .inl (.inr q) => t.cls q | _ => none
  idle | .inl (.inr q) => t.idle q | _ => False
  w := Sum.elim (Sum.elim M.cost t.w) w
  e := t.e

/-- `Hashes` under a tariff. -/
abbrev Model.Reads {Q K G α : Type} {R : Q → Type} {M : Model Q R} {RG : G → Type} (t : Tariff Q K)
    (A : M.Adv G RG α) (n : ℕ) : Prop := Runs (M.tariff t fun _ => 0) none A n

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}
  (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R)

/-- The typed answer determines all the strings of the query. -/
def Stream (q : (C.seeding N).Q) : Prop := Subsingleton (β.Rest q)

/-- A query of the client's proof. -/
def IsCl : (C.seeding N).Q → Prop | .inl (.inr (.inl _)) => True | _ => False

open Classical in
/-- Streams in `p` are classes. With `lite`, strings of the client's proof and those that encode nothing are idle. -/
noncomputable def strTariff (p : (C.seeding N).Q → Prop) (lite : Bool) : Tariff Bytes (C.seeding N).Q where
  cls b := ((β.dec b).map (·.1)).filter fun q => Stream β q ∧ p q
  idle b := lite = true ∧ ∀ x, β.dec b = some x → IsCl x.1
  w _ := 1
  e := 1

/-- All streams: for steps in the real world. -/
noncomputable abbrev tAll := strTariff β (fun _ => True) false
/-- Only the streams in `QPrf.passed` are classes, and the strings of the client's proof and those that encode
nothing are idle. -/
noncomputable abbrev tLite := strTariff β (fun q => ¬ IsCl q ∧ QPrf.passed C N q) true

end Sylvanite.Final
