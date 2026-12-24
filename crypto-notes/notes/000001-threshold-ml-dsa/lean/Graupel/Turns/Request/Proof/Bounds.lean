import Graupel.Turns.Request.Proof.Transfer
import Graupel.Main
/-! # Graupel on request: the bounds, from those on Graupel -/
noncomputable section
namespace Graupel.OnRequest
open Classical Finset Function Common Common.Threshold

variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {α : Type} {qH M q d h : ℕ}
theorem Bounded.relay {A : Player F T N α} (b : Bounded F T N A qH M) (x) :
    Law.Calls Move.isOracle (relay F T N A x) qH ∧ Law.Calls (!Move.isOracle ·) (relay F T N A x) M :=
  let c := (relays_hold _ _ α _ _ (rule F T N)).2
  ⟨(c.1 A qH fun _ => True).1 (fun x => (b x).1) x, c.2.2 A M (fun x => (b x).2) x⟩
theorem leaves_relay {A : Player F T N α} {P : α → Prop} (b : ∀ x, Leaves P (A x)) (x) : Leaves P (relay F T N A x) :=
  ((relays_hold _ _ α _ _ (rule F T N)).2.1 A 0 P).2.2 b x
theorem unforgeable_holds : Unforgeable := fun E F T N C ε A qH M a b c e r u =>
  ((transfers_hold E F T N C).1 _ A).trans_le (Graupel.unforgeable E F T N C ε _ qH M a b c e r u.relay)
theorem atLocks_holds : UnforgeableAtLocks := fun E F T N C ε A qH M a b c e r u =>
  ((transfers_hold E F T N C).1 _ A).trans_le (Graupel.unforgeable_at_last_message E F T N C ε _ qH M a b c e r u.relay)
theorem oneMore_holds : OneMoreUnforgeable := fun E F T N C ε A qH M a b c e r u n l =>
  ((transfers_hold E F T N C).2.1 A).trans_le (Graupel.one_more_unforgeable E F T N C ε _ qH M n a b c e r fun x =>
    ⟨(u.relay x).1, (u.relay x).2, leaves_relay l x⟩)
theorem strong_holds : StronglyUnforgeable := fun E F T N C ε A qH M a b c e r u =>
  ((transfers_hold E F T N C).2.2.1 A).trans_le
    (Graupel.strongly_unforgeable_at_last_message E F T N C ε _ qH M a b c e r u.relay)

variable {B : QuantumPlayer F T N α} (u : B.Caps Move.isOracle 1 q d h)
include u
theorem caps_relay : (quantumRelay F T N B).Caps Move.isOracle 1 q d h := ((relays_hold _ _ α _ _ (rule F T N)).2.2.1 B 1 q d h u).1
theorem alike_relay (y) : Alike (relay F T N B.shadow y) ((quantumRelay F T N B).shadow y) :=
  ((relays_hold _ _ α _ _ (rule F T N)).2.2.1 B 1 q d h u).2.1 y
theorem sends_relay (m : ∀ x, Law.Calls (rule F T N).isMessage (B.shadow x) M) (y) :
    Law.Calls (!Move.isOracle ·) ((quantumRelay F T N B).shadow y) M :=
  ((alike_relay u y).calls_iff M).1 ((relays_hold _ _ α _ _ (rule F T N)).2.2.2 _ M m y)
theorem adv_alike (C win) : (Graupel.model F T N).adv (.random Oracle.dist) C win (relay F T N B.shadow) =
    (Graupel.model F T N).adv (.random Oracle.dist) C win (quantumRelay F T N B).shadow :=
  Prog.Same.pr (.left (.right _ fun _ => .serve (.of_alike (alike_relay u _)) _ _) _) _
omit u
theorem quantum_holds : QuantumUnforgeable := fun E F T N C ε _ q d h M a b c e r u m =>
  (((transfers_hold E F T N C).1 _ _).trans (adv_alike u ..)).trans_le
    (Graupel.quantum_unforgeable E F T N C ε _ q d h M a b c e r (caps_relay u) (sends_relay u m))
theorem quantumAtLocks_holds : QuantumUnforgeableAtLocks := fun E F T N C ε _ q d h M a b c e r u m =>
  (((transfers_hold E F T N C).1 _ _).trans (adv_alike u ..)).trans_le
    (Graupel.quantum_unforgeable_at_last_message E F T N C ε _ q d h M a b c e r (caps_relay u) (sends_relay u m))
theorem quantumOneMore_holds : QuantumOneMoreUnforgeable := fun E F T N C ε _ q d h M a b c e r u m n l =>
  (((transfers_hold E F T N C).2.1 _).trans (adv_alike u ..)).trans_le
    (Graupel.quantum_one_more_unforgeable E F T N C ε _ q d h M n a b c e r (caps_relay u) fun x =>
      ⟨sends_relay u m x, ((relays_hold _ _ _ _ _ (rule F T N)).2.2.1 _ 1 q d h u).2.2 _ l x⟩)
theorem quantumStrong_holds : QuantumStronglyUnforgeable := fun E F T N C ε _ q d h M a b c e r u m =>
  (((transfers_hold E F T N C).2.2.1 _).trans (adv_alike u ..)).trans_le
    (Graupel.quantum_strongly_unforgeable_at_last_message E F T N C ε _ q d h M a b c e r (caps_relay u) (sends_relay u m))
end Graupel.OnRequest
