import Sylvanite.Proof.Math.SuiteFacts
import Sylvanite.Proof.Math.Uc.KeyUnique
import Sylvanite.Proof.Math.Protocol.Instances
import Sylvanite.Proof.Math.Privacy.Suites
/-! In each suite a public key fixes its PRF key, except for a fraction 2^-2048 of the matrices A. -/
open ENNReal
namespace Sylvanite.Suites
open Suite Params

set_option maxRecDepth 4000 in
protected theorem _root_.Sylvanite.SuiteId.noShort (s : SuiteId) : s.suite.KeyBound s.priv.Good
    (NoShort (P := s.P) (4 * s.priv.F0)) (2 ^ 2048)⁻¹ where
  unique _ _ _ hA e g e' g' :=
    have : Nonempty (Fin s.P.m) := ⟨⟨0, by cases s <;> decide⟩⟩
    key_eq_of_noShort (P := s.P) hA (by
      cases s
      exacts [by rw [show Neg.nsq SuiteId.P192T.P.t = _ from nsq_t256]; decide +kernel,
        by rw [show Neg.nsq SuiteId.V192.P.t = _ from nsq_t64]; decide +kernel,
        by rw [show Neg.nsq SuiteId.V192T.P.t = _ from nsq_t64]; decide +kernel,
        by rw [show Neg.nsq SuiteId.B192.P.t = _ from nsq_t64]; decide +kernel]) e e' g g'
  rare :=
    have : IsDomain s.P.Rz := by cases s; exacts [Neg.isDomain 8, Neg.isDomain 9, Neg.isDomain 9, Neg.isDomain 9]
    (s.expands.pr_le _).trans ((Pr_not_noShort (P := s.P) (B := Nat.sqrt (4 * s.priv.F0) + 1) (by cases s <;> decide +kernel)
      (by cases s <;> decide +kernel)).trans
      (ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two (by cases s <;> decide +kernel))))

end Sylvanite.Suites
