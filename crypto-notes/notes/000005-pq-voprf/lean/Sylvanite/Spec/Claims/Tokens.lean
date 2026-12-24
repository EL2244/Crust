import Sylvanite.Spec.Claims.Quantum
import Sylvanite.Spec.Tokens.QLists
/-! The token types of the suites. -/
namespace Sylvanite.Claim
open Final

/-- `k` is the type 0x5300 + `code` in the table of types. -/
def IsType (code : ℕ) (k : Tok.Kind) : Prop := Tok.kinds.find? (·.value == 0x5300 + code) = some k

/-- The two quantum reductions for forgery on lists, without and with direct evaluations and honest sessions. -/
noncomputable def QRow.pair {S : Row} (Q : QRow S) (pk) (π : S.Z.pk.Proof) {Leak} (f : ℕ → Leak) : (Q.thin pk).Pair Leak :=
  ⟨fun _ => S.D.forger f, fun _ => (Q.thin pk).seekOmu Q.T π f⟩

end Sylvanite.Claim
