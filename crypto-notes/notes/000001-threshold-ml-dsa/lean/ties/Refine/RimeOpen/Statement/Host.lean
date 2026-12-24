import Refine.RimeOpen.Statement.Fair
import Refine.Rime.Statement.Host
/-! # The call for two signers that notes silence

Statement/Judge and Statement/Fair speak of pair_request. Host.Notes says that request_pair of the session, which the public coordinator calls, gives the
same result, and here the clauses on sparing and on the empty value carry to it. -/
noncomputable section
namespace Rime.Tie.OpenTie
open Classical Aeneas Aeneas.Std Result Rust rime Rime.Encoding
open Common hiding fixed
/-- Where Fair holds, the call spares party i on its own value, on an empty value, on the value of another and after silence, and the session
stays one of which Fair speaks. Where Judges holds, an empty value at the step of the call names nobody and makes its signer silent. -/
def Requests : Prop := ∀ [rime.Ext] (φ : Fns) (ℓ : Line) (κ : Caps (rowOf ℓ).n),
  (∀ x y i (S : SignerSet (G φ κ)), Fair x y i S → ∀ z (l : U16) (q b : Slice U8), Room q.length →
    (∀ w m, Seated x y i S z (.reveal w m) → bytes b.val = m → l.val = i.val + 1 →
      host.OpenSession.request_pair z y l q b ⦃ r z' => Spared r i ∧ Seated x y i S z' (.reveal w m) ⦄) ∧
    ∀ a, Begun y i S z a → b.val = [] ∨ l.val ≠ i.val + 1 ∨ a = true →
      host.OpenSession.request_pair z y l q b ⦃ r z' => Spared r i ∧ ∃ a', Begun y i S z' a' ⦄) ∧
  ∀ (O : Oracles φ κ) g J y, Judges O g J y → ∀ x t (own : U16) (b c : Slice U8), J x t → Room b.length → ℓ.t = 2 → t.step = 2 →
    ∀ j ∈ t.S.1, own.val = j.val + 1 → c.val = [] →
      host.OpenSession.request_pair x y own b c ⦃ r x' => Refuses r .nobody ∧ J x' { t with quiet := t.quiet ∪ {j} } ⦄
end Rime.Tie.OpenTie
