import Rime.BoundSessions.Proof.Sessions.SharePlan
import Rime.Proof.HashBytes.Spec
/-! # Bound sessions: the bound in the inner game

The terms of the masked form, with two changes. The distinguisher for F also answers tags and gates, and the term for
two equal draws of fresh bytes counts offers and commitments. -/
open Rime.Constants
noncomputable section
namespace Rime.BoundSessions
open Classical Finset Function Shared.Games Common Rime.Keygen
open Rime.Bound (Choice Fit whole RowsKey Msis AsksKey FlatKey Written atop)
open Common.Hop (Solver Flat)
abbrev Sg (ρ : Row) (W : World ρ.n) := Masked.signer ρ W

namespace Bound
section
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (x : Choice)
/-- The bound on the sessions of the loose signer. -/
def loose (weak : Bool) (B : Share.Player ρ W) (v : Gains) (N : ℕ) : ℝ :=
  let n := Share.mine ρ N; let μ : ℝ := W.qC / 2 ^ 384; let s := ofRow ρ
  let y := Core.Many.bound C' (figMasked ρ x.a) (ec - 1) (fR s x.a s.bmax) x.tries (v.under (max · 2) n)
    ((Share.toSums C').run B) weak
  v.collide 1 n (1 / 2 ^ 512) + (W.qOff + W.qC) ^ 2 / 2 ^ 385 + W.qC ^ 2 / 2 ^ 385 +
    (√(Real.exp (1280 * Share.drawn ρ W * x.b / 2 ^ 116) * y ^ (1 - 1 / x.b : ℝ) + v.factor 1 n (2 ^ 512) +
      v.collide 1 n (1 / 2 ^ 512) + v.hideE 1 n μ) + v.hideX 1 n μ) ^ 2
/-- The bound on bound sessions after key generation. -/
def masked (weak : Bool) (B : Dealt.Input (Masked.setting ρ W) → Prog (Dealt.Call (Sg ρ W)) Dealt.Call.Reply Dealt.Output)
    (v : Gains) (N : ℕ) : ℝ := loose C' x weak ((loosen ρ W).run B) v N
end
/-- Under a key of F, the tag and gate at the counter c are the first 80 bytes of F at purpose 4 and c. -/
def Tags : Prop := ∀ (Q : Type) (R : Q → Type) (F : Prf) (K : Key) c lab,
  Masked.tag (Q := Q) (R := R) (fun u => pure (F.use K u)) c lab = pure ((F K 4 c lab).cut 0 80)
end Bound

namespace Whole
open Rime.Whole
/-- Each row has a world and a wire that meet the premises. -/
def Met : Prop := ∀ ρ ∈ allowed, ∃ W C' ld w, Bound.Fit (G := Masked.setting ρ W) C' ld ∧ WiredMasked (G := Masked.setting ρ W) w
end Whole

end Rime.BoundSessions
