import Rime.Estimates.Proof.Statement.Terms
import Rime.Estimates.Repair.Proof.MsisSpec
import Rime.Estimates.Repair.Proof.OverTerms
import Rime.Estimates.Repair.Proof.ShownPlan
/-! # Suites 7 and 11: the terms of the bound

The bound nests six stages: repair (the layer toStill), key generation, the layer toShown, which computes all
estimates from the bare ones and passes to a masked signer on the residual, that signer's sessions, the box of
attempts, and the ideal box (Rest.Core.endBound). Each layer runs the program that the one before makes of the
adversary. The terms are not those of proofs/rime-variants.md, and neither form implies the other. IND-CCA enters N² Q_run
times in each run, and once for each key of repair and each message under it. No factor 1/p_pass appears, since each
row has T < N. -/
noncomputable section
namespace Rime.Estimates.Repair.Bound
open Rime.Estimates.Bound
variable [Caps]
open Classical Finset Shared.Games Common Rime.Estimates.Repair.Keygen
export Rime.Estimates.Bound (Choice Choice.Ok Fit Clause)
/-- A route through key generation: the solvers and the last layer, the calls for one oracle call (width), the own calls
of a step (own), the data that a call reads with their cap, and the condition on codes. The claims have content only
at a named route. -/
structure Route where
  (S : Solvers) (width : Setting → ℕ) (own : Setting → ℕ → ℕ) (Data : Setting → Type)
  (data : ∀ {G} (T : Signer G) C' ld, (S.bottom T C' ld).σ → Data G) (fits : ∀ {G}, Party G → Data G → Prop) (codes : Clause)
/-- The route in which a call at ρ tests the digests of the corrupt coins, at the cost of up to max(2, f + 1) calls for f
corrupt parties. -/
def tested : Route := ⟨solvers, width, fun G w => work G w * (work G w + width G + 1), Data,
  fun T _ _ (s : Last T) => s.1.data, fun ld d => d.Fits ld, fun _ _ _ => True⟩
variable (p : Route)
/-- The bound for a signer whose step makes at most w calls, where rest bounds the weak and the released win after key
generation. The strong win adds MSIS in each run. -/
def whole {G : Setting} (T : Signer G) (w : ℕ) (c : Win) (C' : PieceSet G) (ld : Party G) (A : Attacker T) (v : Gains) (N : ℕ)
    (rest : (weak : Bool) → (Dealt.Input G → Prog (Dealt.Call T) Dealt.Call.Reply Dealt.Output) → Gains → ℕ → ℝ) : ℝ :=
  p.S.terms T c C' ld w A v N fun r => let B := (p.S.toDealt T C' ld r).run A
    rest (c = .weak) B (v.under (max · (p.width G)) ((w + 1) * (N + 2))) (N + 2) +
      if c = .strong then Strong.msis ((Sess.toMsis T C').run B) else 0
open Rime.Estimates.Rest.Share
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (x : Choice)
export Rime.Estimates.Bound (masked)
/-- The right side for the win c. -/
def termsFlags (c : Win) (ld : Fin ρ.n) (A : Attacker (Masked.signer ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  whole p (Masked.signer ρ W) (Rest.Share.work ρ) c C' ld A v N fun weak B v N =>
    masked C' x weak ((Shown.toShown C').run B) (v.under (max · 1) (8 * (N + 2))) N
end Rime.Estimates.Repair.Bound
