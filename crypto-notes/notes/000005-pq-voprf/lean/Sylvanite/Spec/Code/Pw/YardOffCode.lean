import Sylvanite.Spec.Code.Pw.YardCode
import Sylvanite.Spec.Code.Pw.CrowdOffKit
import Sylvanite.Spec.Passwords.YardOffline
import Sylvanite.Spec.Math.Passwords.Yard.Defs
import Sylvanite.Spec.Math.Passwords.InstCore
import Sylvanite.Spec.Math.Passwords.RaidMain
/-! The raid on the whole web server with offline search, played by code/pw. -/
open Aeneas Aeneas.Std sylvanite_pw ENNReal

namespace Sylvanite.Impl.Pw.YardPlay
open Sylvanite.Pw Sylvanite.Pw.Yard Final Final.Model Code
variable [Pw.Raid.Channel] (X : Setting) {M : Model Bytes H} (N : M.Slices)

/-- `onYard` with the counts of `yardOff`. -/
noncomputable def onYardOff {α} (rates tenant)
    (win : ∀ {K St SK}, α → Raid.Site K St SK → Option (Raid.Site K St SK) → Prop) (O : Bytes → Block) :=
  (onYard X rates tenant win O).charged
    (fun m s => { s with site.book.corrupt := s.site.book.corrupt.map (Prod.map id (· + m)) }) Op.toll

noncomputable def onGuessingOff (rates tenant off g p) := onYardOff X rates tenant fun (x : Bytes) b f =>
  b.pw.map Prod.snd = some x ∧ b.Fair off g (g + 1) p ∧ f = none
noncomputable def onForgingOff (rates tenant off g p) :=
  onYardOff X rates tenant fun (_ : Unit) _ f => ∃ b ∈ f, b.Fair off g g p

variable (o : Oprf M (Option Bool)) (work : Budget → ℕ) (μ δ : ℕ → ℕ → ℝ≥0∞)

/-- `Yard.RaidedOff` on the code, for tenants below 2^20 bytes. -/
structure RaidedOffOnCode : Prop where
  guessing : ∀ rates (tenant : Bytes) off g p A b T O, tenant.length < 2 ^ 20 → o.Covers Op.weights b T A →
    let c := onGuessingOff X rates tenant off g p
    let b' := b.aided 2 8
    wins N c A ≤ p + μ (g + 1) (work b') +
      o.at' Op.weights b T (guessingOff X.shapes (ratesV rates) tenant off g p) ((c O).clip A) +
      δ b'.calls (work b') + δ 0 (work b')
  forging : ∀ rates (tenant : Bytes) off g p A b T O, tenant.length < 2 ^ 20 → o.Covers Op.weights b T A →
    let c := onForgingOff X rates tenant off g p
    let b' := b.aided 2 8
    wins N c A ≤ p + μ g (work b') +
      o.at' Op.weights b T (forgingOff X.shapes (ratesV rates) tenant off g p) ((c O).clip A) +
      δ b'.calls (work b') + δ 0 (work b')

end Sylvanite.Impl.Pw.YardPlay
