import Sylvanite.Spec.Code.Pw.YardSealedCode
import Sylvanite.Spec.Code.Pw.YardOffCode
import Sylvanite.Spec.Passwords.YardSealedOffline
/-! Secrecy of data keys with offline search, on code/pw. -/
open Aeneas Aeneas.Std sylvanite_pw ENNReal

namespace Sylvanite.Impl.Pw.YardPlay
open Sylvanite.Pw Sylvanite.Pw.Yard Final Final.Model Code
variable [Pw.Raid.Channel] (X : Setting) {M : Model Bytes H} (N : M.Slices)

/-- `onKept` with the counts of `keptOff`. -/
noncomputable def onKeptOff {α} (rates tenant tested real)
    (win : ∀ {K St SK}, α → Raid.Site K St SK → Option (Raid.Site K St SK) → Prop) (O : Bytes → Block) :=
  (onKept X rates tenant tested real win O).charged
    (fun m s => ({ s.1 with site.book.corrupt := s.1.site.book.corrupt.map (Prod.map id (· + m)) }, s.2)) Op.toll

noncomputable def onSealedOff (rates tenant tested off g p real) := onKeptOff X rates tenant tested real fun (x : Bool) b f =>
  x ∧ b.Fair off g g p ∧ f = none

variable (o : Oprf M (Option Bool)) (work : Budget → ℕ) (μ δ : ℕ → ℕ → ℝ≥0∞)

/-- `Yard.SealedOff` on the code, for tenants below 2^20 bytes. -/
def SealedOffOnCode : Prop := ∀ rates (tenant : Bytes) tested off g p A b T O, tenant.length < 2 ^ 20 → o.Covers Op.weights b T A →
  let c := onSealedOff X rates tenant tested off g p
  let G := sealedOff X.shapes (ratesV rates) tenant tested off g p
  let A' := (c false O).clip A
  let b' := b.aided 2 8
  gap (wins N (c false) A) (wins N (c true) A) ≤ p + μ g (work b') + o.at' Op.weights b T (G false) A' +
    o.at' Op.weights b T (G true) A' + δ b'.calls (work b') + 2 * δ 0 (work b')

end Sylvanite.Impl.Pw.YardPlay
