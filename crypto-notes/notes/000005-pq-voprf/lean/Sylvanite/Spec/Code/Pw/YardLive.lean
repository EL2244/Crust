import Sylvanite.Spec.Code.Pw.YardLiveKit
import Sylvanite.Spec.Code.Pw.YardCode
/-! The games of Spec/Passwords/YardLive on code/pw/src/porter.rs, and the claims as bounds on that code. -/
open Aeneas Aeneas.Std sylvanite_pw ENNReal

namespace Sylvanite.Impl.Pw.YardPlay
open Sylvanite.Pw Sylvanite.Pw.Yard Final Final.Model Code
variable [Pw.Raid.Channel]

section
variable [sylvanite_core.Hasher] {η K St SK : Type} (I : host.Host η K St SK) (ans : ∀ q : Call K St SK, η → q.Ans × η)
  (rates : Array quota.Rate 2#usize) (tenant : Bytes) (firm : Bool)

/-- `Yard.failing`: the notes read the code's state through `State.view`. -/
noncomputable def failing : CodeGame η Op Op.Ans Unit :=
  (yard I ans rates tenant fun _ _ _ => false).watch {} (fun q a s s' n => Notes.after firm n s.view s'.view q a) Notes.failed

def seen (s : State K St SK × Notes) : Yard.State K St SK × Notes := (s.1.view, s.2)

variable (shape : Bytes → Option Pw.Shape)
open Classical in
noncomputable def heeded : CodeGame η Op Op.Ans Unit :=
  (failing I ans rates tenant firm).watch false
    (fun q a s s' x => x || decide ((eye shape (ratesV rates) tenant firm).snub q a (seen s) (seen s'))) id

noncomputable def live (r : Rate) (u t₀ t₁ : ℕ) : CodeGame η (Timed Op u t₀ t₁) (·.1.Ans) Unit :=
  ((failing I ans rates tenant firm).kept r u t₀ t₁).live (K := K) (St := St) (SK := SK)
    (eye shape (ratesV rates) tenant firm) r (seen ·.2)

end

variable (X : Setting) {M : Model Bytes H} (N : M.Slices) (firm : Bool) (rate : quota.Rate) (u t₀ t₁ : ℕ)

noncomputable def onHeeded (rates tenant) (O : Bytes → Block) :=
  @heeded _ (X.hs O).toHasher _ _ _ _ (X.host O) ((X.coins O).ans X.hard) rates tenant firm X.shapes
noncomputable def onLive (rates tenant) (O : Bytes → Block) :=
  @live _ (X.hs O).toHasher _ _ _ _ (X.host O) ((X.coins O).ans X.hard) rates tenant firm X.shapes (rateV rate) u t₀ t₁

variable {tenant : Bytes} (rates)
variable (o : Oprf M (Option Bool)) (δ : Budget → ℝ≥0∞) (o' : Oprf M (Option Bool))

/-- `Yard.Sure` on the code, which plays both games and never crashes, for tenants below 2^20 bytes. -/
structure SureOnCode : Prop where
  heeded : ∀ rates (tenant : Bytes), tenant.length < 2 ^ 20 →
    let e := eye X.shapes (ratesV rates) tenant firm
    let c := onHeeded X firm rates tenant
    X.Same N c e.heeded ∧ ∀ A b T O, o.Covers Op.weights b T A →
      wins N c A ≤ o.at' Op.weights b T e.heeded ((c O).clip A) + δ b
  live : ∀ rates (tenant : Bytes), tenant.length < 2 ^ 20 →
    let c := onLive X firm rate u t₀ t₁ rates tenant
    LiveOnCode X N (eye X.shapes (ratesV rates) tenant firm) (rateV rate) (keeper (rateV rate) u t₀ t₁) o' Op.weights δ c
      fun O => (c O).clip

end Sylvanite.Impl.Pw.YardPlay
