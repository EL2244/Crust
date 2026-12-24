import Sylvanite.Spec.Code.Pw.YardCode
import Sylvanite.Spec.Code.Pw.JoinedMore
import Sylvanite.Spec.Passwords.YardQuota
import Sylvanite.Spec.Passwords.RaidQuota
/-! The games of Spec/Passwords/YardQuota with code/pw/src/porter.rs as the web server. -/
open Aeneas Aeneas.Std sylvanite_pw

namespace Sylvanite.Impl.Pw.YardPlay
open Sylvanite.Pw Sylvanite.Pw.Yard Final Final.Model Code
variable [Pw.Raid.Channel]

section
variable [sylvanite_core.Hasher] {η K St SK : Type} (I : host.Host η K St SK) (ans : ∀ q : Call K St SK, η → q.Ans × η)

def State.foreign (s : State K St SK) (a : Bytes) : Bool :=
  (s.records a).isSome && (s.records a).map bV ∉ s.past.map (·.2.1.map bV)

noncomputable def overdrawing (rates : Array quota.Rate 2#usize) (tenant : Bytes) : CodeGame η Op Op.Ans Unit :=
  let g := yard I ans rates tenant fun (_ : Unit) _ _ => false
  { g with
    σ := State K St SK × ℕ
    init := pure ({}, 0)
    step := fun q s => (State.step I ans rates tenant q s.1).map ((fun o => (o.1, o.2, s.2 + q.brings s.1.foreign)) <$> ·)
    tick := fun _ s => s
    judge := fun _ s => by classical exact decide (Overdrawn (ratesV rates) s.2 s.1.site.view) }
end

variable (X : Setting) {M : Model Bytes H} (N : M.Slices)

noncomputable def onOverdrawing (rates : Array quota.Rate 2#usize) (tenant : Bytes) (O : Bytes → Block) :=
  @overdrawing _ (X.hs O).toHasher _ _ _ _ (X.host O) ((X.coins O).ans X.hard) rates tenant

/-- For tenants below 2^20 bytes, the code plays `Yard.overdrawing`, and under every hash function the game is not won. -/
def Thrifty : Prop := ∀ rates (tenant : Bytes), tenant.length < 2 ^ 20 →
  X.Same N (onOverdrawing X rates tenant) (Yard.overdrawing X.shapes (ratesV rates) tenant) ∧
  ∀ A, Never N (onOverdrawing X rates tenant) A

open Classical in
noncomputable def onDraining (rates : Array quota.Rate 2#usize) (tenant : Bytes) (n j t₀ t₁ : ℕ) (p : ENNReal) (O : Bytes → Block) :
    CodeGame (Bytes × List (Option Bool)) Op Op.Ans Bytes :=
  { onOverdrawing X rates tenant O with
    judge := fun x s => decide (Drains (ratesV rates) n j t₀ t₁ p x s.1.site.view s.1.first s.2) }

/-- For tenants below 2^20 bytes, the code plays `Yard.draining`, and the quota bounds the guesses: for times `t₀`, `t₁` in the
window of the rates, a win is at most as likely as guessing with `n` allowances and `j` tries. -/
def Drained : Prop := ∀ rates (tenant : Bytes) n j t₀ t₁ p, tenant.length < 2 ^ 20 →
  X.Same N (onDraining X rates tenant n j t₀ t₁ p) (draining X.shapes (ratesV rates) tenant n j t₀ t₁ p) ∧
  ∀ A, Window (ratesV rates) t₀ t₁ → wins N (onDraining X rates tenant n j t₀ t₁ p) A ≤
    wins N (onGuessing X rates tenant (n * allowance (ratesV rates) t₀ t₁ + j) p) A

end Sylvanite.Impl.Pw.YardPlay
