import Sylvanite.Spec.Code.Pw.LimitPlay
import Sylvanite.Spec.Code.Pw.Joined
import Sylvanite.Spec.Passwords.Live
import Sylvanite.Spec.Passwords.Hardening
import Sylvanite.Spec.Passwords.OprfTermsQ
import Sylvanite.Spec.Uc.QWrap
import Sylvanite.Spec.Lemmas.Math.Passwords.HardenOblDefs
import Sylvanite.Spec.Passwords.Uses
import Sylvanite.Spec.Lemmas.Math.Passwords.ArgonDefs
/-! Code games with the record of Spec/Passwords/Live.lean. -/
open Aeneas Aeneas.Std ENNReal
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Sylvanite.Pw.Limit Final Code
variable {η G ω K St SK : Type} {RG : G → Type}

/-- `Game.watch` for code. -/
noncomputable def CodeGame.watch (g : CodeGame η G RG Unit) (w₀ : ω) (note : ∀ q, RG q → (s s' : g.σ) → ω → ω)
    (alarm : ω → Bool) : CodeGame η G RG Unit where
  σ := g.σ × ω
  init := (·, w₀) <$> g.init
  step q s := (g.step q s.1).map (Functor.map fun o => (o.1, o.2, note q o.1 s.1 o.2 s.2))
  tick n s := (g.tick n s.1, s.2)
  judge a s := g.judge a s.1 || alarm s.2
  small := g.small
  refuse := g.refuse

/-- `Eye.live` for code whose state shows the game's through `view`. -/
noncomputable def CodeGame.live {g : Game G RG Unit} {u t₀ t₁} (c : CodeGame η (Timed G u t₀ t₁) (fun q => RG q.1) Unit)
    (e : Eye g) (r : Rate) (view : c.σ → g.σ K St SK) : CodeGame η (Timed G u t₀ t₁) (fun q => RG q.1) Unit :=
  c.watch (fun _ => {}, false) (fun q a s s' => e.note r q a (view s) (view s')) (·.2)

variable (X : Setting) {M : Model Bytes H} (N : M.Slices) {g : Game G RG Unit} (e : Eye g) (r : Rate) {u t₀ t₁ : ℕ}
  (F : Front G RG (Timed G u t₀ t₁) fun q => RG q.1) (o : Oprf M (Option Bool)) (w : Weights G) (δ : Budget → ℝ≥0∞)
  (cg : (Bytes → Block) → CodeGame (Bytes × List (Option Bool)) (Timed G u t₀ t₁) (fun q => RG q.1) Unit)
  (cut : (Bytes → Block) → ∀ {M : Model Bytes H}, Adv M (Option Bool) (Timed G u t₀ t₁) (fun q => RG q.1) Unit →
    Adv M (Option Bool) (Timed G u t₀ t₁) (fun q => RG q.1) Unit)

/-- The code plays `live` against the adversary whose oversized calls are cut, never crashes, and keeps the bound. -/
def LiveOnCode : Prop := X.Alike N cg (e.live r F) cut ∧ ∀ A b T O, o.Covers (w.timed u t₀ t₁) b T A →
  wins N cg A ≤ o.at' w b T e.heeded (F.adv (cut O A)) + δ b

end Sylvanite.Impl.Pw
