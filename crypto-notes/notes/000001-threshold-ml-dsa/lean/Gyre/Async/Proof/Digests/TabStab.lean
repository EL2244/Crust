import Gyre.Async.Proof.Keys.CoverStab
import Gyre.Async.Proof.Keys.CoverText
import Gyre.Async.Statement.Game.Digests
open Gyre.Async.Fallback Gyre.Async.Game Common Common.Coin
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Digests
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Rename Gyre.Async.Base.Cover Gyre.Async.Base.CoverRun Gyre.Async.Coupling.Cover Classical Filter
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L)

section Near
variable {T : Type} {m : Filter T} {t₀ : T}
theorem field_loc {X : Type} (sid : X → Sid ℕ (V L)) {τ : T → X → V L} (h : ∀ x, Loc m t₀ fun t => τ t x) (x) :
    Loc m t₀ fun t => inField sid (τ t) x := (h x).comp fun v c => (onto L (degree (sid x).committee) (v c) : L)
theorem plain_loc {τ : T → Place (V L) → V L} (h : ∀ x, Loc m t₀ fun t => τ t x) (x) :
    Loc m t₀ fun t => plain (τ t) x := by
  cases x <;> first | exact h _ | exact .const _
end Near

variable (H : Bytes → Common.Out)
theorem encrypted_reads (u x σ) : Reads₅ fun τ υ (ς : SaltName (V L) → ℕ) π (_ : Unit → Unit) =>
    reply p H τ υ ς ((p.game u H τ υ π).step .none) x σ := by
  intro T m t₀ τ υ ς π e h1 h2 h3 h4 _
  have h5 : ∀ _ : T, H = H := fun _ => rfl
  have old := fun x => reply_loc p u (H := fun _ => H) h1 h2 h3 h4 h5 x σ
  match x with
  | .old (.act a) =>
    exact (Loc.bind (.const (named p (p.hide σ).procs a)) fun a => move_loc p u (H := fun _ => H) h1 h2 h3 h4 h5 a σ).comp
      fun σ' => (σ'.map fun σ' => cover p (p.hide σ'), σ'.getD σ)
  | .old (.hash x) => exact old (.old (.hash (onPlace (behind p σ.procs) x)))
  | .old (.guess s b i l h x) =>
    have := (old (.old (.guess s b i l h x))).comp fun r => (decide (Few p s) && r.1, σ)
    simpa only [reply, Setup.reply, Bool.decide_and] using this
  | .old (.fips x) => exact old (.old (.fips x))
  | .mul x => exact (h2 _).comp (·, σ)
  | .salt x v => exact old (.salt x v)

variable [Fintype L] (Ex : Game.Rho → Arith.Mat) (𝒜 : Adv L) (test : Test)
theorem real_stab : Stab atTop fun S => real p H Ex S 𝒜 test := by
  unfold real
  refine (Stab.const _).bind fun B => (Stab.const _).bind fun g => ?_
  simp only [unif_U]
  let u : Public := (B, g, Ex)
  let Q τ υ (ς : SaltName (V L) → Fin (2 ^ 256)) π : Coin.P Bool :=
    (𝒜 u).serve (fun x σ => pure (reply p H (plain (inField sidOf τ)) (inField (·.s) υ) (fun x => (ς x).val)
      ((p.game u H (plain (inField sidOf τ)) (inField (·.s) υ) π).step .none) x σ)) .init >>=
      fun r => test (fun x => pure (H x)) (p.keysIn u (p.game u H (plain (inField sidOf τ)) (inField (·.s) υ) π) r.2) r.1
  obtain ⟨S₁, S₂, S₃, S₄, S₅, hQ⟩ := uniform₅ (Q := fun τ υ ς π (_ : Unit → Unit) => Q τ υ ς π)
    fun T m t₀ a b c d e h₁ h₂ h₃ h₄ h₅ => bind_loc' (pure_serve_loc (fun x σ => encrypted_reads p H u x σ T m t₀ _ _
      (fun t x => (c t x).val) d e (plain_loc (field_loc _ h₁)) (field_loc _ h₂) (fun x => (h₃ x).comp Fin.val) h₄ h₅) _ _) fun r =>
      (keysIn_loc p u (H := fun _ => H) (plain_loc (field_loc _ h₁)) (field_loc _ h₂) h₄ (fun _ => rfl) r.2).comp
        fun ks => test (fun x => pure (H x)) ks r.1
  exact Cover.drawn₄ (grows (L := L)).h grows.m grows.r grows.p (Q := Q) S₁ S₂ S₃ S₄
    fun a a' b b' c c' d d' e₁ e₂ e₃ e₄ => hQ _ _ _ _ _ _ _ _ id id e₁ e₂ e₃ e₄ fun _ _ => rfl
theorem open_stab : Stab atTop fun S => p.real H Ex S 𝒜 test := by
  unfold Setup.real Setup.run
  refine (Stab.const _).bind fun B => (Stab.const _).bind fun g => ?_
  simp only [unif_U]
  let u : Public := (B, g, Ex)
  let Q τ υ (ς : SaltName (V L) → Fin (2 ^ 256)) π : Coin.P Bool :=
    (𝒜 u).serve (fun x σ => pure (p.reply H (inField sidOf τ) (inField (·.s) υ) (fun x => (ς x).val)
      ((p.game u H (inField sidOf τ) (inField (·.s) υ) π).step .none) x σ)) .init >>=
      fun r => test (fun x => pure (H x)) (p.keysIn u (p.game u H (inField sidOf τ) (inField (·.s) υ) π) r.2) r.1
  obtain ⟨S₁, S₂, S₃, S₄, S₅, hQ⟩ := uniform₅ (Q := fun τ υ ς π (_ : Unit → Unit) => Q τ υ ς π)
    fun T m t₀ a b c d e h₁ h₂ h₃ h₄ h₅ => bind_loc' (pure_serve_loc (fun x σ => reply_loc p u (H := fun _ => H)
      (field_loc _ h₁) (field_loc _ h₂) (fun x => (h₃ x).comp Fin.val) h₄ (fun _ => rfl) x σ) _ _) fun r =>
      (keysIn_loc p u (H := fun _ => H) (field_loc _ h₁) (field_loc _ h₂) h₄ (fun _ => rfl) r.2).comp
        fun ks => test (fun x => pure (H x)) ks r.1
  exact Cover.drawn₄ (grows (L := L)).h grows.m grows.r grows.p (Q := Q) S₁ S₂ S₃ S₄
    fun a a' b b' c c' d d' e₁ e₂ e₃ e₄ => hQ _ _ _ _ _ _ _ _ id id e₁ e₂ e₃ e₄ fun _ _ => rfl
end Gyre.Async.Digests
