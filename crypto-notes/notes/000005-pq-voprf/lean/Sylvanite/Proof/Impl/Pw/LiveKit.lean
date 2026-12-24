import Sylvanite.Spec.Code.Pw.LiveKit
import Sylvanite.Proof.Impl.Pw.LimitPlay
import Sylvanite.Proof.Impl.Pw.Joined
import Sylvanite.Proof.Math.Passwords.LiveLin
/-! Code games with the record of Spec/Passwords/Live.lean. -/
open Aeneas Aeneas.Std ENNReal
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Sylvanite.Pw.Limit Final Code
variable {η G ω K St SK : Type} {RG : G → Type}

theorem Follows.watch {ans : ∀ q : Call K St SK, η → q.Ans × η} {c : CodeGame η G RG Unit} {g : Game G RG Unit} {R}
    (h : Follows ans c g R) {w₀ : ω} {n note alarm}
    (e : ∀ q a s s' t t' x, R s t → R s' t' → n q a s s' x = note q a t t' x) :
    Follows ans (c.watch w₀ n alarm) (g.watch w₀ note alarm) fun s t => R s.1 t.1 ∧ s.2 = t.2 where
  init := h.init.map fun _ _ x => ⟨x, rfl⟩
  step := by
    rintro q ⟨s, x⟩ ⟨t, _⟩ hq ⟨y, rfl⟩
    exact @Step.map .closed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (h.step q s t hq y) (by rintro ⟨a, s'⟩ ⟨_, t'⟩ ⟨rfl, z⟩; exact ⟨rfl, z, e _ _ _ _ _ _ _ y z⟩)
  tick n _ _ x := ⟨h.tick n _ _ x.1, x.2⟩
  judge a _ _ x := by simp only [CodeGame.watch, Game.watch, h.judge a _ _ x.1, x.2]

theorem Follows.live {ans : ∀ q : Call K St SK, η → q.Ans × η} {g : Game G RG Unit} {u t₀ t₁} {F} {e : Eye g} {r}
    {c : CodeGame η (Timed G u t₀ t₁) (fun q => RG q.1) Unit} {R} (h : Follows ans c (g.through F) R) {view}
    (v : ∀ s t, R s t → view s = t.2) : ∃ R, Follows ans (c.live e r view) (e.live r F) R :=
  ⟨_, h.watch fun q a s s' t t' x y z => by rw [v _ _ y, v _ _ z]⟩

variable (X : Setting) {M : Model Bytes H} (N : M.Slices) {g : Game G RG Unit} (e : Eye g) (r : Rate) {u t₀ t₁ : ℕ}
  (F : Front G RG (Timed G u t₀ t₁) fun q => RG q.1) (o : Oprf M (Option Bool)) (w : Weights G) (δ : Budget → ℝ≥0∞)
  (cg : (Bytes → Block) → CodeGame (Bytes × List (Option Bool)) (Timed G u t₀ t₁) (fun q => RG q.1) Unit)
  (cut : (Bytes → Block) → ∀ {M : Model Bytes H}, Adv M (Option Bool) (Timed G u t₀ t₁) (fun q => RG q.1) Unit →
    Adv M (Option Bool) (Timed G u t₀ t₁) (fun q => RG q.1) Unit)

variable {X N e r F o w δ cg cut} in
theorem liveOnCode (s : X.Alike N cg (e.live r F) cut) (c : ∀ O (A : Adv M _ _ _ Unit) v n, A.Cost v n → (cut O A).Cost v n)
    (h : e.Live r X.played o w δ F) : LiveOnCode X N e r F o w δ cg cut :=
  ⟨s, fun A b T O z => ((s A).1 O true).trans_le (h _ b T (covers_of (c O A _ _) z))⟩

end Sylvanite.Impl.Pw
