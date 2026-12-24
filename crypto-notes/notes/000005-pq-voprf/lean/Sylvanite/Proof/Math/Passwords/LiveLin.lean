import Sylvanite.Proof.Math.Passwords.LiveKit
import Sylvanite.Proof.Math.Passwords.BridgeOk
/-! The watched games are linear if the eye does not look at keys or sessions. -/
namespace Sylvanite.Pw
open Final
variable {G G' α ω K St SK : Type} {RG : G → Type} {RG' : G' → Type}

/-- `Game.Linear` with its relation named. -/
structure Game.LinBy (g : Game G RG α) (R : g.σ K St SK → g.σ ℕ ℕ ℕ → Tab K St SK → Prop) : Prop where
  init : Lin R {} g.init g.init
  step : ∀ q s s' T, R s s' T → Lin (fun o o' T' => o.1 = o'.1 ∧ R o.2 o'.2 T') T (g.step q s) (g.step q s')
  tick : ∀ n s s' T, R s s' T → R (g.tick n s) (g.tick n s') T
  judge : ∀ a s s' T, R s s' T → g.judge a s = g.judge a s'

theorem Game.Linear.by' {g : Game G RG α} (h : g.Linear) (K St SK) : ∃ R, g.LinBy (K := K) (St := St) (SK := SK) R :=
  let ⟨R, a, b, c, d⟩ := h K St SK; ⟨R, a, b, c, d⟩
theorem Game.linear_of {g : Game G RG α} (h : ∀ K St SK, ∃ R, g.LinBy (K := K) (St := St) (SK := SK) R) : g.Linear :=
  fun K St SK => let ⟨R, a, b, c, d⟩ := h K St SK; ⟨R, a, b, c, d⟩

namespace Game.LinBy
theorem through {g : Game G RG α} {R} (h : g.LinBy (K := K) (St := St) (SK := SK) R) (F : Front G RG G' RG') :
    (g.through F).LinBy fun s s' T => s.1 = s'.1 ∧ R s.2 s'.2 T where
  init := h.init.bind fun _ _ _ x => .pure ⟨rfl, x⟩
  step := by
    rintro q ⟨w, s⟩ ⟨_, s'⟩ T ⟨rfl, x⟩
    have : ∀ {β} (c : Comp G RG β) s s' T, R s s' T →
        Lin (fun o o' T' => o.1 = o'.1 ∧ R o.2 o'.2 T') T (c.sim g.step s) (c.sim g.step s') := fun c => by
      induction c with
      | pure a => exact fun _ _ _ x => .pure ⟨rfl, x⟩
      | query q k ih => exact fun s s' T x => (h.step q s s' T x).bind (by rintro ⟨a, _⟩ ⟨_, _⟩ _ ⟨rfl, y⟩; exact ih a _ _ _ y)
      | sample p k ih => exact fun s s' T x => .sample p fun b => ih b _ _ _ x
    exact (this _ s s' T x).bind (by rintro ⟨a, _⟩ ⟨_, _⟩ _ ⟨rfl, y⟩; exact .pure ⟨rfl, rfl, y⟩)
  tick n _ _ _ x := ⟨x.1, h.tick n _ _ _ x.2⟩
  judge a _ _ _ x := h.judge a _ _ _ x.2

theorem watch {g : Game G RG Unit} {R} (h : g.LinBy (K := K) (St := St) (SK := SK) R) {w₀ : ω}
    {note : ∀ {K St SK} (q : G), RG q → (s s' : g.σ K St SK) → ω → ω} {alarm}
    (e : ∀ q a s s' t t' T T' x, R s t T → R s' t' T' → note q a s s' x = note q a t t' x) :
    (g.watch w₀ note alarm).LinBy fun s s' T => R s.1 s'.1 T ∧ s.2 = s'.2 where
  init := h.init.bind fun _ _ _ x => .pure ⟨x, rfl⟩
  step := by
    rintro q ⟨s, w⟩ ⟨s', _⟩ T ⟨x, rfl⟩
    exact (h.step q s s' T x).bind (by rintro ⟨a, _⟩ ⟨_, _⟩ _ ⟨rfl, y⟩; exact .pure ⟨rfl, y, e _ _ _ _ _ _ _ _ _ x y⟩)
  tick n _ _ _ x := ⟨h.tick n _ _ _ x.1, x.2⟩
  judge a _ _ _ x := by simp only [Game.watch, h.judge a _ _ _ x.1, x.2]
end Game.LinBy

namespace Eye
variable {g : Game G RG Unit} (e : Eye g)
/-- Related states are read alike. -/
def Fair : Prop := ∀ K St SK, ∃ R, g.LinBy (K := K) (St := St) (SK := SK) R ∧ ∀ q a s s' t t' T T', R s t T → R s' t' T' →
  e.snub q a s s' = e.snub q a t t' ∧ e.lied q a s s' = e.lied q a t t' ∧ e.starved q a s s' = e.starved q a t t'

variable {e}
theorem Fair.heeded (h : e.Fair) : e.heeded.Linear := Game.linear_of fun K St SK =>
  let ⟨_, l, x⟩ := h K St SK
  ⟨_, l.watch fun q a s s' t t' T T' _ y z => by rw [(x q a s s' t t' T T' y z).1]⟩
theorem Fair.live (h : e.Fair) (r) {u t₀ t₁} (F) : (e.live r (u := u) (t₀ := t₀) (t₁ := t₁) F).Linear :=
  Game.linear_of fun K St SK =>
  let ⟨_, l, x⟩ := h K St SK
  ⟨_, (l.through F).watch fun q a s s' t t' T T' _ y z => by
    obtain ⟨a, b, c⟩ := x q.1 a _ _ _ _ T T' y.2 z.2
    unfold note; rw [a, b, c]⟩
end Eye
end Sylvanite.Pw
