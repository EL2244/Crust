import SeedEngine.Proof.HonestPromiseTop
import SeedEngine.Statement.Secrecy
/-! The points of a first pass stand in the log, before anything that follows a pass. -/
noncomputable section
namespace SeedEngine.Proof.Promise
open Common Finset Function Classical Setting
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {l : G.Log} {s s' : G.Func}

/-- The call that named the points of each first pass. -/
def Pointed (X : G.Profile) (l : G.Log) (s : G.Func) : Prop := ∀ rid B g z, s.records rid = some B → B.first = some (g, z) →
  ∃ (i : G.H) (n : ℕ) (e got : _) (l₁ l₂ : G.Log), l = l₁ ++ ⟨.inr (.judge i n (some (g, e, got, z))), ()⟩ :: l₂ ∧
    (∃ x a, l₂.Started i n x a rid) ∧ l₂.Unseen X rid g

theorem unseen (h : Inv X l s) (k : Reads X l s) {rid B g} (b : s.records rid = some B) (f : B.first = none) (m : s.made g = none) :
    l.Unseen X rid g := by
  have no : ∀ C, ¬ Closed s rid C := fun C ⟨B', b', e, d⟩ => by
    obtain rfl := Option.some.inj (b.symm.trans b')
    subst e
    simp [strip, f] at d
  refine ⟨fun j out p => ?_, fun j n x a r st d => ?_, fun rid' y t c q r e => ?_⟩
  · obtain ⟨C, -, -, -, -, c, -⟩ := h.passed p
    exact no C c
  · obtain ⟨y, e1, e2, -⟩ := k.peek j n true r d
    obtain ⟨x', a', -, s1, -⟩ := k.went _ _ _ e1
    obtain ⟨C, c⟩ := e2 rfl
    exact no C (k.one _ _ _ _ _ _ _ _ st s1 ▸ c)
  · obtain ⟨B', b', rfl⟩ := h.names q
    obtain ⟨ad, r⟩ := Option.isSome_iff_exists.1 r
    obtain ⟨C, z, -, -, -, ⟨B₀, b₀, rfl, -⟩, f₀, -⟩ := (h.each _ _ b').reads t c ad r
    have := ((h.each _ _ b₀).first _ _ f₀).1
    simp [e, m] at this

theorem Pointed.move (h : Inv X l s) (k : Reads X l s) (p : Pointed X l s) {T c a} (m : Move X M s T c a s') :
    Pointed X (⟨c, a⟩ :: l) s' := by
  have old : ∀ {rid B g z}, s.records rid = some B → B.first = some (g, z) → ∃ (i : G.H) (n : ℕ) (e got : _) (l₁ l₂ : G.Log),
      (⟨c, a⟩ :: l : G.Log) = l₁ ++ ⟨.inr (.judge i n (some (g, e, got, z))), ()⟩ :: l₂ ∧
        (∃ x a, l₂.Started i n x a rid) ∧ l₂.Unseen X rid g := fun b f =>
    let ⟨i, n, e, got, l₁, l₂, w, r⟩ := p _ _ _ _ b f
    ⟨i, n, e, got, _ :: l₁, l₂, congrArg _ w, r⟩
  have upd : ∀ {n B B₁}, s.records n = some B → s'.records = update s.records n (some B₁) → B₁.first = B.first →
      Pointed X (⟨c, a⟩ :: l) s' := fun b r f rid C g z d w => by
    rw [r] at d
    rcases update_cases d with ⟨rfl, rfl⟩ | ⟨-, d⟩
    exacts [old b (f ▸ w), old d w]
  cases m with
  | start i x b y n B _ _ _ hB =>
    rcases hB with hB | ⟨-, rfl⟩
    · exact upd hB rfl rfl
    · intro rid C g z d w
      rcases update_cases d with ⟨rfl, rfl⟩ | ⟨-, d⟩
      · cases w
      · exact old d w
  | name n e B hB => exact upd hB rfl rfl
  | enter i n e offset g r B x y u _ _ hB => exact upd hB rfl rfl
  | spoil n B hB => exact upd hB rfl rfl
  | pass i n g e got y rid r B x h1 hB _ _ h5 =>
    rcases Option.eq_none_or_eq_some B.first with f | ⟨w, f⟩
    · intro rid' C g' z d w
      rcases update_cases d with ⟨rfl, rfl⟩ | ⟨-, d⟩
      · obtain ⟨rfl, rfl⟩ : g = g' ∧ y = z := by simpa [f] using w
        exact ⟨i, n, e, got, [], l, rfl, h.back _ _ _ (.inr ⟨r, h1⟩), unseen h k hB f (by simpa [f] using h5)⟩
      · exact old d w
    · refine upd hB rfl ?_
      have : w.1 = g := by simpa [f] using h5
      simp [f, ← this]
  | _ => exact fun _ _ _ _ => old

end SeedEngine.Proof.Promise
