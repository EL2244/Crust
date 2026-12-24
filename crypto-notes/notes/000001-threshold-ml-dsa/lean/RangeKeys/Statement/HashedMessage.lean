import RangeKeys.Statement.Hashed
import RangeKeys.Statement.ListsMessage
/-! # Range keys with digests for names: one message for each hold

`Lists.OneMessage` for the game with digests. A forgery there needs more signatures than held requests. Here each held request that the
game counts has `N - 2f` honest approvals of its message under its key, but for a collision of 64 bytes in `H`. The honest places
of a sound list hold distinct identities. -/
noncomputable section
namespace RangeKeys.Hashed
open Common ShortLived RangeKeys.Lists Classical Finset
variable {G : Setting} {B : Book G} {X : Full.Dealing G}

/-- The states of the steps, as a state of the game on lists whose lists are names with their corrupt places. -/
def State.inner (s : State B) : Lists.State (pool B fun _ => ∅) := ⟨fun _ => none, s.steps, s.passed⟩
/-- The steps under one name hold a request of another session. -/
def State.Stray (s : State B) : Prop := ∃ κ S κ' l v, κ' ≠ κ ∧ ((s.steps (B.inner κ S)).1.proc κ' l).req v ≠ none
/-- The chance that two honest parties of a session have one digest for different keys or messages at one index, that a held
request has fewer than `N - 2f` honest approvals, or that a request strays. -/
def mixed (𝒜 : Adversary B X) : ℝ := (lazy Point.law (do
  let a ← sample (unif (Rho × Mat)); let k ← each B.n fun _ => onH G.Γ.keygen
  let y ← ((𝒜 (a, fun j => (k j).1)).serve (host a) .empty).via (below fun j => (k j).2)
  pure ((y.2.inner.Mixed a ∨ y.2.inner.Few a) ∨ y.2.Stray) : Code B X Prop) (fun _ => none) True).toReal
/-- This chance is at most that of a collision. Outside these events, the session of each counted index was opened on the forged
list and terms, `N - 2f` of its honest places approved the forged message under the forged key there, and every party with a key that
holds a request there holds it on this message and key. -/
def OneMessage : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) E w, B.Fit E w →
  (∀ (𝒜 : Adversary B X) (n : ℕ) (v : Gains), Sends Move.isHash 𝒜 n → v.Bounds Move.isHash 𝒜 →
    mixed 𝒜 ≤ v.collide 1 ((2 + (B.n + 1) * w) * (n + 2)) (1 / 2 ^ 512)) ∧
  ∀ (s : State B) a (f : Forgery B), f.L.Sound → ¬ s.inner.Mixed a → ¬ s.inner.Few a → ¬ s.Stray → ∀ x ∈ s.held a f,
    ∃ more, s.opened x.1 = some (f.L, f.terms, more) ∧ let u := (s.steps (B.inner x.1 f.L.bad)).1
      G.N - 2 * G.f ≤ #{j : Party G | j ∉ f.L.bad ∧
        ∃ r t, u.Approved x.1 j x.2 r t ∧ r.msg = f.msg ∧ (PK.of a t).encode = f.pk.encode} ∧
      ∀ l π r t, u.HoldsRequest x.1 l π x.2 r → (u.proc x.1 l).t = some t → r.msg = f.msg ∧ (PK.of a t).encode = f.pk.encode
end RangeKeys.Hashed
