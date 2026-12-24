import RangeKeys.Statement.Lists
import RangeKeys.Statement.Once
/-! # Range keys with lists: one message for each digest

Echoes compare the digest `μ` of key and message. So the party that met a hold and the party whose request names the message
agree on `μ` alone. They agree on key and message too, but for a collision of 64 bytes. -/
noncomputable section
namespace RangeKeys.Lists
open Common ShortLived Classical Finset
variable {G : Setting} {Y : Pool G} {X : Full.Dealing G}

/-- Two honest parties of a session have requests at one index with one digest, on different keys or messages. -/
def State.Mixed (s : State Y) (a : Rho × Mat) : Prop := ∃ (L : Listing Y) (κ : Fin G.U) (v : ℕ) (l l' : Party G),
  ∃ r ∈ ((s.steps L).1.proc κ l).req v, ∃ r' ∈ ((s.steps L).1.proc κ l').req v,
  ∃ t ∈ ((s.steps L).1.proc κ l).t, ∃ t' ∈ ((s.steps L).1.proc κ l').t,
    r.mu = r'.mu ∧ ¬ ((PK.of a t).encode = (PK.of a t').encode ∧ r.msg = r'.msg)
/-- A request is held on a sound list, and its holder has no key, or fewer than `N - 2f` honest parties approved its message
under that key at this index. -/
def State.Few (s : State Y) (a : Rho × Mat) : Prop := ∃ (L : Listing Y) (κ : Fin G.U) (l : Party G) (v : ℕ), ∃ π r, L.Sound ∧
  (s.steps L).1.HoldsRequest κ l π v r ∧ ¬ ∃ t ∈ ((s.steps L).1.proc κ l).t, G.N - 2 * G.f ≤ #{j : Party G | j ∉ L.bad ∧
    ∃ r' t', (s.steps L).1.Approved κ j v r' t' ∧ r'.msg = r.msg ∧ (PK.of a t').encode = (PK.of a t).encode}
/-- The chance of either event. -/
def mixed (𝒜 : Adversary Y X) : ℝ := (lazy Full.Point.law (do
  let a ← sample (unif (Rho × Mat)); let k ← each Y.n fun _ => onH G.Γ.keygen
  let y ← ((𝒜 (a, fun j => (k j).1)).serve (host a) .empty).via (below fun j => (k j).2)
  pure (y.2.Mixed a ∨ y.2.Few a) : Full.Code G X Prop) (fun _ => none) True).toReal
/-- This chance is at most that of a collision. Outside `Mixed`, every party with a key that holds a request at a counted index
holds it on the forged message and key. Outside `Few`, each holder has a key, and `N - 2f` honest parties approved the message. -/
def OneMessage : Prop := ∀ (G : Setting) (Y : Pool G) (X : Full.Dealing G) E w, Y.Fit E w →
  (∀ (𝒜 : Adversary Y X) (n : ℕ) (v : Gains), Sends Move.isHash 𝒜 n → v.Bounds Move.isHash 𝒜 →
    mixed 𝒜 ≤ v.collide 1 ((2 + (Y.n + 1) * w) * (n + 2)) (1 / 2 ^ 512)) ∧
  ∀ (s : State Y) a (f : Forgery Y), f.L.Sound → ¬ s.Mixed a → ∀ x ∈ s.held a f, ∀ l π r t,
    (s.steps f.L).1.HoldsRequest x.1 l π x.2 r → ((s.steps f.L).1.proc x.1 l).t = some t →
      r.msg = f.msg ∧ (PK.of a t).encode = f.pk.encode
end RangeKeys.Lists
