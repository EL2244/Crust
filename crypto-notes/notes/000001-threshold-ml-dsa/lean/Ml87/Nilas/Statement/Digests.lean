import Ml87.Nilas.Statement.Count
-- A copy of `Nilas.Statement.Digests` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Approval at Answer: digests and messages

The wins of `Nilas.Statement.Late` and `Nilas.Statement.Count` read the digest to which a nonce is bound. A Reveal binds its nonce to the
digest of the message that it logs. `Digests` bounds the chance that a Reveal on the certified vouch took another message with the
digest of the output's message. `Joins` says that, outside that event, each win of `Nilas.Statement.Leak`, which counts Reveals, is
a win when Answers are counted. Both serve `Nilas.Statement.Count` alone: `Nilas.Statement.Sent` counts by message, pays for the
event inside its bounds, and holds the wins by Reveals with no such term. -/
noncomputable section
namespace Nilas.Count
open Common ShortLived Classical Function
variable (P : Params) (I : SigScheme Bytes fun _ => Out)
/-- A Reveal on the certified vouch took another message with the digest of the output's message. -/
def clashes (a : Rho × Mat) (out : Output I) (g : Leak.Seen P I) : Code I.PK P.b Prop := do
  let h ← G (.list out.L)
  let v : Vouch := ⟨h, out.c.S, out.c.pk a, out.c.terms⟩
  let msg := formatted out.ctx out.M
  let mu ← digest hashH (out.c.pk a) msg
  let others ← ((g.1.log.filter fun e => e.2.1 = v ∧ e.2.2 ≠ msg).map (·.2.2)).mapM (digest hashH (out.c.pk a))
  pure (mu ∈ others)
/-- The probability of a clash. -/
def clashChance (n : ℕ) (𝒜 : Leak.Adversary P I) : ℝ :=
  (lazy Point.law (Late.gameOf P I (clashes P I) n 𝒜) (fun _ => none) True).toReal
/-- A clash costs one use of the rule on collisions: under `N² / 2^513` for `N` classical calls in all. -/
def Digests : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n qS U w qI : ℕ) (𝒜 : Leak.Adversary P I) (v : Rules),
  Bounded I qI → Leak.Moves P I 𝒜 qS U w → v.Bounds Leak.Call.isOracle 𝒜 →
  clashChance P I n 𝒜 ≤ v.collide 1 (own P n qS w qI) (1 / 2 ^ 512)
/-- A win when Reveals are counted is a win when Answers are counted, or a clash. -/
def Joins : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n : ℕ) (𝒜 : Leak.Adversary P I),
  Leak.chance P I n 𝒜 ≤ chance P I n 𝒜 + clashChance P I n 𝒜
end Nilas.Count
