import Gyre.Party.Statement.Claim
import Gyre.Party.Statement.Linked
import Gyre.Party.Statement.Wide
import Refine.Gyre.Statement.Game
/-! # The bound, on the game played with the code

The scope is that of `Gyre.Party`'s game: one record, a fixed corrupt set, and classical queries. The
KEM is free but for its lengths. One term is a mean over the matrices of the code's ExpandA, and its size is a premise on SHAKE128. -/
noncomputable section
namespace Refine.Gyre
open Common gyre
open _root_.Gyre _root_.Gyre.Party.Bridge
/-- **Unforgeability of the code** with short masks, when each label of cSHAKE256 in hash.rs is a random function. The premises and
the bound are those of `Gyre.Party.Bridge`, at SHAKE256 for the hash of FIPS 204 and at the code's ExpandA, with ML-DSA-87 for the identity keys. -/
def Unforgeable : Prop := Words64 → ∀ (p : Engine.Setup) (κ : Party.Fixed) (X : Party.Table → Ext) enc₀ 𝒜 (NG N Q a F G L : ℕ),
  p.N ≤ 128 → Stock κ → (∀ g, Answers (X := X g) (Party.oracles κ g)) → Premises p κ enc₀ 𝒜 Q a F G L →
  Party.game p κ (fun g => @code (X g) (Party.oracles κ g) false) H E NG N 𝒜 ≤ bound p κ H E Ends enc₀ 𝒜 NG N Q a F G L
/-- The same with wide masks and band opening. -/
def WideUnforgeable : Prop := Words64 → ∀ (p : Engine.Setup) (κ : Party.Fixed) (X : Party.Table → Ext) enc₀ 𝒜 (NG N Q a F G L : ℕ),
  p.N ≤ 128 → Stock κ → (∀ g, Answers (X := X g) (Party.oracles κ g)) → WidePremises p κ enc₀ 𝒜 Q a F G L →
  Party.game p κ (fun g => @code (X g) (Party.oracles κ g) true) H E NG N 𝒜 ≤ wideBound p κ H E Ends enc₀ 𝒜 NG N Q a F G L
/-- Both bounds, when each honest party derives its link seed by `Linked.seedOf`, under one more random function. The game runs no
translated call for this, and `LinkSeedIs` shows that `Identity::link_seed` gives the same seed. -/
def LinkedUnforgeable : Prop := Words64 → ∀ (p : Engine.Setup) (κ : Party.Fixed) (X : Party.Table → Ext) enc₀ (𝒜 : Party.Linked.Adversary)
  (NG N Q Q' a F G L : ℕ), p.N ≤ 128 → Stock κ → (∀ g, Answers (X := X g) (Party.oracles κ g)) → (∀ k, (𝒜 k).Calls Sum.isRight Q') →
  let B := Party.Linked.plain 𝒜; let ε : ℝ := (p.N * Q' + p.N ^ 2) / 2 ^ 512
  let game (wide : Bool) := Party.Linked.game p κ (fun g => @code (X g) (Party.oracles κ g) wide) H E NG N 𝒜
  (Premises p κ enc₀ B Q a F G L → game false ≤ bound p κ H E Ends enc₀ B NG N Q a F G L + ε) ∧
  (WidePremises p κ enc₀ B Q a F G L → game true ≤ wideBound p κ H E Ends enc₀ B NG N Q a F G L + ε)
open Aeneas Aeneas.Std Aeneas.Std.WP Rust in
/-- The call for the label of link seeds answers by `t`. -/
def LinksBy (X : Ext) (t : Party.Input → Party.Seed) : Prop := ∀ k a u v h, X.hash_link_seed k a u v ⦃ r =>
  bytes r.val.val = List.ofFn (t ⟨bytes k.val ++ bytes a.val ++ bytes u.val ++ bytes v.val, h⟩) ⦄
open Aeneas Aeneas.Std Aeneas.Std.WP Rust in
/-- **The link seed of the code is that of the game**, for a purpose of 64 bytes. -/
def LinkSeedIs : Prop := ∀ (X : Ext) (p : Engine.Setup) κ g ids t (fresh : Fin p.N → Party.Seed) (j : Fin p.N) (me : task.Identity)
  (u v : Array U8 64#usize), Answers (X := X) (Party.oracles κ g) → LinksBy X t → identity me [] = Party.identity p κ ids (j.val + 1) [] →
  bytes v.val = List.ofFn (fresh j) →
  task.Identity.link_seed me u v ⦃ r => bytes r.val.val = List.ofFn (Party.Linked.seedOf p κ g ids t fresh j (bytes u.val)) ⦄
end Refine.Gyre
