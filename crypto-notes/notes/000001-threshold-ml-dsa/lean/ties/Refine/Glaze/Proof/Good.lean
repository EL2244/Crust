import Refine.Glaze.Statement.Calls
/-! # The invariant of the specification's states -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

variable (O : Outside) (Γ : Setting) (κ : Key) (ρ : Ranges)

/-- The values fixed for block b are still there. -/
def Live (p : Pool) (b : ℕ) : Prop := ∀ k < Γ.perBlock, ρ.fixed p.fixed[b * Γ.perBlock + k]!
def NonceOk (y : List R) : Prop := y.length = Γ.l + Γ.k ∧ ∀ v ∈ y, Small 45 v
def DrawnOk (drawn : List (Latent × Nonce)) : Prop := drawn.length = Γ.perBlock ∧ ∀ x ∈ drawn, ρ.latent x.1 ∧ NonceOk Γ x.2.y
def Scored (bd : Bound) : Prop :=
  bd.picks.length = Γ.perBlock ∧ bd.scores.length = Γ.perBlock ∧ ∀ x ∈ bd.picks, ∀ y ∈ x, Small 1 y.c
def BoundOk (p : Pool) (bd : Bound) : Prop := bd.cms.length = p.set.length ∧ bd.sums.length < 2 ^ 32
def BlockGood (p : Pool) (b : ℕ) : Block → Prop
  | .fresh => Live Γ ρ p b
  | .committed drawn _ _ => Live Γ ρ p b ∧ DrawnOk Γ ρ drawn
  | .bound drawn bd => Live Γ ρ p b ∧ DrawnOk Γ ρ drawn ∧ BoundOk p bd ∧ (bd.picks = [] ∨ Scored Γ bd)
  | .proved y _ bd k sent => NonceOk Γ y ∧ BoundOk p bd ∧ Scored Γ bd ∧ k < Γ.perBlock ∧ sent.length = p.set.length ∧
      sent[p.place]! = bd.scores[k]! ∧ InWindow Γ sent ∧ (bd.picks[k]!).isSome
  | .used => True
def LinkGood (p : Pool) : Link → Prop
  | .started | .echoed => p.toss = none
  | .tossed t | .opened t | .committed t _ _ _ => p.toss = none ∧ t.links.length = p.coins.length
  | .settling t commits => p.toss = none ∧ t.links.length = p.coins.length ∧ commits.length = p.set.length
  | .ready => ∃ t ∈ p.toss, t.links.length = p.coins.length
structure PoolGood (p : Pool) : Prop where
  fits : κ.Fits O Γ
  set : p.set = κ.set ∧ p.set.length = Γ.signers ∧ p.set.length < 2 ^ 16 ∧ p.set.Pairwise (· < ·) ∧
    ∀ j ∈ p.set, j < Γ.n ∧ j < 2 ^ 16
  place : p.place < p.set.length ∧ p.set[p.place]! = κ.id
  blocks : 0 < p.blocks ∧ p.blocks < 2 ^ 16 ∧ 0 < Γ.perBlock
  attempts : p.coins.length = p.blocks * Γ.perBlock ∧ p.fixed.length = p.coins.length ∧ p.salts.length = p.coins.length
  each : p.seeds.length = p.blocks ∧ p.digests.length = p.blocks ∧ p.state.length = p.blocks
  salts : ∀ s ∈ p.salts, s.length ≤ Γ.salt
  tree : p.tree.length = depth (p.blocks + p.coins.length) + 1 ∧
    ∀ j < p.tree.length, (p.tree[j]!).length = 2 ^ (depth (p.blocks + p.coins.length) - j)
  lists : p.link ≠ .started → p.roots.length = p.set.length ∧ p.tossCommits.length = p.set.length ∧
    p.checkCommits.length = p.set.length
  link : LinkGood p p.link
  early : p.toss = none → ∀ x ∈ p.state, x = .fresh
  state : ∀ b < p.blocks, BlockGood Γ ρ p b p.state[b]!
def Good (σ : Signer) : Prop := ∀ p ∈ σ.pool, PoolGood O Γ κ ρ p

/-- The message of a call has under 2^32 bytes. -/
def Call.Short : Call → Prop
  | .reveal m _ => m.length < 2 ^ 32
  | _ => True

end Refine.Glaze
