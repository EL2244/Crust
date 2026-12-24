import MoulinUnaided.Whole.Pairwise.KemHosts
import MoulinUnaided.Whole.Parts.Family
/-! # The kit for committees as bytes and the encapsulation scheme on the game's oracles

This module defines the kit of fixed functions and sizes for the threshold
signing game, the condition `Kit.Ok`, the count `own`, the gains `front` and
`middle`, and the last step `forged`. In this game, the encapsulation scheme
runs as code that calls the game's own oracles H and SHAKE128. Each owner of an
honest long-term key uses this code for key generation, encapsulation and
decapsulation. -/
open MoulinUnaided.Whole.Committees MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.Setting
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Engine.Shared (simulator)
open MoulinUnaided.Whole.Pairwise (Label prf)
open MoulinUnaided.Whole.Pairwise.KemCode (Kem Site Val Ans marks)
open MoulinUnaided.Whole.Pairwise.OnHosts (Hosts Public Slot Drawn Up place)
open MoulinUnaided.Whole.Pairwise.OnHosts.KemCode (keyed toKem toTable toPair hosts)
open MoulinUnaided.Whole.DigestLayer (Codes Read)
open MoulinUnaided.Whole.DigestLayer.OnHosts (coded)
open MoulinUnaided.Whole.Relaxed (keeping)
open MoulinUnaided.Whole.SeedLayer (pulled)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (swapping naming)
open Common (Layer Game Gains Nothing Sends)
open Common.Hop (raise)
open Common.ExpandA (narrow expandA)
open Moulin.Proof.Chain (toOne toKey toSis)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

/-- The kit of fixed functions and sizes for this game. Among its fields, it holds an encapsulation scheme `K`, given as
code on the game's oracles, and a cap `c` on the calls that one algorithm of `K` makes. -/
structure Kit (G : Setup) where
  (nb : ℕ) (N : Hosts (eng G)) (K : Kem) (c : ℕ) (A : Public N → Codes (eng G) (Item G) PadLayer.Long (Vec 5 Fq) PadLayer.Long)
  (f : Pairwise.Block → (y : Label × Bytes) → Read (Pad := PadLayer.Long) (Share := Vec 5 Fq) (Long := PadLayer.Long) y)
  (pk : Shared.Gauss.Key → Vec 6 Fq → Bytes) (width count : ℕ) (index : Bytes → ℕ) (number : ℕ → Parts.Shapes.Shape → ℕ)
variable (s : Split G) (k : Kit G) (last : α → Box.State G → X Bool)
/-- The base kit. It drops the cap `c` and keeps every other field of the kit, but it keeps only the two checks of the scheme `K` in place of
the whole scheme. The outer layer and the layers below the pairwise keys use this base kit, so they do not read the
scheme beyond its two checks. -/
abbrev Kit.base : Committees.Kit G := ⟨k.nb, k.N, k.K.checks, k.A, k.f, k.pk, k.width, k.count, k.index, k.number⟩
/-- The conditions on the kit. The base kit satisfies its own conditions, and the scheme `K` satisfies `Plain` and `Blank`
and makes at most `c` calls in each algorithm. -/
def Kit.Ok : Prop := k.base.Ok ∧ k.K.Plain ∧ k.K.Costs k.c ∧ k.K.Blank

variable {s k last}

variable (k) in
def own (M : ℕ) : ℕ := k.c * (k.N.count + Fintype.card (Slot k.N)) + (1024 + 510 * k.c) * (M + 4)
variable (v : Gains) (M : ℕ)
def front (k : Kit G) : Gains := v.under id (own k M)
def middle (k : Kit G) : Gains := ((front v M k).under (· + 1) 0).under id (12288 * (2 * M + 12))
/-- The last step of the simulator over the ideal signer F_sign in the claims on forgery. It returns `Sim.last` of the
claim and the simulator state, with no further step. -/
abbrev forged : Claim → Sim G → Box.Boxed Moulin.Proof.Box.Output := fun o m => pure (Sim.last o m)

end MoulinUnaided.Whole.Setting
