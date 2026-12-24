import Refine.Serac.Statement.Profile
import Refine.MoulinCore.Statement.Readings.Streams
import MoulinCores.Statement.Sampled
import Rust.Serac.Funs.Noise
/-! # A signer's noise

Step 2 of Algorithm 6 in specs/serac.md. The streams are those of moulin-core, whose function G is a field of Ext, and the draws
are those of Refine.MoulinCore. The chains follow the rule of the model, and y is the map of its sampler on these draws. -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Aeneas.Std.WP Rust serac Refine.SeedEngine
open Refine.Moulin.Draw (chainOf gaOf)
open _root_.MoulinCores (Chains)
open Common (Bytes)

/-- The chains of both parts. -/
def chains (x : noise.Noise) : Chains := ⟨chainOf x.chains.val[0], chainOf x.chains.val[1]⟩
/-- They follow the rule at the least widths for h₀ = T - f. -/
def IsNoise (x : noise.Noise) (p : profile.Profile) : Prop := (chains x).ByRule p.scale.val (T p - f p)

variable [X : serac.Ext]
/-- Stream i of a seed. -/
def noiseTape (seed : Bytes) (i : ℕ) : Tape := X.g (text "moulin-core/seed") (moulin_core.encoded [seed, [], le 8 i])
/-- Value l of the chain d, on the four streams from number i on. -/
def drawn (seed : Bytes) (i : ℕ) (d : ℕ × ℕ) (l : ℕ) : ℤ := gaOf (fun j => noiseTape seed (i + j)) (Moulin.Sampler.weights d.1 d.2) l
/-- y = ⌊(q a + e + 2^16) / 2^17⌋ and y', modulo q. -/
def noiseY (d : Chains) (seed : Bytes) (a : List ℕ) : List ℕ :=
  (List.range 1280).map fun l => (((q * a[l]! + drawn seed 0 d.first l + 2 ^ 16) / 2 ^ 17 : ℤ) : Fq).val
def noiseLow (d : Chains) (seed : Bytes) : List ℕ := (List.range 1536).map fun l => (drawn seed 4 d.second l : Fq).val

/-- **Noise.** The rule fixes the chains. -/
def Noises : Prop := Words64 → ∀ p, Row p → noise.Noise.new p ⦃ x => IsNoise x p ⦄ ∧ (∀ x x', IsNoise x p → IsNoise x' p → x = x') ∧
  ∀ x (seed : Array U8 64#usize) (a : Slice U32) (y low : alloc.vec.Vec U32), IsNoise x p → 1280 ≤ a.val.length →
    (∀ v ∈ a.val, v.val < 2 ^ 17) → y.val.length < 2 ^ 59 → low.val.length < 2 ^ 59 → noise.Noise.draw x seed a y low ⦃ y' low' =>
      nats y'.val = nats y.val ++ noiseY (chains x) (bytes seed.val) (nats a.val) ∧
      nats low'.val = nats low.val ++ noiseLow (chains x) (bytes seed.val) ⦄

end Refine.Serac
