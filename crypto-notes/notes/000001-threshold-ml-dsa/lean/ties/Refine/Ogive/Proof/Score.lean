import Refine.Ogive.Proof.Score.Check
import Refine.Ogive.Proof.Score.Count
import Refine.Ogive.Proof.Score.Noise
/-! # The score and the key check of three signers -/
noncomputable section
namespace Refine.Ogive
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ogive
open Common hiding fixed
open AllLive (wt shift Filter)
variable [X : ogive.Ext] {φ : Fns}

/-- The constants of the score are made on all rows. -/
theorem scale_new_spec {x : params.Row} {ρ : Row} (hr : IsRow x ρ) : score.Scale.new x ⦃ _ => True ⦄ :=
  spec_mono (Score.scale_full hr) fun _ _ => trivial
theorem noise_spec (hX : Computes φ) {x : group.Group} {g : Group} (hg : IsGroup x g) {l : link.Link} {G : Link} (hl : IsLink l G)
    (toss : Array U8 64#usize) (j : U16) :
    score.noise x l toss j ⦃ r => Option.Rel IsNoise r (noise φ G (bytes toss.val) j.val) ⦄ :=
  Score.noise_full hX (Score.scale_of hg).planes hl toss j
/-- Count, for a share that has passed the key check and a challenge that the filter admits. -/
theorem count_spec {x : group.Group} {g : Group} (hg : IsGroup x g) (h3 : g.τ.form = .three) {y w : rime.arith.Pair} {Y S : Pair}
    {c : Rime.Challenge} {n : Array I64 3#usize} {e : Noise} (hy : IsVec (2 ^ 21) y Y) (hw : IsVec (49 * 512) w (shift c S))
    (hS : g.τ.row.Passes S) (hf : Filter c) (h1 : ∀ k, |c k| ≤ 1) (h49 : Rime.Tie.terms c ≤ 49) (hn : IsNoise n e) :
    score.count x.scale y w n ⦃ r => r.val = g.τ.row.count Y c S e ⦄ := by
  have fit := hg.terms.fit
  have row := fit.2
  rw [if_pos h3] at row
  exact spec_mono (Score.count_full (Score.scale_of hg) fit.1 row.1 hy hw hS hf h1 h49 hn) fun _ h => h.1
theorem passes_spec {x : params.Row} {ρ : Row} (hr : IsRow x ρ) (h3 : ρ.n ≠ 0) {v : rime.arith.Pair} {S : Pair} (hv : IsVec 512 v S) :
    keycheck.passes x v ⦃ b => b = true ↔ ρ.Passes S ⦄ := Score.passes_full hr h3 hv
end Refine.Ogive
