import Ml87.Glaze.Centred.Game.Proof.Honest.Steps
-- A copy of `Glaze.Centred.Game.Proof.Honest.Laws` at the constants of ML-DSA-87.
/-! # The honest run: the distributions of a block, of the blocks and of a pool -/
noncomputable section
namespace Glaze.Game.Run
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian MeasureTheory Function Classical JointTest
open Finset hiding image pi
variable {Γ : Setting} (g : Table Γ) (J : Job Γ) (P : Plan Γ)

/-- The picks, from the cells of the nonces. -/
def chosen (y : J.S → Tries J Drawn) (n : Fin J.B.K) : Option Pick :=
  pickAt g.H J.B.rules P.k (mu g J P) (∑ i, cellsAt J.B.rules.ten (image P.k.1.2 (y i n).2))
/-- The result of an attempt that passes. -/
def finish (m : ℕ) (y : J.S → Drawn) (θ : J.S → ℤ) (p : Pick) : Option Sig :=
  if ∀ i : J.S, (P.e i m).1.Proves (Γ.row J.B.row) (P.ω m i) p.c (y i).1.1 (θ i) then
    combine P.k 0 p (modq (∑ i, (y i).2.1) + scale p.c (modq P.d.secret.1)) else none
def verdict (b : ℕ) (y : J.S → Tries J Drawn) (θ : J.S → Tries J ℤ) : Option Sig :=
  ((List.finRange J.B.K).findSome? fun n : Fin J.B.K => if (Γ.row J.B.row).InWindow (∑ j ∈ J.S, P.u (J.B.number b n) j + (∑ i, θ i n : ℤ)) then
    (chosen g J P y n).map (n, ·) else none).bind fun x => finish J P (J.B.number b x.1) (y · x.1) (θ · x.1) x.2
/-- The result of block `b`. -/
def blockLaw (b : ℕ) : PMF (Option Sig) := (pi fun i : J.S => nonces J P i b).bind fun y =>
  (pi fun i : J.S => scores J P i b (chosen g J P y) (y i)).map (verdict g J P b y)
/-- The blocks of a list in turn. -/
def blocksLaw : List ℕ → PMF (Option Sig)
  | [] => .pure none
  | b :: l => (blockLaw g J P b).bind fun o => o.elim (blocksLaw l) fun σ => .pure (some σ)
variable (k : Public) (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) (t : Dig)
/-- The entries of all members. -/
def entries : PMF (J.S → Fin J.B.size → Listed) := pi fun i => each _ fun _ => listed (Γ.Δ.shape J.B.row (Γ.Δ.rest d J.S i))
/-- The plan with the given draws. Its values outside the members and the pool are never read. -/
def planOf (e : J.S → Fin J.B.size → Listed) (ω : Fin J.B.size → Party Γ.ρ → Twist Γ.R) (ω₀ : Party Γ.ρ → Twist Γ.R)
    (u : Fin J.B.size → Party Γ.ρ → Score) : Plan Γ :=
  ⟨k, d, K, t, fun i n => if h : i ∈ J.S then (numbered (e ⟨i, h⟩) n).getD (⟨0, 0, 0, 0⟩, 0) else (⟨0, 0, 0, 0⟩, 0),
    fun n => (numbered ω n).getD ω₀, fun n => (numbered u n).getD 0⟩
/-- The result of a whole pool: entries, twists, shares of the coins, and the blocks. -/
def poolLaw (ω₀ : Party Γ.ρ → Twist Γ.R) : PMF (Option Sig) := (entries J d).bind fun e => if ∀ i n, (e i n).1.Fits then
    (each _ fun _ => tossed Γ.ρ Γ.R).bind fun ω => (each _ fun _ => sharing J.S J.B.row).bind fun u =>
      blocksLaw g J (planOf J k d K t e ω ω₀ u) (List.range J.B.blocks)
  else .pure none

end Glaze.Game.Run
