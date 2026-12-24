import Ml87.Glaze.Centred.Game.Proof.Honest.Plain
import Ml87.Glaze.Centred.Game.Statement.HonestPool
-- A copy of `Glaze.Centred.Game.Proof.Honest.PoolLaw` at the constants of ML-DSA-87.
/-! # The honest run with the pool: the distribution of the result under a table -/
noncomputable section
namespace Glaze.Game.Run
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian MeasureTheory Function Classical JointTest
open Finset hiding image pi
variable {Γ : Setting}

abbrev Table₂ (Γ : Setting) := (y : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) → Hashes₂ Γ y
def Table₂.low (g : Table₂ Γ) : Table Γ | .inl x => g (.inl x) | .inr z => g (.inr (.inl z))
def Table₂.G (g : Table₂ Γ) (z : Ora₂ Γ) : z.Ans := g (.inr (.inr z))
variable (J : Job Γ) (k : Public) (d : Deal Γ.ρ)
/-- The blocks, for given entries, twists and coins. -/
def tail (g : Table Γ) (e : J.S → Fin J.B.size → Listed) (ω : Fin J.B.size → Party Γ.ρ → Twist Γ.R)
    (E : Fin J.B.size → Score) : PMF (Option Sig) :=
  (each J.B.blocks fun b => each J.B.K fun n => attemptWith g J.S J.B k d (muAt g.H k.pk J.M) (e · (finProdFinEquiv (b, n)))
    (ω (finProdFinEquiv (b, n))) (E (finProdFinEquiv (b, n)))).map
    fun t => (List.ofFn t).findSome? fun u => ((List.ofFn u).findSome? id).join
theorem blocksLaw_tail (g : Table Γ) (K t e ω ω₀ u) :
    blocksLaw g J (planOf J k d K t e ω ω₀ u) (List.range J.B.blocks) = tail J k d g e ω fun n => ∑ j ∈ J.S, u n j := by
  simp only [blocksLaw_eq, tail, attemptAt, planOf, numbered_number, Option.getD_some, mu, coe_mem, dif_pos]
/-- What a member draws in the first step of a pool: entries, root, secret and check secret. -/
abbrev Draw := (Fin J.B.size → Listed) × Dig × B32 × B32
def draws (i : Party Γ.ρ) : PMF (Draw J) := (each _ fun _ => listed (Γ.Δ.shape J.B.row (Γ.Δ.rest d J.S i))).bind fun e =>
  (Common.unif Dig).bind fun r => (Common.unif B32).bind fun s => (Common.unif B32).map fun s' => (e, r, s, s')
variable (g : Table₂ Γ)
/-- The seed of the toss. -/
def seedAt (a : J.S → Draw J) : Dig := g.G (.toss (take 64 (g.low.H k.pk.encode)) J.B.sn J.id fun l => if h : l ∈ J.S then
  some ((a ⟨l, h⟩).2.1, g.G (.tossCommit J.id l (a ⟨l, h⟩).2.2.1), (a ⟨l, h⟩).2.2.1) else none)
/-- The result for the values `x` of the coins and the draws `a`. -/
def afterDraws (δ : ℤ) (x : Fin J.B.size → Coin) (a : J.S → Draw J) : PMF (Option Sig) :=
  if ∀ i n, ((a i).1 n).1.Fits then
    tail J k d g.low (fun i => (a i).1) (fun n i => g.G (.tossOut (seedAt J k g a) i n)) fun n => (x n).1 + δ
  else .pure none
def poolAt (δ : ℤ) : PMF (Option Sig) :=
  (each _ fun _ => (Γ.row J.B.row).values).bind fun x => (pi fun i : J.S => draws J d i).bind (afterDraws J k d g δ x)
/-- Key and result. -/
def runAt (δ : ℤ) : PMF (Public × Option Sig) := (Common.unif (Rho × Mat)).bind fun a => (given (deal Γ.ρ) Γ.Δ.pass).bind fun d =>
  (poolAt J (a, image a.2 d.secret) d g δ).map ((a, image a.2 d.secret), ·)

end Glaze.Game.Run
