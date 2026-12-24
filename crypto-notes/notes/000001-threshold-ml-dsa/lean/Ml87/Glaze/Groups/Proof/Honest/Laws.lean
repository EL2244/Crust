import Ml87.Glaze.Groups.Proof.Honest.Steps
-- A copy of `Ml87.Glaze.Joined.Proof.Honest.Laws` for keys on small groups.
/-! # The honest run of the joined form: the distributions of a block and of the blocks -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian MeasureTheory Function Classical JointTest Glaze.Game.Run
open Finset hiding image pi
variable {Γ : Setting} (g : Table Γ) (J : Job Γ) (P : Plan Γ)

/-- The picks, from the cells of the nonces, and what the members keep of the sent seeds. -/
def chosen (y : J.S → Tries J Drawn) (n : Fin J.B.K) : Option Pick :=
  pickAt g.H J.B.rules P.k (mu g J P) (∑ i, cells (image P.k.1.2 (y i n).2))
def asked (y : J.S → Tries J Drawn) (n : Fin J.B.K) : Option (Dig × Chal) := kept g ((chosen g J P y n).elim 0 (·.seed))
/-- The called attempt with its pick. -/
def callOf (b : ℕ) (y : J.S → Tries J Drawn) (θ : J.S → Tries J ℤ) : Option (Fin J.B.K × Pick) := called fun n : Fin J.B.K =>
  if J.B.line.InWindow (∑ j ∈ J.S, P.u (J.B.number b n) j + (∑ i, θ i n : ℤ)) then (chosen g J P y n).map fun p => (p.cost, n, p) else none
/-- The result of the called attempt, for the outcomes `t` of the tests. -/
def finish (b n : ℕ) (y : J.S → Drawn) (θ : J.S → ℤ) (p : Pick) (t : J.S → Bool) : Option Sig :=
  if (∀ i : J.S, (P.e i (J.B.number b n)).1.Proves J.B.line ((P.ω b i).at n) p.c (y i).1.1 (θ i) ∧ t i) ∧ P.checked then
    combine P.k 0 p (modp (∑ i, (y i).2.1) + scale p.c (modp P.d.secret.1)) else none
/-- The result of block `b`. -/
def blockLaw (b : ℕ) : PMF (Option Sig) := (pi fun i : J.S => nonces J P i b).bind fun y =>
  (pi fun i : J.S => scores J P i b (asked g J P y) (y i)).bind fun θ => (callOf g J P b y θ).elim (.pure none) fun x =>
    (pi fun i : J.S => P.test i (J.B.number b x.1)).map (finish J P b x.1 (y · x.1) (θ · x.1) x.2)
/-- The blocks of a list in turn. -/
def blocksLaw : List ℕ → PMF (Option Sig)
  | [] => .pure none
  | b :: l => (blockLaw g J P b).bind fun o => o.elim (blocksLaw l) fun σ => .pure (some σ)
/-- With checks that fail, no block gives a signature. -/
theorem blocksLaw_unchecked (h : ¬ P.checked) (l : List ℕ) : ∀ o ∈ (blocksLaw g J P l).support, o = none := by
  induction l with
  | nil => exact fun _ => (PMF.mem_support_pure_iff ..).1
  | cons b l ih =>
    intro o ho
    obtain ⟨x, hx, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
    obtain ⟨y, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
    obtain ⟨θ, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
    obtain rfl : x = none := by
      cases e : callOf g J P b y θ <;> rw [e] at hx
      · exact (PMF.mem_support_pure_iff ..).1 hx
      · obtain ⟨t, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
        exact if_neg fun c => h c.2
    exact ih o ho
variable (k : Public) (d : Deal Γ.ρ)
abbrev Entries := J.S → Fin J.B.size → Item
abbrev Spins := Fin J.B.blocks → Party Γ.ρ → Spin Γ.R
/-- The entries of all members. -/
def entries : PMF (Entries J) := pi fun i => each _ fun _ => listed (Γ.Δ.shape J.B.row (Γ.Δ.rest d J.S i))
/-- The plan with the given draws, where member `i` runs the test `τ i`. Its values outside the members and the pool are never read. -/
def planOf (K : Party Γ.ρ → Party Γ.ρ → B32) (t : Dig) (τ : Party Γ.ρ → Testing) (e : Entries J) (ω : Spins J)
    (u : Fin J.B.size → Party Γ.ρ → Score) (ℓ : ℕ → Party Γ.ρ → Four) : Plan Γ :=
  let e (i) : ℕ → Item := if h : i ∈ J.S then padWith default (e ⟨i, h⟩) else default
  ⟨k, d, K, t, e, padWith (spun _ Γ.R 0).support_nonempty.some ω, padWith 0 u, ℓ, fun i n => (τ i (e i n).1.a).map (·.isSome), True⟩

end Glaze.Game.Joined.Run
