import Gyre.Engine.Proof.Locked
import Gyre.Engine.Proof.Reach
import Gyre.Engine.Proof.Natural
import Gyre.Engine.Proof.Sound
import Gyre.Engine.Proof.Sum
import Gyre.Engine.Proof.GyreGood
/-! # The invariant, and the claim that honest shares fit -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
open scoped ENNReal
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

theorem coinSound : CoinSound := fun _ Γ H E ω sid D h s1 V => badCoin_spec Γ H E ω sid D h s1 V
theorem invariant : Invariant := invariant_of natural reaches coinSound

theorem at_coeff {y : Fq[X]} (hy : y.natDegree ≤ p.f) (j : Party p) :
    Poly.at (p := p) (fun k => y.coeff k.val) j = y.eval (point j) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hy), Poly.at, Finset.sum_range]

/-- Without luck, the shares that honest members release at one transcript lie on polynomials of degree at most `f`. -/
theorem shares_fit (G : Γ.Good) (hp : p.Ok) {ω : Coins p} {s : State p} (hs : Reached Γ H E ω s) (hL : ¬ Lucky Γ H E ω s)
    (sid : Sid p) (V : View p) : ∃ P : List (Poly p), ∀ j v, (j, sid, .shares V v) ∈ s.said → v = P.map (·.at j) := by
  refine ⟨(sharing Γ H E ω sid V).1.front.2.1.map fun y k => y.coeff k.val, fun j v h => ?_⟩
  obtain ⟨h₁, h₂⟩ := ((reaches p Γ G H E ω hp).2 s hs).shares natural G hp hL h
  rw [h₁, List.map_map]
  exact List.map_congr_left fun y hy => (at_coeff (h₂ y hy) j).symm

theorem fits_of (hB : LuckBound) : Fits := by
  intro p H E 𝒜 qG a hp hb
  refine le_trans ?_ (luckChance_le (Γ := gyre) (H := H) (E := E) hB 𝒜 hp hb)
  refine Env.closed.pr_le_ofReal (Env.pr_nonneg _ _) ?_
  have luck_eq : ENNReal.ofReal (luckChance gyre H E 𝒜) =
      mean (unif (Coins p)) fun ω => mean (Env.closed.law (real gyre H E 𝒜 ω)) fun y => Common.ind (Lucky gyre H E ω y.2.1) := by
    rw [luckChance, Env.ofReal_pr, Env.law_sample_seq, ← mean_ind_true, mean_bind]
    simp only [Env.law_map, mean_map]
  rw [luck_eq, ← mean_ind_true]
  refine (congrArg (mean · Common.ind) (closed_law_bind _ _)).trans_le ?_
  rw [mean_bind]
  refine (congrArg (mean · _) (Env.closed.law_sample_seq _ fun ω => real gyre H E 𝒜 ω)).trans_le ?_
  rw [mean_bind]
  refine mean_mono _ fun ω _ => mean_mono _ fun y hy => ?_
  refine ((congrArg (mean · Common.ind) (Env.closed.law_pure _)).trans (mean_pure _ _)).trans_le (ind_mono ?_)
  rintro ⟨sid, V, h⟩
  by_contra hL
  exact h (shares_fit gyreGood hp (real_reached 𝒜 ω y hy) hL sid V)
end Gyre.Engine
