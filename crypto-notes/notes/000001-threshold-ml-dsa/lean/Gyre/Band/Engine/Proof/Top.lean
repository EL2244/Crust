import Gyre.Band.Engine.Proof.Good
import Gyre.Engine.Proof.LuckQuantum
/-! # The claims, from the engine's simulation -/
noncomputable section
namespace Gyre.Band.Engine
open Common Classical Finset Gyre.Engine Quantum

theorem againstQuantum_of (hA : ToMiddleAll) : AgainstQuantum := fun p H E A NG N a q d k L ok caps ha hL => by
  have l := luck_nonneg p
  have rule : Search.Resists hashes (A.shadow ()) 1 (p.N * a) (luck p) ((8 * d * q + 2 * (k + p.N * a)) * luck p) :=
    fun W X Z Y V Γ ε' R o m f => by
      refine (searchRule _ _ _ A _ 1 q d k caps 1 (p.N * a) (luck p) W X Z Y V Γ ε' R o m f).trans
        (ENNReal.ofReal_le_ofReal ((roots_le (by positivity) (by positivity)).trans_eq ?_))
      push_cast; ring
  refine (hA p band good H E _ NG N ok).trans (add_le_add ?_ (luckRule band H E coinFew ok _ (by positivity) ha rule))
  simp only [middle_band H E _ N good opens]
  refine (sum_le_sum fun g _ => (Band.unforgeable H E N L _ (starts H E g N _) hL).1).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
theorem fits : Fits := by
  intro p H E 𝒜 qG a hp hb
  refine le_trans ?_ (luckChance_le (Γ := band) (H := H) (E := E) luckBound 𝒜 hp hb)
  refine Env.closed.pr_le_ofReal (Env.pr_nonneg _ _) ?_
  have luck_eq : ENNReal.ofReal (luckChance band H E 𝒜) =
      Common.mean (unif (Coins p)) fun ω => Common.mean (Env.closed.law (real band H E 𝒜 ω)) fun y => Common.ind (Lucky band H E ω y.2.1) := by
    rw [luckChance, Env.ofReal_pr, Env.law_sample_seq, ← mean_ind_true, Common.mean_bind]
    simp only [Env.law_map, Common.mean_map]
  rw [luck_eq, ← mean_ind_true]
  refine (congrArg (Common.mean · Common.ind) (closed_law_bind _ _)).trans_le ?_
  rw [Common.mean_bind]
  refine (congrArg (Common.mean · _) (Env.closed.law_sample_seq _ fun ω => real band H E 𝒜 ω)).trans_le ?_
  rw [Common.mean_bind]
  refine Common.mean_mono _ fun ω _ => Common.mean_mono _ fun y hy => ?_
  refine ((congrArg (Common.mean · Common.ind) (Env.closed.law_pure _)).trans (Common.mean_pure _ _)).trans_le (ind_mono ?_)
  rintro ⟨sid, V, h⟩
  by_contra hL
  exact h (shares_fit good hp (real_reached 𝒜 ω y hy) hL sid V)
/-- All claims, once the engine's simulation for each record is proved. -/
theorem all_of (hC : Carries) : Realizes ∧ Unforgeable ∧ AgainstQuantum :=
  have hA := toMiddleAll hC invariant
  have h := realizes_of (toMiddle hA luckBound)
  ⟨h, unforgeable_of h, againstQuantum_of hA⟩
end Gyre.Band.Engine
