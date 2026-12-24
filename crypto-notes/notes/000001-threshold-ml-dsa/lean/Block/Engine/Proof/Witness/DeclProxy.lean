import Block.Engine.Proof.Witness.DeclBase
import MoulinUnaided.Proof.EngineWitness.DeclProxy
open _root_.Common Common.Subgaussian Moulin.Base MoulinBlock.Engine Moulin.Sampler
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (Dist.pmf_true Tail.Proxy Tail.Proxy1 Tail.proxy_gauss co_smul co_sum lawOf_family lenSq q)
export MoulinUnaided.Engine (Witness.Decl.spread_sq Witness.Decl.sum_shifts)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness.Decl
open Classical Finset Real
open scoped ENNReal
open Moulin.Engine.Tail (Proxy Proxy1)
variable {G : Setup} {α β ι : Type} {p : PMF α} {p' : PMF β} {v w : ℝ}
attribute [local irreducible] co

theorem proxy_family [Fintype ι] {e : Bool} {q : PartyProg G β} {f : β → ℝ} (h : Tail.Proxy1 (lawD e q) f v) :
    Tail.Proxy (lawD e (family fun _ : ι => q)) (fun x i => f (x i)) v := by
  have : lawD e (family fun _ : ι => q) = Subgaussian.pi fun _ => lawD e q := by
    ext y; rw [lawD_eq, lawOf_family, pi_apply, lawD_eq]
  rw [this]; exact h.pi
theorem proxy_draw (l : Moulin.Engine.Dist) (h0 : l.aim.2 = 0) (hs : 0 < l.aim.1) :
    Tail.Proxy1 (lawD true (MoulinBlock.Engine.draw (G := G) l)) (fun z => (z : ℝ)) (l.aim.1 ^ 2) := by
  rw [lawD_draw, Dist.pmf_true, h0]; exact Tail.proxy_gauss hs
theorem proxy_wide {i last n : ℕ} (hn : ((weights i last).map (· ^ 2)).sum = n) (h0 : 0 < n) :
    Tail.Proxy1 (lawD true (MoulinBlock.Engine.draw (G := G) (.wide i last))) (fun z => (z : ℝ)) (13.2 ^ 2 * n) := by
  have h := spread_sq (weights i last)
  rw [hn] at h
  have := proxy_draw (G := G) (.wide i last) rfl (lt_of_le_of_ne (mul_nonneg (by norm_num) (sqrt_nonneg _)) fun e => by
    have e' : spread 13.2 (weights i last) = 0 := e.symm
    rw [e'] at h
    have : (0 : ℝ) < n := by exact_mod_cast h0
    nlinarith)
  exact h ▸ this

theorem proxy_elt {e : Bool} {q : PartyProg G ℤ} (h : Tail.Proxy1 (lawD e q) (fun z => (z : ℝ)) v) (hv : 0 ≤ v) (u : O) {d n : ℕ}
    (hd : 0 < d) (hn : n < 16384) : Tail.Proxy1 (lawD e (elt d q)) (fun y => (co (u * y) n : ℝ)) (v * lenSq u) := fun l => by
  rw [lawD_eq, lawOf_elt_family, Moulin.Base.mean_map, ← lawD_eq]
  refine le_trans (le_of_eq (Moulin.Base.mean_congr _ fun x _ => ?_))
    ((proxy_family h fun i : Fin (16384 / d) => l * co (Moulin.Engine.Z ^ (d * i) * u) n).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)))
  · beta_reduce
    rw [poly, ← Fin.sum_univ_eq_sum_range (fun i => nth x i • Moulin.Engine.Z ^ (d * i)), mul_sum, co_sum, Int.cast_sum, mul_sum]
    refine congrArg _ (congrArg _ (sum_congr rfl fun i _ => ?_))
    rw [mul_smul_comm, co_smul, mul_comm u, nth, dif_pos i.isLt]; push_cast; ring
  · have : (∑ i : Fin (16384 / d), (co (Moulin.Engine.Z ^ (d * i) * u) n : ℝ) ^ 2) ≤ lenSq u := by exact_mod_cast sum_shifts u hd hn
    simp only [mul_pow, ← mul_sum]
    nlinarith [mul_nonneg (mul_nonneg hv (sq_nonneg l)) (sub_nonneg.2 this)]

end MoulinBlock.Engine.Witness.Decl
