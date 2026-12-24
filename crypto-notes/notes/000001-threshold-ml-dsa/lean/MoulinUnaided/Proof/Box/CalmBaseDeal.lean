import Common.Hops.Proof.Eval
import Common.Tools.Prog
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Proof.Box.Gadget
import MoulinUnaided.Proof.Box.KeyingUntied
import MoulinUnaided.Whole.KeyWhole
open Moulin
noncomputable section
namespace MoulinUnaided.Box.Calm
open Classical Finset Function Shared.Games Common Polynomial
variable {G : Setup} {ι α : Type} {ρ : ℕ}

theorem sound_curve (hG : G.Ok) {d : Dealt G Fp} {g : Toss} (h : d.Sound (G.t ρ) g) (L : (Place → Fp) →ₗ[Fp] ι → Fp) :
    OnCurve ρ (L (d.point none)) fun j => L (d.point (some j)) := fun p => by
  obtain ⟨⟨k, β, co, e⟩, -⟩ := h
  have ht := (hG.2 ρ).2.1
  have val (o : Option (Party G)) : (C (L (Sum.elim k β) p) + ∑ e : Fin (G.t ρ - 1),
      C (L (fun x => co (e, x)) p) * Polynomial.X ^ (e.val + 1)).eval (node Fp o) = L (d.point o) p := by
    rw [e, show dealt G k β co o = Sum.elim k β + ∑ e, node Fp o ^ (e.val + 1) • fun x => co (e, x) from
      funext fun x => by rw [Pi.add_apply, Finset.sum_apply]; rfl]
    simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eval_add, eval_C,
      eval_finsetSum, eval_mul, eval_pow, eval_X, mul_comm]
  refine ⟨_, (degree_add_le _ _).trans_lt (max_lt (degree_C_le.trans_lt (by exact_mod_cast (by omega)))
    ((degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun e _ => ?_))), val none, fun j _ => val _⟩
  exact (degree_C_mul_X_pow_le _ _).trans_lt (by have := e.2; exact_mod_cast (by omega : e.val + 1 < G.t ρ))

end MoulinUnaided.Box.Calm
