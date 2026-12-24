import Ml87.Common.Ladder.Proof.Convolve
-- A copy of `Common.Ladder.Proof.Each` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Independent draws -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal
variable {Q α β γ : Type} {R : Q → Type} {n : ℕ}

theorem each_succ' (p : Fin (n + 1) → PMF β) :
    each (n + 1) p = (p 0).bind fun a => (each n fun i => p i.succ).map (Fin.cons a) := rfl
theorem each_apply' (p : Fin n → PMF β) (v : Fin n → β) : each n p v = ∏ i, p i (v i) := by
  induction n with
  | zero =>
    have : v = Fin.elim0 := funext fun i => i.elim0
    subst this; simp [each, pmf_pure]
  | succ n ih =>
    rw [each_succ', PMF.bind_apply, tsum_eq_single (v 0), Fin.prod_univ_succ, PMF.map_apply,
      tsum_eq_single (Fin.tail v), if_pos (Fin.cons_self_tail v).symm, ih]
    · rfl
    · intro w hw; rw [if_neg]; intro e; apply hw; rw [e]; rfl
    · intro a ha; rw [PMF.map_apply, ENNReal.tsum_eq_zero.2, mul_zero]
      intro w; rw [if_neg]; intro e; apply ha; rw [e]; rfl
theorem each_support {p : Fin n → PMF β} {v : Fin n → β} (hv : v ∈ (each n p).support) (i : Fin n) : v i ∈ (p i).support := by
  rw [PMF.mem_support_iff, each_apply'] at hv
  exact fun e => hv (prod_eq_zero (mem_univ i) e)
theorem unif_snd [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] : (unif (α × β)).map Prod.snd = unif β := by
  rw [unif_prod, PMF.map_bind]; simp only [PMF.map_comp]
  have : ∀ a : α, (unif β).map (Prod.snd ∘ fun b => (a, b)) = unif β := fun a => PMF.map_id _
  simp only [this, PMF.bind_const]
end Common.Ladder
