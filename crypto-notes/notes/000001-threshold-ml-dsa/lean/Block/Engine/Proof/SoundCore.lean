import Block.Engine.Proof.SoundLaneSum
import Block.Engine.Proof.SoundRead
noncomputable section
set_option maxRecDepth 4096
namespace MoulinBlock.Engine
export Moulin.Engine (cell_sub)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Sound
open Classical Finset
variable {G : Setup} {D : Scene G} {V : Field G → O} {w : Part G → O}

theorem values_eq_truth (lay : D.L.Fits D.t) {σ : Var → Fq} {v : Slot G → O} {own : Fin 656 → O}
    (hσ : ∀ y, σ (.inl y) = cell (own y.1) y.2) (hv : ∀ k ∈ D.cts, v (.ph k) = phases D V w k - own k) (u : Var)
    (hu : u.elim (·.1.val < D.L.cts) (·.1.val < D.L.pairs.length)) : D.values σ v u = truth D V w u := by
  have fresh (x : Spot) (hx : x.1 ∈ D.cts) : D.values σ v (.inl x) = truth D V w (.inl x) := by
    rw [values_inl, truth_inl, hσ, hv _ hx, cell_sub, add_sub_cancel]
  rcases u with x | y
  · exact fresh x (mem_filter.2 ⟨mem_univ _, hu⟩)
  · have hp := pair_cts lay (p := y.1) (mem_filter.2 ⟨mem_univ _, hu⟩)
    rw [values_inr, truth_inr, fresh _ hp.1, fresh _ hp.2]
theorem on_congr {f : Form} (hf : Inside D f) {σ σ' : Var → Fq}
    (h : ∀ u : Var, u.elim (·.1.val < D.L.cts) (·.1.val < D.L.pairs.length) → σ u = σ' u) : f.on σ = f.on σ' :=
  sum_congr rfl fun u _ => by
    by_cases h0 : f.1 u = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [h u (hf u h0)]

theorem core : Subtracts → Projects → Reading → Goodness → Squares → Lanes → Core := by
  intro subtracts projects reading goodness squares weighs G D j V w pr x kept k fit small narrow passed reads
  obtain ⟨γ, z, lk, claims⟩ := subtracts G D j V w fit passed.first passed.opens passed.two
  obtain ⟨t14, t16, t19, t20⟩ := passed.tests
  have short := projects G D j V w γ z lk pr fit claims t16 t19 passed.coin1 passed.coin2.1
  have keys := reading G D j V w γ z x k fit passed.opens claims.opening short small passed.own reads
  obtain ⟨good, phase⟩ := goodness G D V w x fit.lay (key_whole passed.opens claims.opening short) short narrow
  have hlk := squares G D j V w γ z lk fit passed.first passed.opens claims short t14
  have sums := weighs G D j V w γ z lk kept.cells kept.seen fit passed.first claims short hlk passed.lane passed.seen.2 t20
  have zero : lapse D V w kept.cells kept.seen = 0 := by
    by_contra h; exact passed.coin2.2 ⟨h, sums⟩
  have same := values_eq_truth fit.lay passed.shares phase
  subst keys
  refine ⟨_, rfl, good, fun p c h => ?_, fun y hy => ?_⟩
  · have h0 := congrFun zero (.inl (p, c))
    rw [lapse, if_pos h, Pi.zero_apply, sub_eq_zero] at h0
    exact h0.trans (same (.inr (p, c)) (fit.lay.shown _ _ h)).symm
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy
    have h0 := congrFun zero (.inr ⟨i, hi.trans_le passed.seen.1⟩)
    rw [lapse, Pi.zero_apply] at h0
    dsimp only at h0
    rw [List.getD_eq_getElem _ _ hi, sub_eq_zero] at h0
    rw [on_congr (passed.seen.2 _ hy) same]
    exact h0
end MoulinBlock.Engine.Sound
