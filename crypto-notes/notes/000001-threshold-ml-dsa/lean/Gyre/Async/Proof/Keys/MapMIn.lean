import Gyre.Async.Proof.Keys.MapStepIn
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Whole Gyre.Async.Whole.Chain Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Θ Θ₂ : One L} (E : Env L) (ω : Ω I) (σ : State ℕ (V L))

theorem bitProd_in {e : ℕ} (m : ℕ) {θ : ℕ → V L} (h : ∀ b, θ b ∈ inE L e) (t : ℕ) : bitProd m θ t ∈ inE L e := by
  unfold bitProd
  refine prod_mem fun b _ => ?_
  split_ifs
  exacts [h b, one_mem _]
theorem weight_in (s ds st j hs q) : (E.c ω).weight s ds st j hs q ∈ inE L (degree s.committee) :=
  mul_mem (diag_inE (nth_upsilon_mem ω ⟨s, ds, st, j, 0, ⟨none, E.p.veiled s j hs, [], []⟩⟩ 27))
    (bitProd_in 27 (fun b => diag_inE (nth_upsilon_mem ω ⟨s, ds, st, j, 0, ⟨none, E.p.veiled s j hs, [], []⟩⟩ b)) q)
theorem omega_in (s ys pub st j hs ts g) : omegaAt (E.box ω) s ys pub st j hs ts g ∈ inE L (degree s.committee) :=
  bitProd_in _ (fun b => diag_inE (nth_upsilon_mem ω ⟨s, pub.deals, st, j, 1, ⟨none, E.p.veiled s j hs, ts, []⟩⟩ b)) g
theorem mulW_in (s ys pub st j hs ts t) : mulW (E.c ω) (E.box ω) s ys pub st j hs ts t ∈ inE L (degree s.committee) :=
  mul_mem (weight_in ..) (omega_in ..)
theorem mulCalls_in (s ys pub st j hs ts v) : let cl := (E.box ω).mulCalls s ys pub st j hs ts
    cl.rnd v ∈ inE L (degree s.committee) ∧ cl.zeta v ∈ inE L (degree s.committee) ∧ Ring.inverse (1 - cl.zeta v) ∈ inE L (degree s.committee) ∧ IsUnit (1 - cl.zeta v) := by
  have h := chain_inE (e := degree s.committee) (x := fun last v => ω.υ ⟨s, pub.deals, st, j, if last then 3 else 2, ⟨none, E.p.veiled s j hs, ts, v⟩⟩)
    (fun last v c => upsilon_mem ω ⟨s, pub.deals, st, j, if last then 3 else 2, ⟨none, E.p.veiled s j hs, ts, v⟩⟩ c) v
  exact h
theorem c_mulForms (s ys pub st j pf e) : (E.c ω).mulForms s ys pub st j pf e =
    if pf.masked.length = 2 * (E.box ω).rounds s ys st 2 + 2 then mulFormsP (E.c ω) (E.box ω) s ys pub st j pf e
    else ⟨0, if e = 2 then 1 else 0⟩ := rfl
theorem zerosOf_scalar (s pub k q g i) : E.zerosOf ω Θ s pub k q g i ∈ Set.range (algebraMap Fq (V L)) := by
  simp only [Env.zerosOf]
  split_ifs with h
  exacts [h.choose_spec.1 q g i, ⟨0, map_zero _⟩]
theorem musOf_in (s pub k j pf g) : E.musOf ω Θ s pub k j pf g ∈ inE L (degree s.committee) := by
  simp only [Env.musOf]
  split_ifs with h
  exacts [h.choose_spec.1 g, zero_mem _]
theorem mmask_in (s pub k j pf n) : E.mmask ω Θ s pub k j pf n ∈ inE L (degree s.committee) := by
  have hc := mulCalls_in E ω s ((E.c ω).shapes .none s pub.deals) pub (.pre k) j pf.hashes pf.ts
  have hx : ∀ x t, evL x (mulW (E.c ω) (E.box ω) s ((E.c ω).shapes .none s pub.deals) pub (.pre k) j pf.hashes pf.ts t •
      (tripleAt (listOf (E.c ω) s (.first ((E.c ω).shapes .none s pub.deals)) pub.vals (.pre k)) t).1) ∈ inE L (degree s.committee) := fun x t => by
    rw [map_smul]; exact mul_mem (mulW_in ..) (scalar_inE (triple_scalar E ω _ _ _ _ t x).1)
  have hy : ∀ x t, evL x (tripleAt (listOf (E.c ω) s (.first ((E.c ω).shapes .none s pub.deals)) pub.vals (.pre k)) t).2.1 ∈ inE L (degree s.committee) :=
    fun x t => scalar_inE (triple_scalar E ω _ _ _ _ t x).2.1
  unfold Env.mmask
  dsimp only
  split_ifs
  · have he : ∀ e < 2, ((E.c ω).mulForms s ((E.c ω).shapes .none s pub.deals) pub (.pre k) j pf e).ev
        ((E.c ω).wires .none s pub ((E.c ω).truePt s j)) ∈ inE L (degree s.committee) := fun e he => by
      rw [c_mulForms]
      split_ifs with h1 h2
      · rw [mulFormsP, chainForm_ev]
        interval_cases e
        · exact add_mem (wire_pk_in ..) (mul_mem (hc _).2.1 (sub_mem (extendAt_mem _ (hx _) fun _ => (hc _).1) (wire_pk_in ..)))
        · exact add_mem (wire_pk_in ..) (mul_mem (hc _).2.1 (sub_mem (extendAt_mem _ (hy _) fun _ => (hc _).1) (wire_pk_in ..)))
      · omega
      · simp [Form.ev]
    refine mul_mem (inverse_inE (alg_inE _)) ?_
    exact (masksFor_subS _ (fun v => (hc v).1) (hc _).2.1 (hc _).2.2.1 (hx _) (hy _) (hx _) (hy _) (he 0 (by omega))
      (he 1 (by omega)) n)
  · refine endShift_inS _ (Subalgebra.algebraMap_mem _ _) (fun v => (hc v).1) (hc _).2.1 (hc _).2.2.1
      (fun t => linL_mem _ (fun x => hx x t) _) (fun t => linL_mem _ (fun x => hy x t) _) (sub_mem (sub_mem ?_ ?_) ?_) n
    · simp only [thirdSum, map_sum, map_smul, smul_eq_mul]
      exact sum_mem fun t _ => mul_mem (mulW_in ..) (linL_mem _ (fun x => scalar_inE (triple_scalar E ω _ _ _ _ t x).2.2) _)
    · exact sum_mem fun q _ => sum_mem fun g _ => sum_mem fun i _ => mul_mem (mul_mem (mul_mem (weight_in ..) (omega_in ..))
        (pow_mem (natCast_mem _ _) _)) (scalar_inE (zerosOf_scalar ..))
    · exact sum_mem fun t _ => mul_mem (mulW_in ..) (sub_mem (preVals_in ..) (preVals_in ..))
theorem later_in (s u) : E.later ω Θ σ s u ∈ inE L (degree s.committee) := by
  cases u <;> simp only [Env.later] <;> split
  · exact scalar_inE (zerosOf_scalar ..)
  · exact zero_mem _
  · split_ifs
    exacts [musOf_in .., zero_mem _]
  · exact zero_mem _
  · exact mmask_in ..
  · exact zero_mem _
end Gyre.Async.Coupling
