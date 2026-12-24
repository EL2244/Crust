import Sylvanite.Spec.Math.Quantum.Sparse
import Sylvanite.Proof.Math.Quantum.SparseDb
import Sylvanite.Proof.Math.Quantum.AlgCost
/-! The operations of a reduction on sorted lists, and their agreement with the full database. -/
open ENNReal Function
namespace Sylvanite.Quantum
set_option linter.unusedSectionVars false
variable {Q Q₂ Y β K τ α : Type} {R : Q → Type} {R₂ : Q₂ → Type} {RY : Y → Type} [DecidableEq Q]
  [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ q, Nonempty (R₂ q)] {M : Reg Q} {D₂ : Finset Q₂}
  [LinearOrder K] {κ : M.D ↪ K} {T : ℕ}

theorem swap_eq_zero {k} {ψ : Vec (Bas R M)} (h : Raw k ψ) {x b}
    (r : k < raw (update b.2 x none)) : swap x ψ b = 0 := by
  rw [swap_apply, h.zero (r.trans_le (raw_erase_le' _ x)), Finset.sum_eq_zero fun o _ => by
    rw [h.zero (b := put b x o) (r.trans_le (raw_erase_le _ x o)), mul_zero]]
  simp

/-- Below `T` entries the guard never acts. -/
theorem gswap_eq {k} {ψ : Vec (Bas R M)} (h : Raw k ψ) (hk : k < T) (tg b) :
    gswap T tg ψ b = (tg b.1).elim (ψ b) fun x => swap x ψ b := by
  unfold gswap
  cases tg b.1 with
  | none => rfl
  | some x =>
    simp only [Option.elim_some]
    split_ifs with r
    · rfl
    · rw [swap_eq_zero h (by omega), h.zero (by have := raw_erase_le' b.2 x; omega)]

theorem Raw.swapAt {k} {ψ : Vec (Bas R M)} (h : Raw k ψ) (L q) : Raw (k + 1) (swapAt L q ψ) :=
  fun b hb => by
    cases e : target L q b.1 with
    | none => rw [swapAt_of_none e] at hb; exact (h b hb).trans k.le_succ
    | some x =>
      rw [swapAt_of_some e] at hb
      have h₁ := raw_update_le b.2 x (b.2 x)
      have h₂ : ¬ k < raw (update b.2 x none) := fun r => hb (swap_eq_zero h r)
      rw [update_eq_self] at h₁; omega

theorem Raw.read {k} {ψ : Vec (Bas R M)} (h : Raw k ψ) (x o) : Raw k (readKraus x o ψ) :=
  fun b hb => by
    have : Quantum.takeO x o (swap x ψ) b ≠ 0 := by cases o <;> exact hb
    rw [takeO_apply] at this
    split_ifs at this with e
    · have h₂ : ¬ k < raw (update (put b x o).2 x none) := fun r => this (swap_eq_zero h r)
      simp only [put, update_idem] at h₂
      rw [← Option.isNone_iff_eq_none.1 e, update_eq_self] at h₂; omega
    · exact absurd rfl this

theorem sread_res {k} {ψ : Vec (Bas R M)} (h : Raw k ψ) (hk : k < T) (x o) :
    stake x o (sswap (fun _ => some x) (res κ T ψ)) = res κ T (readKraus x o ψ) := by
  rw [sswap_res, stake_res ((h.mono hk.le).gswap _),
    show gswap T (fun _ => some x) ψ = swap x ψ from funext (gswap_eq h hk _)]
  cases o <;> rfl

theorem Raw.proj {k} {ψ : Vec (Bas R M)} (h : Raw k ψ) (p) : Raw k (proj p ψ) :=
  fun b hb => h b fun e => hb (by simp [Quantum.proj, e])

theorem proj_res (p : Db R M → Prop) (ψ : Vec (Bas R M)) :
    proj (fun b : SBas R κ T => p b.2.db) (res κ T ψ) = res κ T (proj (fun b => p b.2) ψ) := rfl

/-- Counts the reflections. -/
def swaps : COp β R R₂ M D₂ ⊕ Y → ℕ
  | .inl (.swap ..) => 1
  | _ => 0

variable [DecidableEq Q₂] (hash : ∀ q, Comp Y RY (R₂ q)) (g : ∀ y, τ → PMF (RY y × τ))

theorem wp_runS_cop (o : COp β R R₂ M D₂) (t) {k ψ} (h : Raw k ψ) (hk : k < T) {f f'}
    (hf : ∀ a φ, Raw (k + swaps (Y := Y) (.inl o)) φ → f a (res κ T φ) = f' a φ) :
    wp ((o.runS (RY := RY) κ T).sim (kstep hash g) t) f (res κ T ψ) =
      wp (kop hash g (.inl o) t) f' ψ := by
  cases o with
  | act I =>
    exact (wp_perform hash g _ _ t f _).trans (Finset.sum_congr rfl fun j _ => hf _ _ (h.onW _))
  | swap L m =>
    rw [COp.runS, wp_perform, kop, wp_map, wp_apply, Fintype.sum_unique, sswap_res,
      show gswap T (target L m.any) ψ = swapAt L m.any ψ from funext (gswap_eq h hk _)]
    exact hf _ _ (h.swapAt L _)
  | ctrl L m =>
    rw [COp.runS, wp_perform, kop, wp_map, wp_apply, Fintype.sum_unique]
    exact hf _ _ (h.ctrl L _)
  | oracle L m =>
    rw [COp.runS, Comp.ask, wp_sim_query]
    refine ex_congr _ fun o _ => ?_
    rw [wp_map, wp_map, wp_apply, wp_apply]
    exact hf _ _ (h.ctrl L _)
  | read x =>
    rw [COp.runS, wp_perform, kop, wp_map, wp_measure]
    exact Finset.sum_congr rfl fun o _ => by
      rw [LinearMap.comp_apply, sread_res h hk]; exact hf _ _ (h.read x o)
  | meas e L =>
    rw [COp.runS, wp_sim_map, wp_perform, kop, wp_map, cmeas, wp_map, wp_measure]
    exact Finset.sum_congr rfl fun i _ => by
      rw [proj_res fun d => e (view L d) = i.1]; exact hf _ _ (h.proj _)

theorem wp_runS {c : CProg β R R₂ M D₂ Y RY α} {n} (hc : c.Cost swaps n) (f : α × τ → ℝ≥0∞)
    {k t ψ} (h : Raw k ψ) (hk : k + n < T) :
    wp ((c.runS κ T).sim (kstep hash g) t) (out f) (res κ T ψ) =
      wp (c.sim (kop hash g) t) (out f) ψ := by
  induction hc generalizing k t ψ with
  | pure a n => exact congrArg (f _ * ·) (nsq_res (h.mono (by omega)))
  | sample p c n _ ih => exact ex_congr _ fun b _ => ih b h hk
  | query x c n _ ih =>
    rw [wp_sim_query]
    refine (wp_sim_bind (kstep hash g) _ _ t _ _).trans ?_
    cases x with
    | inl o => exact wp_runS_cop hash g o t h (by omega) fun a φ hφ => ih a.1 hφ (by omega)
    | inr y =>
      refine (wp_sim_query ..).trans (ex_congr _ fun a _ => ?_)
      exact ih a.1 h (by omega)

/-- With fewer than `T` reflections, the program on lists of at most `T` entries has the law of
the program on the full database. -/
theorem den_runS {c : CProg β R R₂ M D₂ Y RY α} {n} (hc : c.Cost swaps n) (hn : n < T) (t : τ) :
    (den hash (c.runS κ T)).run g t = (den hash c.run).run g t := by
  classical
  ext a
  have e : ∀ p : PMF (α × τ), p a = Ex p fun o => if o = a then 1 else 0 := fun p => by
    rw [Ex, tsum_eq_single a] <;> simp +contextual
  rw [e, e, ex_den, ex_den, wp_run]
  exact wp_runS hash g hc _ raw_start (by omega)

omit [DecidableEq Q₂] in
theorem cost_swaps {c : CProg β R R₂ M D₂ Y RY α} {n}
    (h : c.Cost (Sum.elim (Price.op ⟨0, 1, 0, 0, 0, 0⟩) fun _ => 0) n) : c.Cost swaps n :=
  h.mono_weight fun x => by rcases x with (_ | _ | _ | _ | _ | _) | _ <;> exact le_rfl

end Sylvanite.Quantum
