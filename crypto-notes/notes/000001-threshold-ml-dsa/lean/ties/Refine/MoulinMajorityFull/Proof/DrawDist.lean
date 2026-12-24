import Refine.MoulinMajorityFull.Proof.ScanNext
import Rust.MoulinMajorityFull.Funs.EngineGauss
/-! # The weights of a distribution of wide masks or dithers (engine/gauss.rs, engine/widths.rs) -/
open Moulin.Sampler
open Rust moulin_majority_full.engine.gauss moulin_majority_full.engine.gauss.Gaussian moulin_majority_full.engine.widths
noncomputable section
namespace Refine.MoulinMajorityFull.Draw
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Shared.Games Refine.MoulinMajorityFull.Scan
variable [X : MoulinMajority.Rust.Ext]

def chainOf (law : Gaussian) : ℕ × ℕ := (law.draws.val, law.extra.val)
def weightsOf (law : Gaussian) : List ℕ := Moulin.Sampler.weights law.draws.val law.extra.val
/-- The id of a parameter set: 32 for the small one and 128 for the large one. The code has the small set alone. -/
def classNo : Moulin.Proof.Class → ℕ | .c32 => 32 | .c128 => 128

omit X in
@[step] theorem chain_spec : WEIGHTS ⦃ a => nats a.val = (List.range' 1 20).map Moulin.Sampler.w ⦄ := by
  unfold WEIGHTS chain chain_loop
  have f : ∀ i < 20, 7 * Moulin.Sampler.w i < 2 ^ 64 ∧ Moulin.Sampler.w (i - 1) ≤ 7 * Moulin.Sampler.w i ∧
      (1 ≤ i → Moulin.Sampler.w (i + 1) = 7 * Moulin.Sampler.w i - Moulin.Sampler.w (i - 1)) := by decide +kernel
  refine loop.spec_decr_nat (fun x => 20 - x.2.val)
    (fun x => 1 ≤ x.2.val ∧ x.2.val ≤ 20 ∧ ∀ k < x.2.val, (x.1.val[k]!).val = Moulin.Sampler.w (k + 1)) _ _ _ ?_ ⟨by simp, by simp, ?_⟩
  · rintro ⟨a, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    unfold chain_loop.body
    dsimp only
    split
    · have lt : i.val < 20 := by scalar_tac
      obtain ⟨f1, f2, f3⟩ := f i.val lt
      step as ⟨i1, e1⟩
      step with at_spec as ⟨x, ex⟩
      have hx : x.val = Moulin.Sampler.w i.val := by rw [ex, h3 _ (by omega)]; congr 1; omega
      step as ⟨y, ey⟩
      have : (if i = 1#usize then ok 1#u64 else do let i5 ← i - 2#usize; Array.index_usize a i5) ⦃ z => z.val = Moulin.Sampler.w (i.val - 1) ⦄ := by
        split
        · subst i; exact (spec_ok _).2 rfl
        · have : i.val ≠ 1 := by scalar_tac
          step as ⟨i5, e5⟩
          step with at_spec as ⟨z, ez⟩
          rw [ez, h3 _ (by omega)]; congr 1; omega
      step with this as ⟨z, ez⟩
      step as ⟨v, ev⟩
      step with set_spec as ⟨b, eb⟩
      step as ⟨j, ej⟩
      refine ⟨by omega, by omega, fun k hk => ?_, by omega⟩
      rw [eb]
      split
      · subst k; rw [f3 h1]; omega
      · exact h3 k (by omega)
    · refine (spec_ok _).2 (List.ext_getElem (by simp) fun k h _ => ?_)
      have hk : k < 20 := by simpa using h
      have := h3 k (by scalar_tac)
      rw [getElem!_pos a.val k (by simpa using hk)] at this
      simp [nats, this, Nat.add_comm]
  · intro k hk
    obtain rfl : k = 0 := by simpa using hk
    rfl
omit X in
@[step] theorem weights_spec (law : Gaussian) (h : law.draws.val ≤ 20) : Gaussian.weights law ⦃ v => nats v.val = weightsOf law ⦄ := by
  unfold Gaussian.weights weightsOf Moulin.Sampler.weights
  step as ⟨a, ha⟩
  step as ⟨s, hs, hl⟩
  step as ⟨v, hv⟩
  have e : nats v.val = (List.range' 1 law.draws.val).map Moulin.Sampler.w := by
    have : v.val = a.val.take law.draws.val := by
      have : v.slice.val = a.val.take law.draws.val := by simp_all [List.slice]
      exact this
    rw [this, nats, List.map_take, ← nats, ha, ← List.map_take, List.take_range'_of_length_ge h]
  have l : v.val.length ≤ 20 := by have := congrArg List.length e; simp at this; omega
  split
  · step as ⟨w, hw⟩
    rw [hw, nats_append, e, if_neg (by scalar_tac)]; rfl
  · rw [spec_ok, e, if_pos (by scalar_tac)]; simp
omit X in
@[step] theorem sum_spec (law : Gaussian) (h : law.draws.val ≤ 20) (hs : (weightsOf law).sum < 2 ^ 64) :
    sum law ⦃ r => r.val = (weightsOf law).sum ⦄ := by
  unfold sum sum_loop
  step as ⟨v, hv⟩
  rw [← hv] at hs ⊢
  refine span_loop _ (fun p r => r.val = ((nats v.val).take p).sum) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro p it it' r _ hp e I
    have hp : p.val < v.val.length := by simpa using hp
    simp only [sum_loop.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    have s : ((nats v.val).take (p.val + 1)).sum = r.val + x.val := by
      rw [List.sum_take_succ _ _ (by simpa using hp), I, ex]; simp [nats]
    have := (List.take_sublist (p.val + 1) (nats v.val)).sum_le_sum (by simp)
    step as ⟨y, ey⟩
    exact ⟨_, rfl, by omega⟩
  · intro it it' r e I
    simp only [sum_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [I, List.take_of_length_le (by simp)]⟩
omit X in
@[step] theorem top_spec (law : Gaussian) (h : law.draws.val ≤ 20) (hs : (weightsOf law).sum * 155 < 2 ^ 64) :
    Gaussian.top law ⦃ r => r.val = (weightsOf law).sum * 155 ⦄ := by
  unfold Gaussian.top
  step as ⟨i, hi⟩
  step as ⟨s, es⟩
  have l : (Slice.len s).val = 155 := by rw [es]; simp [Array.to_slice]
  step as ⟨n, en⟩
  have : n.val = 155 := by rw [en, UScalar.cast_val_eq, l]; rfl
  step as ⟨r, er⟩
  rw [er, hi, this]
end Refine.MoulinMajorityFull.Draw
