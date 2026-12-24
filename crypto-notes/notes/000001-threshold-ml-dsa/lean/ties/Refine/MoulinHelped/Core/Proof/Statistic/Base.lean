import Refine.MoulinCore.Proof.Pick.Loops
import Refine.MoulinHelped.Core.Proof.Ntt.All
import Refine.MoulinHelped.Core.Proof.Params.Base
import Rust.Std.SpecLoop
open Refine.Moulin Moulin MoulinHelped
namespace Refine.Helped.Gate
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_core
open Refine.Moulin.Steer (map_ofFn push_get)

theorem rowIs_of {c : params.Params} {k : Proof.Class} (h : ClassReads c k) : RowIs c k.row := by
  obtain ⟨a, b, -, -, -, -, u, v, -⟩ := h
  refine ⟨(map_ofFn _ _ _).2 ⟨c.scales.property, fun i => ?_⟩, (map_ofFn _ _ ![k.row.wlo, k.row.whi]).2 ⟨c.window.property, fun i => ?_⟩⟩
  · rw [getElem!_pos _ _ (by rw [c.scales.property]; exact i.isLt)]; fin_cases i; exacts [a, b]
  · rw [getElem!_pos _ _ (by rw [c.window.property]; exact i.isLt)]; fin_cases i; exacts [u, v]

@[simp] theorem n_val : ntt.N.val = 256 := by unfold ntt.N; rfl
theorem gram_spec : statistic.GRAM ⦃ r => r.val = 3072 ⦄ := by
  unfold statistic.GRAM dist.COORDINATES ntt.N; step*
theorem coin_spec : statistic.MASKED_NOISE ⦃ r => r.val = 3200 ⦄ := by
  unfold statistic.MASKED_NOISE
  refine spec_bind gram_spec fun g hg => ?_
  step*
theorem weight_val : statistic.WEIGHT.val = -12 := by unfold statistic.WEIGHT; rfl
theorem modulus_spec : field.Fp.Insts.Moulin_coreFieldScalar.MODULUS ⦃ r => r.val = P ⦄ := by
  unfold field.Fp.Insts.Moulin_coreFieldScalar.MODULUS field.P field.Q
  step*
theorem scale_spec {k : params.Params} {r : Row} (h : RowIs k r) (b : Usize) :
    k.scale b ⦃ x => (x.val : Fp) = scaleOf r b.val ⦄ := by
  have e : params.PART_1.val = 5 := by unfold params.PART_1; rfl
  have get := (map_ofFn _ _ _).1 h.1
  unfold params.Params.scale scaleOf
  split <;> rename_i c
  · refine spec_mono (Steer.array_get _ _ (by decide)) fun x hx => ?_
    rw [if_neg (by scalar_tac), hx, show (k.scales.val[(1#usize).val]!).val = _ from get.2 1]; simp
  · refine spec_mono (Steer.array_get _ _ (by decide)) fun x hx => ?_
    rw [if_pos (by scalar_tac), hx, show (k.scales.val[(0#usize).val]!).val = _ from get.2 0]; simp

/-- The words hold m values mod P. -/
def Has (l : List U64) (m : ℕ) (f : ℕ → Fp) : Prop := l.length = m ∧ ∀ x < m, l[x]!.val = (f x).val
variable {m : ℕ} {f : ℕ → Fp}
theorem has_nil (f : ℕ → Fp) : Has [] 0 f := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem has_iff {l : List U64} : Has l m f ↔ Below P l fun i : Fin m => f i :=
  ⟨fun h => (map_ofFn _ _ _).2 ⟨h.1, fun i => h.2 i i.isLt⟩,
    fun h => let g := (map_ofFn _ _ _).1 h; ⟨g.1, fun x hx => g.2 ⟨x, hx⟩⟩⟩
theorem Has.push {l : List U64} (h : Has l m f) {y : U64} (hy : y.val = (f m).val) : Has (l ++ [y]) (m + 1) f := by
  refine ⟨by simp [h.1], fun x hx => ?_⟩
  rw [push_get, h.1]; split
  · subst x; exact hy
  · exact h.2 x (by omega)
theorem Has.read {w : Slice U64} (h : Has w.val m f) (i : Usize) (hi : i.val < m) :
    w.index_usize i ⦃ x => x.val = (f i.val).val ⦄ :=
  spec_mono (Steer.slice_get w i (h.1 ▸ hi)) fun _ e => e ▸ h.2 _ hi
theorem grow (body : Steer.Span × alloc.vec.Vec U64 → Result (ControlFlow (Steer.Span × alloc.vec.Vec U64) (alloc.vec.Vec U64)))
    (n : Usize) (v : alloc.vec.Vec U64) (h0 : Has v.val m f) (small : m + n.val < 2 ^ 16) (step : Usize → Result U64)
    (hs : ∀ (i : Usize) it it' v, core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (some i, it') →
      body (it, v) = (do let x ← step i; let v' ← v.push x; ok (.cont (it', v'))))
    (hd : ∀ it v, core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none, it) → body (it, v) = ok (.done v))
    (hP : ∀ i : Usize, i.val < n.val → step i ⦃ x => x.val = (f (m + i.val)).val ⦄) :
    loop body (⟨0#usize, n⟩, v) ⦃ r => Has r.val (m + n.val) f ⦄ := by
  refine Rust.range_loop _ n.val (fun k v => Has v.val (m + k) f) _ _ _ rfl (by simp) h0 ?_
    fun it v e h => hd it v e ▸ (spec_ok _).2 ⟨v, rfl, h⟩
  intro i it it' v hi e h
  rw [hs i it it' v e]
  refine spec_bind (hP i hi) fun x hx => spec_bind (alloc.vec.Vec.push_spec v x (by have := h.1; scalar_tac)) fun v' e' => ?_
  exact (spec_ok _).2 ⟨v', rfl, e' ▸ h.push hx⟩
end Refine.Helped.Gate
