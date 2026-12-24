import Refine.MoulinLines.Proof.Good
import Refine.MoulinLines.Proof.Calls
import Refine.MoulinLines.Proof.Value
/-! # The maps compose to the nonce -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

theorem lays {M : Profile} {e : ℕ → Fp} {σ : Signs M} (h : ∀ t : Fin _, e t = sign (σ t)) : Lays M e (secretOf M σ) := by
  have ho : outerAt M = pointCount M + 2 * M.lines := rfl
  have key (t : ℕ) (ht : t < outerAt M + 2816 * M.attempts) :
      e t = sign (if h : t < outerAt M + 2816 * M.attempts then σ ⟨t, h⟩ else true) := by rw [dif_pos ht]; exact h ⟨t, ht⟩
  exact ⟨fun p => key _ (by have := (points_apart (M := M)).2 p; omega), fun l => key _ (by omega), fun l => key _ (by omega),
    fun v hv => key _ (by omega)⟩
theorem mixes_of {D M first N} (L : Layout D M first N) (G : Good M first) (X : Mixer) :
    (layout.Profile.lines D >>= paley.Paley.new) ⦃ Mixes M ⦄ :=
  spec_bind L.sized.lines fun o hv => (X.made M o hv G.order.1 G.order.2.1 (G.order.2.2.trans (by norm_num))).1
theorem nonce {D M first N} (L : Layout D M first N) (G : Good M first) (F : Factors D M) (X : Mixer)
    (hN : N.nonce = Profile.nonce) : Nonce D M N := by
  intro y σ n w e out hy he hl hout
  let E (t : ℕ) : Fp := if t < outerAt M then joined w (fun i => (e i).val) t else out (t - outerAt M)
  replace hl : Lays M E (secretOf M σ) := lays fun t => by
    simp only [E]
    split
    · next c => exact hl t c
    · next c => exact hout t (not_lt.1 c)
  set s := secretOf M σ
  have ho' : outerAt M = pointCount M + 2 * M.lines := rfl
  have rd (A l k) : read M A E l k = read M A (joined w fun i => (e i).val) l k := by
    have := (points_apart (M := M)).2 (M.point l k)
    simp only [read, E]; rw [if_pos (by omega)]
  have sh (A) (l : M.Line) : short M A E l = short M A (joined w fun i => (e i).val) l := by
    simp only [short, rd]; simp only [E]; rw [if_pos (by omega)]
  have lo (A) (l : M.Line) : long M A E l = long M A (joined w fun i => (e i).val) l := by
    simp only [long, rd]; simp only [E]; rw [if_pos (by omega)]
  choose f hf hb using fun i => spec_imp_exists ((F y (e i)).1 hy (he i).1 (he i).2)
  obtain ⟨U, hU, hM⟩ := spec_imp_exists (mixes_of L G X)
  refine ⟨f, U, hf, hU, fun m v u hu hp => ?_⟩
  choose z hz hc using fun i => spec_imp_exists (hM.2 (u i) (hu i).1 (hu i).2)
  refine ⟨z, hz, fun j => ?_⟩
  have value : ∀ l : M.Line, joined v (fun i => (u i).val) l = (Profile.value (publicOf M (bytes y.val)) s l : ℤ) := fun l => by
    rw [hp l l.isLt, ← value_fp _ G hl, sh, lo]
    simp only [joined, below_vals (hb _).1 l, below_vals (hb _).2 l, short_sum, long_sum]
    rfl
  have mixed : ∀ t : M.Line, t < 2816 * M.attempts → (out t *
      joined v (fun i => held (z i)) t).valMinAbs = Profile.mixed (publicOf M (bytes y.val)) s t := fun t ht => by
    rw [show out t = E (outerAt M + t) by simp [E], hl.outer t ht, ← least_mixed _ G, Profile.mixed]
    simp only [Int.cast_mul, Int.cast_sum, ← value, joined, below_vals (hc _) t, mul_sum]
    rw [sum_comm]
    exact congrArg _ (sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring)
  have := M.fits
  rw [onCode, hN]
  simp only [ofFn_fixed _ _ hy]
  exact Prod.ext (funext fun k => (mixed ⟨_, _⟩ (by show 2816 * j.val + k.val < _; omega)).symm)
    (funext fun k => (mixed ⟨_, _⟩ (by show 2816 * j.val + 1280 + k.val < _; omega)).symm)
end Refine.MoulinLines
