import Refine.MoulinMajorityFull.Proof.Game.Run.CodeField
import Refine.MoulinMajorityFull.Proof.PackedCheckSyl
import Refine.MoulinMajorityFull.Proof.PointsMath
import MoulinMajority.Model.PackedParty
open Moulin MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Finset Moulin.Proof MoulinMajority

open Classical in
theorem weight_fst {ι : Type} (x : ι → ℕ) (s : Finset ι) (a : ι) (e : ℕ) :
    (weight x s a e).1 = ∏ b ∈ s.erase a, (((e : Fp) - x b) * ((x a : Fp) - x b)⁻¹) := by
  rw [weight, Prod.fst_prod]
  refine prod_congr rfl fun b _ => ?_
  simp

open Classical in
theorem wtL_weight {ι : Type} (l : List ι) (hl : l.Nodup) (x : ι → ℕ)
    (hx : Set.InjOn (fun j => (x j : Fp)) {j | j ∈ l}) {a : ι} (ha : a ∈ l) (s : Finset ι) (hs : ∀ j, j ∈ s ↔ j ∈ l) (e : ℕ) :
    wtL (l.map fun j => (x j : Fp)) (x a : Fp) (e : Fp) = (weight x s a e).1 := by
  rw [wtL, prod_filter_map l hl _ hx ha, prod_filter_map l hl _ hx ha, weight_fst, prod_mul_distrib, prod_inv_distrib]
  have hE : l.toFinset.erase a = s.erase a := by ext j; simp [hs]
  rw [hE]

def slotPts (k : ℕ) : List Fp := (List.range k).map fun s => (slotAt s : Fp)

theorem slotAt_lt {s : ℕ} (hs : s < 256) : slotAt s < 384 := by unfold slotAt; split <;> omega

theorem slotAt_inj {k : ℕ} (hk : k ≤ 256) : Set.InjOn (fun s => (slotAt s : Fp)) {j | j ∈ List.range k} := by
  intro a ha b hb e
  have ha : a < k := List.mem_range.1 ha
  have hb : b < k := List.mem_range.1 hb
  have hP : 384 < P := by unfold P; norm_num
  have e' := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
  rw [Nat.mod_eq_of_lt ((slotAt_lt (by omega)).trans hP), Nat.mod_eq_of_lt ((slotAt_lt (by omega)).trans hP)] at e'
  unfold slotAt at e'
  split_ifs at e' <;> omega

theorem lagr_slot {k : ℕ} (hk : k ≤ 256) {s : ℕ} (hs : s < k) (x : ℕ) :
    (lagrL (slotPts k) (x : Fp)).getD s 0 = (weight slotAt (range k) s x).1 := by
  have hl := List.nodup_range (n := k)
  have := wtL_weight (List.range k) hl slotAt (slotAt_inj hk) (List.mem_range.2 hs) (range k) (by simp) x
  rw [← this, lagrL, slotPts, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_range hs]
  rfl

def turned (step : ℕ) (x : Kp) : Kp := ofCoords fun c => if c.val / step % 2 = 1 then -Check.coords x c else Check.coords x c
theorem coords_turned (step : ℕ) (x : Kp) (c : Fin 8) :
    Check.coords (turned step x) c = if c.val / step % 2 = 1 then -Check.coords x c else Check.coords x c := by simp [turned, ofCoords]
def invC (x : Kp) : Kp :=
  let first := turned 1 x; let even := x * first; let second := turned 2 even; let fourth := even * second
  let third := turned 4 fourth
  (Check.coords (fourth * third) 0)⁻¹ • (first * second * third)

theorem turned_eq_zero {step : ℕ} {x : Kp} (h : turned step x = 0) : x = 0 := by
  refine Check.coords.injective (funext fun c => ?_)
  have := coords_turned step x c
  rw [h, map_zero] at this
  rw [map_zero]
  split_ifs at this
  · exact neg_eq_zero.1 this.symm
  · exact this.symm
theorem even_odd (x : Kp) : let e := Check.coords (x * turned 1 x); e 1 = 0 ∧ e 3 = 0 ∧ e 5 = 0 ∧ e 7 = 0 := by
  simp only [Run.vals4_mul', Run.folded', Fin.sum_univ_eight, coords_turned]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring
theorem fourth_odd {x : Kp} (h : Check.coords x 1 = 0 ∧ Check.coords x 3 = 0 ∧ Check.coords x 5 = 0 ∧ Check.coords x 7 = 0) :
    let e := Check.coords (x * turned 2 x); e 1 = 0 ∧ e 2 = 0 ∧ e 3 = 0 ∧ e 5 = 0 ∧ e 6 = 0 ∧ e 7 = 0 := by
  simp only [Run.vals4_mul', Run.folded', Fin.sum_univ_eight, coords_turned]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h] <;> ring
theorem norm_const {x : Kp} (h : Check.coords x 1 = 0 ∧ Check.coords x 2 = 0 ∧ Check.coords x 3 = 0 ∧ Check.coords x 5 = 0 ∧ Check.coords x 6 = 0 ∧ Check.coords x 7 = 0) :
    x * turned 4 x = algebraMap Fp Kp (Check.coords (x * turned 4 x) 0) := by
  refine Check.coords.injective (funext fun c => ?_)
  rw [show Check.coords (algebraMap Fp Kp _) c = _ from Run.vals_map' 7 (by decide) _ c]
  simp only [Run.vals4_mul', Run.folded', Fin.sum_univ_eight, coords_turned]
  fin_cases c <;> simp [h] <;> ring

theorem invC_eq (x : Kp) : invC x = x⁻¹ := by
  unfold invC
  set first := turned 1 x
  set second := turned 2 (x * first)
  set third := turned 4 (x * first * second)
  have key := norm_const (fourth_odd (even_odd x))
  change x * first * second * third = algebraMap Fp Kp (Check.coords (x * first * second * third) 0) at key
  set N := Check.coords (x * first * second * third) 0
  show N⁻¹ • (first * second * third) = x⁻¹
  by_cases hN : N = 0
  · have h1 (h : x * first = 0) : x = 0 := (mul_eq_zero.1 h).elim id turned_eq_zero
    have h2 (h : x * first * second = 0) : x = 0 := h1 ((mul_eq_zero.1 h).elim id turned_eq_zero)
    have hx0 : x = 0 := h2 ((mul_eq_zero.1 (by rw [key, hN, map_zero] : x * first * second * third = 0)).elim id turned_eq_zero)
    rw [hN, inv_zero, zero_smul, hx0, inv_zero]
  · refine eq_inv_of_mul_eq_one_right ?_
    rw [Algebra.smul_def, mul_left_comm, ← mul_assoc x, ← mul_assoc x, key, ← map_mul, inv_mul_cancel₀ hN, map_one]

theorem scaled_unmix (h : ℕ → Kp) (p : ℕ) :
    (if p < 256 then ((256 : Fp)⁻¹) • stageG h 256 p else h p) = unmix h p := by
  unfold unmix
  split_ifs with hp
  · rw [stageG_mix h hp]
  · rfl

theorem omega_code {G : Setup} (t : MoulinMajority.Task G) (r σ : Kp) (x i : ℕ) (wt : ℕ → Fp)
    (hw : ∀ s < t.slots, wt s = (weight slotAt (range t.slots) s x).1) :
    ∑ s ∈ range t.slots, unmix (fun p => r ^ (p % polysPerUnit t) * σ ^ (p / polysPerUnit t + 1)) (polysPerUnit t * s + i) *
      (wt s • (σ ^ (s + 1))⁻¹) = mixWeight t r σ i x := by
  unfold mixWeight
  refine sum_congr rfl fun s hs => ?_
  rw [hw s (mem_range.1 hs), mul_smul_comm]
end Refine.MoulinMajorityFull.Packed
