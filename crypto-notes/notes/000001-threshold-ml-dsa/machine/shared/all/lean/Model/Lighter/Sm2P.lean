import Model.Lighter.Sm2A
import Model.Smooth.DeliverSmooth
/-! A combination of two columns of a uniform matrix, with a unit as one factor, is rarely short. -/
set_option linter.unusedSectionVars false
namespace Lighter.Sm2
open Lean.Grind Sig Sig.Exp Sm
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo pm
open Skel (Dist)
open Sig.Real (ofRat)
open Sig.Assemble (Rq ofInts coef)

theorem half_turn : ∀ d, d < 512 → 0 < d → d * (256 / Nat.gcd d 256) % 512 = 256 := by decide +kernel
theorem periodic {y : Rq} {d : Nat} (h : ∀ i : Int, y.f (i + d) = y.f i) (t : Nat) (i : Int) : y.f (i + (d * t : Nat)) = y.f i := by
  induction t with
  | zero => rw [Nat.mul_zero]; exact congrArg y.f (Int.add_zero i)
  | succ t ih => rw [← ih, ← h (i + (d * t : Nat)), Nat.mul_succ]; congr 1; omega
theorem two_ne : (2 : Fq) ≠ 0 := by decide +kernel
theorem cancel_lt {a b : Nat} (hb : b < 512) (hab : a < b) (y : Rq) (h : (NP.X ^ a - NP.X ^ b) * y = 0) : y = 0 := by
  have e : NP.X ^ a * y = NP.X ^ b * y := by grind
  have p : ∀ i : Int, y.f (i + (b - a : Nat)) = y.f i := fun i => by
    have := congrArg (fun z : Rq => z.f (i + b)) e
    simp only [NP.X_pow, NP.mono_mul_f] at this
    rw [show i + (b - a : Nat) = i + b - a by omega, this]; congr 1; omega
  refine NP.ext' fun i => ?_
  have q := periodic p (256 / Nat.gcd (b - a) 256) i
  have r := half_turn (b - a) (by omega) (by omega)
  generalize (b - a) * (256 / Nat.gcd (b - a) 256) = n at *
  rw [show i + (n : Int) = i + 256 + 512 * (n / 512 : Nat) by omega, y.per_mul, y.anti] at q
  have t := Field.mul_inv_cancel two_ne
  rw [NP.zero_f]
  have : 2 * y.f i = 0 := by grind
  grind
theorem cancel_ne {a b : Nat} (ha : a < 512) (hb : b < 512) (hab : a ≠ b) (y : Rq) (h : (NP.X ^ a - NP.X ^ b) * y = 0) : y = 0 := by
  by_cases c : a < b
  · exact cancel_lt hb c y h
  · exact cancel_lt (a := b) ha (by omega) y (by grind)

variable {k l c0 c1 T : Nat} {α β : Rq}
def comb (l c0 c1 : Nat) (α β : Rq) (v : Nat → Nat) (r : Nat) : Rq := α * matG l v r c0 + β * matG l v r c1
def swapIn (k l c0 c1 : Nat) (α β : Rq) (v : Nat → Nat) (i : Nat) : Nat :=
  if i < k * (l * 256) ∧ i / 256 % l = c0 then ((comb l c0 c1 α β v (i / 256 / l)).coeff (i % 256)).val else v i

theorem place_lt {r c j : Nat} (hr : r < k) (hc : c < l) (hj : j < 256) : 256 * (l * r + c) + j < k * (l * 256) := by
  have := ix_lt hr hc; rw [← Nat.mul_assoc]; omega
theorem swapIn_at (v : Nat → Nat) {r j : Nat} (hr : r < k) (h0 : c0 < l) (hj : j < 256) :
    swapIn k l c0 c1 α β v (256 * (l * r + c0) + j) = ((comb l c0 c1 α β v r).coeff j).val := by
  unfold swapIn
  rw [show (256 * (l * r + c0) + j) / 256 = l * r + c0 by omega, show (256 * (l * r + c0) + j) % 256 = j by omega, ix_mod h0, ix_div h0,
    if_pos ⟨place_lt hr h0 hj, rfl⟩]

theorem swapIn_inj (h0 : c0 < l) (h1 : c1 < l) (hne : c1 ≠ c0) (hα : ∀ y, α * y = 0 → y = 0) {v w : Nat → Nat}
    (hv : ∀ i, i < k * (l * 256) → v i < 𝐪ₙ) (hw : ∀ i, i < k * (l * 256) → w i < 𝐪ₙ)
    (e : swapIn k l c0 c1 α β v = swapIn k l c0 c1 α β w) : v = w := by
  have off : ∀ i, ¬ (i < k * (l * 256) ∧ i / 256 % l = c0) → v i = w i := fun i hi => by
    have := congrFun e i
    unfold swapIn at this
    rwa [if_neg hi, if_neg hi] at this
  funext i
  by_cases hi : i < k * (l * 256) ∧ i / 256 % l = c0
  · have hr : i / 256 / l < k := ix_q (by have := hi.1; rw [← Nat.mul_assoc] at this; omega)
    have pos : 256 * (l * (i / 256 / l) + c0) + i % 256 = i := by rw [← hi.2, Nat.div_add_mod, Nat.div_add_mod]
    generalize i / 256 / l = r at *
    have a : matG l v r c1 = matG l w r c1 := Assemble.ofInts_congr fun j hj => by
      rw [off _ fun h => hne (by rw [← h.2, show (256 * (l * r + c1) + j) / 256 = l * r + c1 by omega, ix_mod h1])]
    have b : comb l c0 c1 α β v r = comb l c0 c1 α β w r := NP.ext_coeff fun j hj => ZP.ext (by
      rw [← swapIn_at v hr h0 hj, ← swapIn_at w hr h0 hj, e])
    unfold comb at b
    rw [a] at b
    have c := hα (matG l v r c0 - matG l w r c0) (by grind)
    have d : matG l v r c0 = matG l w r c0 := by grind
    have f := congrArg (fun z => coef z (i % 256)) d
    have m : i % 256 < 256 := Nat.mod_lt _ (by decide)
    simp only [matG, Assemble.coef_ofInts _ m, pos] at f
    have := hv i hi.1; have := hw i hi.1
    omega
  · exact off i hi

theorem arc_count (hT : 2 * T < 𝐪ₙ) {c : ℝ} (hc : 0 ≤ c) :
    SumLe (fun a : Nat => a < 𝐪ₙ ∧ (a + T) % 𝐪ₙ ≤ 2 * T) (fun _ => c) (((2 * T + 1 : Nat) : ℝ) * c) := by
  have h := (hasSum_range (2 * T + 1) (f := fun _ => c) fun _ _ => hc).ub
  rw [sumTo_const] at h
  exact h.inj (T := fun a : Nat => a < 𝐪ₙ ∧ (a + T) % 𝐪ₙ ≤ 2 * T) (fun a => (a + T) % 𝐪ₙ) (fun a ha => by have := ha.2; omega)
    (fun a b ha hb e => by have := ha.1; have := hb.1; omega)

theorem prod_col (h0 : c0 < l) (σ : ℝ) : prodTo (k * (l * 256)) (fun i => if i / 256 % l = c0 then σ else 1) = (σ ^ 256) ^ k := by
  rw [prodTo_mul_index, ← prodTo_const k]
  refine prodTo_congr fun r _ => ?_
  rw [prodTo_mul_index, prodTo_upd h0]
  have e : ∀ c j, c < l → j < 256 → (l * 256 * r + (256 * c + j)) / 256 % l = c := fun c j hc hj => by
    rw [Nat.mul_right_comm, show (l * r * 256 + (256 * c + j)) / 256 = l * r + c by omega, ix_mod hc]
  rw [prodTo_congr (g := fun _ => σ) (fun j hj => if_pos (e c0 j h0 hj)), prodTo_const,
    prodTo_congr (n := l) (g := fun _ => (1 : ℝ)) (fun c hc => by
      by_cases h : c = c0
      · rw [h, upd_self]
      · rw [upd_ne _ _ h, prodTo_congr (g := fun _ => (1 : ℝ)) (fun j hj => if_neg (by rw [e c j hc hj]; exact h)), prodTo_one]),
    prodTo_one, Semiring.mul_one]

theorem short_rare (h0 : c0 < l) (h1 : c1 < l) (hne : c1 ≠ c0) (hα : ∀ y, α * y = 0 → y = 0) (hT : 2 * T < 𝐪ₙ) (p : (Nat → Nat) → Bool)
    (hp : ∀ v, p v = true → ∀ r j, r < k → j < 256 → (((comb l c0 c1 α β v r).coeff j).val + T) % 𝐪ₙ ≤ 2 * T) :
    ofRat ((E2E.draws (E2E.unifNat 𝐪ₙ) 0 (k * (l * 256))).Pr p) ≤ ((((2 * T + 1 : Nat) : ℝ) * (𝐪ₙ : ℝ)⁻¹) ^ 256) ^ k := by
  have q0 : (0 : ℝ) < (𝐪ₙ : ℝ) := Noise.cast_pos (by decide)
  have i0 : (0 : ℝ) ≤ (𝐪ₙ : ℝ)⁻¹ := Std.le_of_lt (Noise.inv_pos' q0)
  have all : SumLe (fun a : Nat => a < 𝐪ₙ) (fun _ => (𝐪ₙ : ℝ)⁻¹) 1 := by
    have h := (hasSum_range 𝐪ₙ (f := fun _ => (𝐪ₙ : ℝ)⁻¹) fun _ _ => i0).ub
    rwa [sumTo_const, Field.mul_inv_cancel (by grind)] at h
  have H := sumLe_prodTo (k * (l * 256)) (S := fun i (a : Nat) => a < 𝐪ₙ ∧ (i / 256 % l = c0 → (a + T) % 𝐪ₙ ≤ 2 * T))
    (f := fun _ _ => (𝐪ₙ : ℝ)⁻¹) (s := fun i => if i / 256 % l = c0 then ((2 * T + 1 : Nat) : ℝ) * (𝐪ₙ : ℝ)⁻¹ else 1) (fun _ _ _ _ => i0)
    (fun i _ => by
      by_cases h : i / 256 % l = c0
      · rw [if_pos h]; exact (arc_count hT i0).mono (fun a ha => ⟨ha.1, ha.2 h⟩) (fun _ _ => Std.le_refl _)
      · rw [if_neg h]; exact all.mono (fun a ha => ha.1) (fun _ _ => Std.le_refl _))
  rw [prod_col h0, prodTo_const] at H
  have J := H.inj (T := fun v => p v = true ∧ Supp (k * (l * 256)) v ∧ ∀ i, i < k * (l * 256) → v i < 𝐪ₙ) (swapIn k l c0 c1 α β)
    (fun v hv => ⟨fun i hi => by unfold swapIn; rw [if_neg (fun h => by omega)]; exact hv.2.1 i hi, fun i hi => by
      unfold swapIn
      split
      · exact ⟨ZP.val_lt _, fun _ => hp v hv.1 _ _ (ix_q (by rw [← Nat.mul_assoc] at hi; omega)) (Nat.mod_lt _ (by decide))⟩
      · next h => exact ⟨hv.2.2 i hi, fun c => absurd ⟨hi, c⟩ h⟩⟩)
    (fun v w hv hw e => swapIn_inj h0 h1 hne hα hv.2.2 hw.2.2 e)
  refine (Pr_hasSum _ p).least _ ((J.mono (fun _ h => h) fun v hv => ?_).of_supp fun v hv => ?_)
  · rw [dl_pm_draws_unif _ _ hv.2.1 hv.2.2]; exact Std.le_refl _
  · by_cases hs : (E2E.draws (E2E.unifNat 𝐪ₙ) 0 (k * (l * 256))).Supp v
    · refine Or.inl ⟨hv, prodF_range_off hs, fun i hi => Classical.byContradiction fun c => ?_⟩
      have := pm_pos (Skel.prodF_supp hs i (List.mem_range.2 hi))
      unfold E2E.unifNat at this
      rw [pm_unif_zero (fun m => c (List.mem_range.1 m))] at this
      grind
    · right; rw [pm_eq_zero hs]; exact Std.le_refl _
end Lighter.Sm2
