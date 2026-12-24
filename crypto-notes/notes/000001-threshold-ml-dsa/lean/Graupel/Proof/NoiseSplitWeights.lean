import Common.Tools.Challenge
import Graupel.Proof.NoiseSplitDot
import Graupel.Proof.NoiseSplitLayers
open Common
noncomputable section
namespace Graupel.Proof.Noise.Walk
open Finset Graupel.Proof.Rows Graupel.Proof.Noise.Name Graupel.Proof.Rows.Name
open Graupel.RingOk (X zeta7 zeta11)

theorem exponent_eq {p g n : ℕ} (hp : p ≠ 0) (inj : ∀ i j : Fin n, g ^ i.val % p = g ^ j.val % p → i = j) {i j : Fin n}
    (h : unitRoot p ^ g ^ i.val = unitRoot p ^ g ^ j.val) : i = j := by
  have z := unitRoot_prim hp
  rw [pow_mod_of_pow_eq_one z.pow_eq_one, pow_mod_of_pow_eq_one z.pow_eq_one (g ^ j.val)] at h
  exact inj _ _ (z.pow_inj (Nat.mod_lt _ (Nat.pos_of_ne_zero hp)) (Nat.mod_lt _ (Nat.pos_of_ne_zero hp)) h)
theorem above_own (hR : Ring) (f : Emb → ℂ) : above f (RingSk.val.toRingHom (RingSk.ofOk X)) =
    ∑ m : Fin 4 × Fin 6 × Fin 10, f (after RingSk.val.toRingHom (auto (1, m.1, m.2.1, m.2.2))) := by
  classical
  let F (m : Fin 4 × Fin 6 × Fin 10) : Emb := after RingSk.val.toRingHom (auto (1, m.1, m.2.1, m.2.2))
  have A (m : Fin 4 × Fin 6 × Fin 10) := hR.2.1 (1, m.1, m.2.1, m.2.2) odd_one
  have inj : Function.Injective F := fun m m' e => by
    have at' (y : RingSk) : (auto (1, m.1, m.2.1, m.2.2) y : ℂ) = auto (1, m'.1, m'.2.1, m'.2.2) y := RingHom.congr_fun e y
    have a := at' RingSk.zeta5; have b := at' (RingSk.ofOk zeta7); have c := at' (RingSk.ofOk zeta11)
    rw [(A m).2.2.1, (A m').2.2.1] at a
    rw [(A m).2.2.2.1, (A m').2.2.2.1] at b
    rw [(A m).2.2.2.2.1, (A m').2.2.2.2.1] at c
    exact Prod.ext (exponent_eq (p := 5) (by norm_num) (by decide) a)
      (Prod.ext (exponent_eq (p := 7) (by norm_num) (by decide) b) (exponent_eq (p := 11) (by norm_num) (by decide) c))
  refine Eq.trans ?_ (sum_map univ ⟨F, inj⟩ f)
  rw [above]
  refine sum_congr (eq_of_subset_of_card_le (fun σ h => ?_) ?_).symm fun _ _ => rfl
  · obtain ⟨m, -, rfl⟩ := mem_map.1 h
    exact mem_filter.2 ⟨mem_univ _, congrArg RingSk.val.toRingHom ((A m).2.1.trans (pow_one _))⟩
  · rw [card_map, hR.1.2.2.2.1 _ (mem_image_of_mem _ (mem_univ _))]; simp
theorem trace_dual (hR : Ring) (hD : Dual) (W : Weights) (y : Parts) : trace (dual W * RingSk.element y) = 385 * poly (weigh W y) := by
  have := hD W y _ (mem_image_of_mem _ (mem_univ RingSk.val.toRingHom))
  rw [above_own hR] at this
  refine (show Function.Injective RingSk.val.toRingHom from Subtype.val_injective) ?_
  rw [trace, maps_apply, poly, map_mul, map_ofNat, map_sum, map_sum]
  simp only [map_pow, zsmul_eq_mul, map_mul, map_intCast, ← this, mul_sum]
  exact sum_congr rfl fun m _ => by simp only [after, RingHom.comp_apply, RingHom.coe_coe]; ring
def undo (n : ℕ) : ℤ := 385 * inverseMod (385 * n) Q
theorem poly_smul (a : ℤ) (g : Fin 256 → ℤ) : poly (fun i => a * g i) = a * poly g := by
  simp only [poly, mul_smul, ← smul_sum]; exact zsmul_eq_mul ..
theorem trace_scaled (hR : Ring) (hD : Dual) {h : Hidden} {c y} (H : Cong (primes 6 0) (h.phase false c) (RingSk.element y)) (W n) :
    ∃ k, trace (h.phase false (scaled W n c)) = poly (fun i => undo n * weigh W y i) + Q * k := by
  obtain ⟨k, hk⟩ := (cong_iff ..).1 H
  refine ⟨trace (dual W * inverseMod (385 * n) Q * k), ?_⟩
  have : h.phase false (scaled W n c) = inverseMod (385 * n) Q • (dual W * RingSk.element y) + Q • (dual W * inverseMod (385 * n) Q * k) := by
    rw [phase_eq, scaled, map_smul, ← phase_eq, hk, smul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]; ring
  rw [this, map_add, map_nsmul, map_nsmul, trace_dual hR hD, poly_smul, undo, nsmul_eq_mul, nsmul_eq_mul]
  push_cast; ring
theorem undo_mod : (80 * undo 80) % Q = 1 ∧ (128 * undo 128) % Q = 1 := by decide +kernel
theorem mk_undo {n a : ℤ} (h : n * a % Q = 1) (x : ℤ) (y : RingOk) : mk ((n * (a * x)) • y) = mk (x • y) := by
  refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ⟨(n * a / Q * x) • y, ?_⟩)
  have e := Int.mul_ediv_add_emod (n * a) Q
  rw [h] at e
  rw [← sub_smul, show n * (a * x) - x = Q * (n * a / Q * x) by linear_combination (-x) * e, mul_smul, zsmul_eq_mul,
    Int.cast_natCast]
theorem poly_turned {s : ℕ} (hs : s ≤ 256) (m : Fin 256 → ℤ) : RingSk.ofOk X ^ s * poly m = poly (turned s m) := by
  have inj : Function.Injective fun i : Fin 256 => Fin.ofNat 256 (i + 256 - s) := fun i j e => Fin.ext (by
    have := congrArg Fin.val e; simp only [Fin.val_ofNat] at this; omega)
  rw [poly, poly, mul_sum]
  refine (Fintype.sum_bijective _ (Finite.injective_iff_bijective.1 inj) _ _ fun i => ?_).symm
  rw [turned, mul_smul_comm, ← pow_add, Fin.val_ofNat]
  split_ifs with le
  · rw [one_mul, show s + (i.val + 256 - s) % 256 = i by omega]
  · rw [neg_one_mul, X_flip (a := s + (i.val + 256 - s) % 256) (b := i) (by omega), neg_smul, smul_neg]

theorem size_chal {c : Challenge} (h : GoodChallenge c) : ∑ i, |(-c) i| = 49 := by
  obtain ⟨⟨o, rfl⟩, -, -, -, w⟩ := h
  have e (k) : |(-sampleInBall o) k| = if sampleInBall o k ≠ 0 then 1 else 0 := by
    rcases sampleInBall_trit o k with h | h | h <;> simp [h]
  rw [sum_congr rfl fun k _ => e k, sum_boole]; exact_mod_cast w
theorem size_filled {c : Challenge} (h : GoodChallenge c) : ∑ i, |(-filled c) i| ≤ 400 := by
  have hf : ∑ k : Fin 256 with 1 ≤ k.val ∧ k.val ≤ 127, polyMul c (polyConj c) k ^ 2 ≤ 1250 := h.2.1
  have e (i : Fin 256) : |(-filled c) i| = (if i = 0 then 1 else 0) + if 1 ≤ i.val ∧ i.val ≤ 127 then |polyMul c (polyConj c) i| else 0 := by
    rw [Pi.neg_apply, abs_neg, filled]
    by_cases z : i = 0
    · subst z; simp [autocorrelation]
    · have : i.val ≠ 0 := fun e => z (Fin.ext e)
      rw [if_neg z, zero_add]
      split_ifs with a b b
      · rw [autocorrelation, if_neg fun e => this (congrArg Fin.val e)]; rfl
      · omega
      · omega
      · rfl
  have cs := sq_sum_le_card_mul_sum_sq (s := univ.filter fun k : Fin 256 => 1 ≤ k.val ∧ k.val ≤ 127) (f := fun k => |polyMul c (polyConj c) k|)
  rw [show #(univ.filter fun k : Fin 256 => 1 ≤ k.val ∧ k.val ≤ 127) = 127 by decide +kernel] at cs
  simp only [sq_abs] at cs
  simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, if_true, ← sum_filter]
  have := abs_le_of_sq_le_sq' (b := 399) (cs.trans (by push_cast; linarith)) (by norm_num)
  linarith [this.2]
theorem size_fails : ∀ k g, ∑ i, |fails k g i| = 11 := by decide +kernel
end Graupel.Proof.Noise.Walk
