import Refine.GlazeJoined.Proof.Keys.Check
/-! # The key check on a rest of constant polynomials -/
noncomputable section
namespace Refine.GlazeJoined.Held
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes)
open Fips204 (R)
open Mldsa (par read read_spec set_get Gives)
open Glaze (Words64 Small Ints Vec cshake digest ip text strs setOf setMask N_val draw_new_spec fill_spec)
open Glaze.Listed (slice_read rises each nats_get step_up signed verdict)
open Glaze.Dealer (polys Matrix KeyIs bind_ok ok_inj)
open Mldsa (intProduct)
open Glaze.Listed
open Glaze.Nonce (adjoint ofFn_get sq_range get_fin)

def const (c : ℤ) : R := .ofFn fun i => if i.val = 0 then c else 0
theorem const_get (c : ℤ) (i : ℕ) : (const c)[i]! = if i = 0 then c else 0 := by
  by_cases h : i < 256
  · exact ofFn_get _ i h
  · rw [getElem!_neg (const c) i h, if_neg (by omega)]; rfl
theorem const_fin (c : ℤ) (i : Fin 256) : (const c)[i] = if i = 0 then c else 0 := by
  rw [get_fin, const_get]; exact if_congr Fin.val_eq_zero_iff rfl rfl
theorem const_mul (a b : ℤ) : intProduct (const a) (const b) = const (a * b) := Vector.ext fun k hk => by
  rw [intProduct, Vector.getElem_ofFn, sum_eq_single 0 (fun e _ he => by rw [const_fin b e, if_neg he, mul_zero]) (fun h => (h (mem_univ _)).elim),
    if_pos (Fin.zero_le _), const_fin, const_fin, sub_zero, if_pos rfl, ← getElem!_pos (const _) k hk, const_get]
  simp only [Fin.ext_iff, Fin.val_zero]; split <;> simp
theorem const_adjoint (a : ℤ) : adjoint (const a) = const a := Vector.ext fun k hk => by
  rw [adjoint, Vector.getElem_ofFn, ← getElem!_pos (const _) k hk, const_get]
  by_cases c : k = 0
  · subst c; rw [if_pos (by rfl), if_pos rfl, ← getElem!_pos (const _) 0 hk, const_get, if_pos rfl]
  · have n : (⟨k, hk⟩ : Fin 256) ≠ 0 := fun e => c (congrArg Fin.val e)
    rw [if_neg n, if_neg c, const_fin, if_neg (neg_ne_zero.2 n), neg_zero]
theorem const_sq (a : ℤ) : Glaze.sq (const a).toList = a ^ 2 := by
  rw [sq_range, sum_eq_single 0 (fun e _ he => by rw [const_get, if_neg he]; rfl) (fun h => (h (by simp)).elim), const_get, if_pos rfl]
theorem waves : (∀ z < 128, cosine 0 z = 2 ^ 48) ∧ ∀ t < 128, t ≠ 0 → |∑ z ∈ range 128, cosine t z| ≤ 2 ^ 12 := by
  refine ⟨fun z _ => by rw [cosine, zero_mul]; decide +kernel, fun t ht t0 => ?_⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.pi * t / 256 := ⟨_, rfl⟩
  have tel (n : ℕ) : 2 * Real.sin θ * ∑ z ∈ range n, Real.cos (θ * (2 * z + 1)) = Real.sin (θ * (2 * n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih, show θ * (2 * (n + 1 : ℕ)) = θ * (2 * n + 1) + θ by push_cast; ring,
        show θ * (2 * n) = θ * (2 * n + 1) - θ by ring, Real.sin_add, Real.sin_sub]; ring
  have t1 : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero t0
  have t2 : (t : ℝ) < 128 := by exact_mod_cast ht
  have pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by rw [hθ]; have := Real.pi_pos; positivity) (by rw [hθ]; nlinarith [Real.pi_pos])
  have zero : ∑ z ∈ range 128, Real.cos (θ * (2 * z + 1)) = 0 := by
    have := tel 128
    rw [show θ * (2 * (128 : ℕ)) = t * Real.pi by rw [hθ]; push_cast; ring, Real.sin_nat_mul_pi] at this
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have : |((∑ z ∈ range 128, cosine t z : ℤ) : ℝ)| ≤ 2 ^ 12 := by
    rw [show ((∑ z ∈ range 128, cosine t z : ℤ) : ℝ) = ∑ z ∈ range 128, ((cosine t z : ℝ) - 2 ^ 48 * Real.cos (θ * (2 * z + 1))) by
      rw [sum_sub_distrib, ← mul_sum, zero, mul_zero, sub_zero, Int.cast_sum]]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 19 fun z _ => ?_).trans (by norm_num))
    rw [show θ * (2 * z + 1) = Real.pi * t * (2 * z + 1) / 256 by rw [hθ]; ring]; exact cos_err t z
  exact_mod_cast this

variable (ρ : Row) (a b D : ℤ)
/-- The value a on the first part, and b on the second. -/
def flat : List R := (List.range (ρ.l + ρ.k)).map fun j => const (if j < ρ.l then a else b)
def load : ℤ := (ρ.l * (a * a) * (ρ.v₁.2 * 2 ^ 64)).tdiv (ρ.v₁.1 * D ^ 2) + (b * b * (ρ.v₀.2 * 2 ^ 64)).tdiv (ρ.v₀.1 * D ^ 2) +
  ((ρ.k - 1 : ℕ) * (b * b) * (ρ.v₂.2 * 2 ^ 64)).tdiv (ρ.v₂.1 * D ^ 2)
def aim : ℤ := ρ.scale / 2 ^ 20 * (max (Glaze.rounded (load ρ a b D * cover ρ) 64) (2 ^ 44) * 2 ^ 64).sqrt / 2 ^ 76
def head : ℤ := let c := (2 ^ 86 + 128 * (aim ρ a b D * 2 ^ 48)) / 2 ^ 87; c + (1 - (2 ^ 48 * c - 2 ^ 16 * aim ρ a b D) / 2 ^ 48)
def Passing : Prop := 1 ≤ ρ.k ∧ 0 ≤ 2 * ρ.half - 2 ^ 72 / 10 ^ 6 - 2 ^ 12 - ρ.tau * load ρ a b D ∧ |aim ρ a b D| ≤ 2 ^ 60 ∧ |head ρ a b D| ≤ 29524 ∧
  0 ≤ ρ.b ^ 2 - ρ.tau * head ρ a b D ^ 2
instance : Decidable (Passing ρ a b D) := by unfold Passing; infer_instance
theorem check_flat (h : Passing ρ a b D) : Glaze.Listed.check ρ (flat ρ a b) D = .ok (const (head ρ a b D), const (load ρ a b D)) := by
  obtain ⟨k1, room0, aim0, head0, pad⟩ := h
  have part (u v : ℕ) (c : ℤ) (hv : v ≤ ρ.l + ρ.k) (e : ∀ j ∈ Ico u v, (if j < ρ.l then a else b) = c) (i : Fin 256) :
      Glaze.KeyCheck.part (flat ρ a b) u v i = if i.val = 0 then (v - u : ℕ) * (c * c) else 0 := by
    rw [Glaze.KeyCheck.part, sum_congr rfl fun j hj => show _ = (if i.val = 0 then c * c else 0) by
      rw [flat, getElem!_pos _ j (by have := mem_Ico.1 hj; simp; omega), List.getElem_map, List.getElem_range, e j hj, const_adjoint, const_mul, get_fin, const_get],
      sum_const, Nat.card_Ico, nsmul_eq_mul]
    split <;> simp
  have g : gamma ρ (flat ρ a b) D = const (load ρ a b D) := congrArg Vector.ofFn (funext fun i => by
    rw [part 0 ρ.l a (by omega) (fun j hj => if_pos (mem_Ico.1 hj).2), part ρ.l (ρ.l + 1) b (by omega) (fun j hj => if_neg (by have := mem_Ico.1 hj; omega)),
      part (ρ.l + 1) (ρ.l + ρ.k) b le_rfl (fun j hj => if_neg (by have := mem_Ico.1 hj; omega)), show ρ.l + ρ.k - (ρ.l + 1) = ρ.k - 1 by omega]
    split <;> simp [load])
  have root (c : ℤ) (p : ℕ → ℤ) (h0 : p 0 = c) (hp : ∀ t ∈ Ico 1 128, p t = 0) (z) : atRoot p z = 2 ^ 48 * c := by
    rw [atRoot, h0, sum_eq_zero fun t ht => by rw [hp t ht, zero_mul], mul_zero, add_zero]
  have off (c : ℤ) (t : ℕ) (ht : t ∈ Ico 1 128) : (const c)[t]! = 0 := by rw [const_get, if_neg (by have := mem_Ico.1 ht; omega)]
  have tg (z) : target ρ ((const (load ρ a b D))[·]!) z = aim ρ a b D := by
    rw [target, root _ _ (const_get _ 0) (off _), if_pos rfl, Int.mul_ediv_cancel_left _ (by norm_num)]; rfl
  have c0 : Glaze.Listed.cut ρ ((const (load ρ a b D))[·]!) 0 = (2 ^ 86 + 128 * (aim ρ a b D * 2 ^ 48)) / 2 ^ 87 := by
    rw [Glaze.Listed.cut, if_pos rfl, sum_congr rfl fun z hz => by rw [tg, waves.1 z (mem_range.1 hz)], sum_const, card_range]; rfl
  have ct (t) (ht : t ∈ Ico 1 128) : Glaze.Listed.cut ρ ((const (load ρ a b D))[·]!) t = 0 := by
    obtain ⟨t1, t2⟩ := mem_Ico.1 ht
    have : |aim ρ a b D * ∑ z ∈ range 128, cosine t z| ≤ 2 ^ 60 * 2 ^ 12 := by
      rw [abs_mul]; exact mul_le_mul aim0 (waves.2 t t2 (by omega)) (abs_nonneg _) (by norm_num)
    rw [Glaze.Listed.cut, if_neg (by omega), sum_congr rfl fun z _ => by rw [tg], ← mul_sum]
    rw [abs_le] at this; omega
  have κ : kappa ρ ((const (load ρ a b D))[·]!) = const (head ρ a b D) := by
    have l (t) (ht : t < 128) : lifted ρ ((const (load ρ a b D))[·]!) t = if t = 0 then head ρ a b D else 0 := by
      rw [lifted]
      split
      · simp only [root _ _ c0 ct, tg, inf'_const, c0]; rfl
      · exact ct t (mem_Ico.2 ⟨by omega, ht⟩)
    refine Vector.ext fun t ht => ?_
    rw [← getElem!_pos (const _) t ht, const_get]
    by_cases c : t < 128
    · rw [← getElem!_pos _ t ht, kappa_get t c, l t c]
    · rw [kappa, Glaze.KeyCheck.selfAdjoint, Vector.getElem_ofFn, if_neg c, if_neg (show t ≠ 0 by omega)]
      split
      · rfl
      · rename_i d
        have d : t ≠ 128 := d
        rw [getElem!_pos _ (256 - t) (by simp; omega), List.getElem_map, List.getElem_range, if_neg (by omega), ct _ (mem_Ico.2 ⟨by omega, by omega⟩), neg_zero]
  have k4 : K4 ρ ((const (load ρ a b D))[·]!) := by
    have r : room ρ ((const (load ρ a b D))[·]!) = 2 * ρ.half - 2 ^ 72 / 10 ^ 6 - 2 ^ 12 - ρ.tau * load ρ a b D := by rw [room, const_get, if_pos rfl]
    rw [K4, r, sum_eq_zero fun t ht => by rw [off _ t ht]; rfl]
    exact ⟨room0, by rw [mul_zero, show Int.sqrt 0 = 0 from rfl, mul_zero]; omega⟩
  have k3 : Glaze.KeyCheck.K3 ρ.toRow (const (head ρ a b D)) := by
    rw [Glaze.KeyCheck.K3, const_mul, const_sq, const_sq]
    exact ⟨pad, by rw [← sq, sub_self, mul_zero]; exact sq_nonneg _⟩
  rw [Glaze.Listed.check, g, κ, if_neg (not_not.2 k4), const_get, if_pos rfl, if_neg (not_lt.2 head0), if_neg (not_not.2 k3)]

end Refine.GlazeJoined.Held
