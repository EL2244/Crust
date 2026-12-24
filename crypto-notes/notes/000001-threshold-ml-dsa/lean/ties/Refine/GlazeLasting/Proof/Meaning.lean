import Refine.GlazeLasting.Proof.Adjoint
import Refine.MoulinCore.Proof.Secret
/-! # Values and slots are those of the ring -/
set_option maxRecDepth 20000
namespace Refine.GlazeLasting.Ring
open Finset
open _root_.Moulin (Fp)

theorem at_root {R : Type} [CommRing R] {ρ : R} (h : ρ ^ 256 = -1) (x y : ℕ → R) :
    ∑ u ∈ range 256, (∑ s ∈ range 256, x s * if s ≤ u then y (u - s) else -y (256 + u - s)) * ρ ^ u = (∑ s ∈ range 256, x s * ρ ^ s) * ∑ t ∈ range 256, y t * ρ ^ t := by
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  have hs := mem_range.1 hs
  rw [mul_sum]
  refine sum_nbij' (fun u => (256 + u - s) % 256) (fun t => (t + s) % 256) (fun u _ => mem_range.2 (by omega)) (fun u _ => mem_range.2 (by omega))
    (fun u hu => by have := mem_range.1 hu; omega) (fun u hu => by have := mem_range.1 hu; omega) fun u hu => ?_
  have hu := mem_range.1 hu
  split_ifs with c
  · rw [show (256 + u - s) % 256 = u - s by omega, show ρ ^ u = ρ ^ s * ρ ^ (u - s) by rw [← pow_add]; congr 1; omega]; ring
  · have : ρ ^ s * ρ ^ (256 + u - s) = -ρ ^ u := by rw [← pow_add, show s + (256 + u - s) = 256 + u by omega, pow_add, h]; ring
    rw [show (256 + u - s) % 256 = 256 + u - s by omega]; linear_combination (-(x s * y (256 + u - s))) * this
theorem root_half (i : ℕ) : root i ^ 256 = -1 := by simpa using root_turn i (u := 0) (by omega)
theorem each_ext {α : Type} [Inhabited α] {c : ℕ} {x y : List α} (hx : x.length = 256 * c) (hy : y.length = 256 * c)
    (h : ∀ j < c, ∀ i < 256, x[256 * j + i]! = y[256 * j + i]!) : x = y := List.ext_getElem (hx.trans hy.symm) fun m h1 h2 => by
  have := h (m / 256) (by omega) (m % 256) (by omega)
  rwa [Nat.div_add_mod, getElem!_pos x m h1, getElem!_pos y m h2] at this
theorem zip_at {R : Type} [Mul R] [Inhabited R] {x y : List R} {m : ℕ} (h1 : m < x.length) (h2 : m < y.length) : (List.zipWith (· * ·) x y)[m]! = x[m]! * y[m]! := by
  rw [getElem!_pos _ m (by simp; omega), getElem!_pos x m h1, getElem!_pos y m h2, List.getElem_zipWith]
theorem other_way (c : ℕ) (y : List ZQ) (h : y.length = 256 * c) : forward (backward y) = y := by
  let F : List.Vector ZQ (256 * c) → List.Vector ZQ (256 * c) := fun x => ⟨forward x.1, by simp [forward, each, x.2]⟩
  have inj : Function.Injective F := fun a b e => Subtype.ext (by
    rw [← undoes a.1 (by rw [a.2]; omega), ← undoes b.1 (by rw [b.2]; omega)]; exact congrArg backward (congrArg Subtype.val e))
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective inj ⟨y, h⟩
  have e : forward x.1 = y := congrArg Subtype.val hx
  rw [← e, undoes x.1 (by rw [x.2]; omega)]
theorem slot_at {c j i : ℕ} {x : List Fp} (hx : x.length = 256 * c) (hj : j < c) (hi : i < 256) :
    (slotsOf x)[256 * j + i]! = ∑ u ∈ range 256, x[256 * j + u]! * (_root_.Moulin.Proof.psi ^ (2 * i + 1)) ^ u := by
  rw [slotsOf, hx, each_at _ hj hi, _root_.Moulin.Proof.ntt, Fin.val_ofNat, Nat.mod_eq_of_lt hi, sum_range]
  exact sum_congr rfl fun u _ => by rw [smul_eq_mul, mul_comm, pow_mul]

theorem meaning : Meaning := by
  refine ⟨root_half, fun c x y hx hy => ⟨other_way c x hx, ?_⟩, fun c x y hx hy => ⟨?_, ?_, ?_⟩⟩
  · have lt : (times x y).length = 256 * c := by simp [times, each, hx]
    refine each_ext (c := c) (by simp [forward, each, lt]) (by simp [forward, each, hx, hy]) fun j hj i hi => ?_
    rw [zip_at (by simp [forward, each]; omega) (by simp [forward, each]; omega), forward, forward, forward, lt, hx, hy, each_at _ hj hi, each_at _ hj hi, each_at _ hj hi,
      ← at_root (root_half i) (fun s => x[256 * j + s]!) fun t => y[256 * j + t]!]
    exact sum_congr rfl fun u hu => by rw [times, hx, each_at _ hj (mem_range.1 hu)]
  · have l : (slotsOf x).length = 256 * c := by simp [slotsOf, each, hx]
    refine each_ext (c := c) (by simp [unslot, each, l]) hx fun j hj i hi => ?_
    rw [unslot, l, each_at _ hj hi, show (fun k : Fin 256 => (slotsOf x)[256 * j + k]!) = _root_.Moulin.Proof.ntt fun u : Fin 256 => x[256 * j + u]! from
      funext fun k => by rw [slotsOf, hx, each_at _ hj k.2, Fin.ofNat_val_eq_self], _root_.Moulin.Proof.Up.Alg.intt_ntt, Fin.val_ofNat, Nat.mod_eq_of_lt hi]
  · have l : (unslot x).length = 256 * c := by simp [unslot, each, hx]
    refine each_ext (c := c) (by simp [slotsOf, each, l]) hx fun j hj i hi => ?_
    rw [slotsOf, l, each_at _ hj hi, show (fun k : Fin 256 => (unslot x)[256 * j + k]!) = _root_.Moulin.Proof.intt fun u : Fin 256 => x[256 * j + u]! from
      funext fun k => by rw [unslot, hx, each_at _ hj k.2, Fin.ofNat_val_eq_self], _root_.Moulin.Proof.Up.Alg.ntt_intt, Fin.val_ofNat, Nat.mod_eq_of_lt hi]
  · have lt : (times x y).length = 256 * c := by simp [times, each, hx]
    refine each_ext (c := c) (by simp [slotsOf, each, lt]) (by simp [slotsOf, each, hx, hy]) fun j hj i hi => ?_
    rw [zip_at (by simp [slotsOf, each]; omega) (by simp [slotsOf, each]; omega), slot_at lt hj hi, slot_at hx hj hi, slot_at hy hj hi,
      ← at_root (by rw [← pow_mul, mul_comm, pow_mul, _root_.Moulin.Proof.Up.Alg.psi_half, pow_succ, pow_mul]; simp) (fun s => x[256 * j + s]!) fun t => y[256 * j + t]!]
    exact sum_congr rfl fun u hu => by rw [times, hx, each_at _ hj (mem_range.1 hu)]

open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting in
theorem _root_.Refine.GlazeLasting.Code.zero : Code.Zero := fun {A} n hn => by
  have := columns_val; have := usize_big
  unfold code.Table.zero
  have m : params.COLUMNS.val * n.val = 31 * n.val := by rw [columns_val]
  step as ⟨i, hi⟩
  step with zeros_spec as ⟨v, hv⟩
  simp only [Moulin.secret_new, bind_tc_ok]
  refine spec_ok _ |>.2 ⟨by simp, by simp [hv, hi, m], fun c r hr => ?_⟩
  rw [List.length_replicate] at hr ⊢
  have : c.val * n.val + r < i.val := by have := Nat.mul_le_mul_right n.val (show c.val + 1 ≤ 31 from c.2); rw [add_mul] at this; omega
  rw [hv, (getElem!_pos _ _ (by simpa using this)).trans (List.getElem_replicate ..), getElem!_pos _ r (by simpa using hr), List.getElem_replicate]
  exact A.zero
end Refine.GlazeLasting.Ring
