import Refine.OutsideTables.Proof.Fitting.Forms
import Refine.OutsideTables.Proof.Values.Weights
import Refine.OutsideTables.Proof.Values.Field
import Refine.OutsideTables.Statement.Model
import Refine.Frazil.Proof.Profile.Levels
import MoulinTables.Proof.Shifts
/-! # Weights, terms and products of the model -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large
open Refine.Frazil (signed residues IsPick deg slotK)
open Finset Common.Negacyclic Model
open Refine.Frazil (firstCell)
open _root_.OutsideTables.Wire (Rings Held Mine Parts Slot slotOf term cellOf)
open _root_.MoulinCores (Chal)
open _root_.SeedEngine (lag)

theorem map_inverse {F : Type} [Field F] (φ : F →+* K) (x : F) : φ (Ring.inverse x) = Ring.inverse (φ x) := by
  let _ := isField_K.toField
  rw [Ring.inverse_eq_inv', Ring.inverse_eq_inv']; exact map_inv₀ φ x
theorem prod_erase_fin {R : Type} [CommMonoid R] {n : ℕ} {d : DecidableEq (Fin n)} (t : Fin n) (f : ℕ → R) : ∏ l ∈ @erase _ d univ t, f l.val = ∏ k ∈ (range n).erase t.val, f k := by
  refine prod_bij (fun l _ => l.val) (fun l hl => ?_) (fun _ _ _ _ => Fin.ext) (fun k hk => ?_) fun _ _ => rfl
  · simpa [Fin.ext_iff] using hl
  · obtain ⟨a, b⟩ := mem_erase.1 hk
    exact ⟨⟨k, mem_range.1 b⟩, by simpa [Fin.ext_iff] using a, rfl⟩
theorem prod_among {R : Type} [CommMonoid R] {n : ℕ} {d d' : DecidableEq (Fin n)} (hn : n ≤ 32) (O : List (Fin n)) (a : Fin n) (f : ℕ → R) :
    ∏ l ∈ @erase _ d (@List.toFinset _ d' O) a, f l.val = ∏ k ∈ (members (setOf (O.map (·.val)))).erase a.val, f k := by
  rw [members_setOf fun k hk => by obtain ⟨l, -, rfl⟩ := List.mem_map.1 hk; omega]
  refine prod_bij (fun l _ => l.val) (fun l hl => ?_) (fun _ _ _ _ => Fin.ext) (fun k hk => ?_) fun _ _ => rfl
  · simp only [mem_erase, List.mem_toFinset, List.mem_map] at hl ⊢
    exact ⟨fun e => hl.1 (Fin.ext e), l, hl.2, rfl⟩
  · simp only [mem_erase, List.mem_toFinset, List.mem_map] at hk ⊢
    obtain ⟨ne, l, hl, rfl⟩ := hk
    exact ⟨l, ⟨fun e => ne (congrArg _ e), hl⟩, rfl⟩
theorem weigh_all {H σ F V : Type} [CommRing F] [AddCommGroup V] [Module F V] (G : OutsideTables.Wire.Grid H σ F) (O : Finset H) (r : H → V) (s) :
    G.weigh O ∅ r s = ∑ a ∈ O, G.pts.weight (G.slots.x s) O a • r a := by simp [OutsideTables.Wire.Grid.weigh]
theorem weighs_all : Weighs := by
  intro p π R ρ h r a s
  have z := sizes h
  have M : π.M ≤ 32 := by rw [r.sizes.1]; omega
  refine ⟨fun v w => ⟨?_, ?_⟩, fun O v w n => ⟨?_, ?_⟩⟩
  · refine sum_congr rfl fun t _ => congrArg (· * v t) ?_
    simp only [SeedEngine.Points.weight, (r.points a).1, fun s => (r.slots s).1, indicator, scalar, lag, ← r.sizes.2.2.2.2.2]
    exact prod_erase_fin t fun k => (pointP a.val - -(k : Fp)) * Ring.inverse (-(t.val : Fp) - -(k : Fp))
  · rw [OutsideTables.Wire.Grid.pack, map_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [smul_eq_mul, map_mul]
    refine congrArg (· * ρ.k (w t)) ?_
    simp only [SeedEngine.Points.weight, map_prod, map_mul, map_inverse, map_sub, (r.points a).2, fun s => (r.slots s).2, indicator, scalar, lag,
      ← r.sizes.2.2.2.2.2]
    exact prod_erase_fin t fun k => (pointE (deg p.inner) a.val - slotK p.inner k) * Ring.inverse (slotK p.inner t.val - slotK p.inner k)
  · rw [weigh_all, ← List.sum_toFinset _ n]
    refine sum_congr rfl fun b _ => ?_
    rw [smul_eq_mul, mul_comm]
    refine congrArg (v b * ·) ?_
    simp only [SeedEngine.Points.weight, fun a => (r.points a).1, (r.slots s).1, weightAt, scalar, weight]
    exact prod_among M O b fun k => (-(s.val : Fp) - pointP k) * Ring.inverse (pointP b.val - pointP k)
  · rw [weigh_all, ← List.sum_toFinset _ n, map_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [smul_eq_mul, map_mul, mul_comm]
    refine congrArg (ρ.k (w b) * ·) ?_
    simp only [SeedEngine.Points.weight, map_prod, map_mul, map_inverse, map_sub, fun a => (r.points a).2, (r.slots s).2, weightAt, scalar, weight]
    exact prod_among M O b fun k => (slotK p.inner s.val - pointE (deg p.inner) k) * Ring.inverse (pointE (deg p.inner) b.val - pointE (deg p.inner) k)

/-! ## From 256 places to 128 -/
theorem div_mod {w c : ℕ} (hc : c < w) (q : ℕ) : (w * q + c) / w = q ∧ (w * q + c) % w = c :=
  ⟨by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, Nat.add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc]⟩
theorem add_rotate' {R : Type} [AddCommMonoid R] (a b c : R) : a + b + c = b + c + a := by rw [add_assoc, add_comm]
theorem two_unit : (2 : Fp) * 2⁻¹ = 1 := mul_inv_cancel₀ (by
  have := isUnit_sub_P (a := 2) (b := 0) (by decide) (by decide) (by decide)
  simpa using this.ne_zero)
theorem conj_self {S : Type} [CommRing S] {x : Fin 256 → S} (h : conj x = x) {i : Fin 256} (hi : i ≠ 0) : x (-i) = -x i := by
  have := congrFun h i
  rw [conj, if_neg hi] at this
  rw [← this, neg_neg]
theorem fold_sum {V : Type} [AddCommGroup V] [Module Fp V] {x : Fin 256 → ℤ} (h : conj x = x) (g : Fin 256 → V) :
    ∑ i, x i • g i = ∑ i : Fin 128, ((if i = 0 then 1 else 2) * x (i.castLE (by norm_num)) : ℤ) • folded g i := by
  have mid : x 128 = 0 := by have := conj_self h (i := 128) (by decide); rw [show (-128 : Fin 256) = 128 from rfl] at this; omega
  let f (k : ℕ) : V := x (.ofNat _ k) • g (.ofNat _ k)
  have e : ∑ i, x i • g i = ∑ k ∈ range 256, f k := by rw [sum_range]; exact sum_congr rfl fun i _ => by simp [f]
  have neg (k) (hk : k < 127) : (Fin.ofNat 256 (128 + (126 - k + 1))) = -Fin.ofNat 256 (k + 1) := by
    apply Fin.ext; simp only [Fin.ofNat, Fin.val_neg', Fin.val_mk]; omega
  rw [e, show range 256 = range (128 + 128) from rfl, sum_range_add, sum_range_succ' _ 127, sum_range_succ' _ 127, ← sum_range_reflect (fun k => f (128 + (k + 1))),
    show f (128 + 0) = 0 by simp [f, mid], add_zero, add_right_comm, ← sum_add_distrib, Fin.sum_univ_succ, add_comm,
    sum_range]
  refine congrArg₂ (· + ·) (by simp [f, folded]) (sum_congr rfl fun k _ => ?_)
  have ne : Fin.ofNat 256 (k.val + 1) ≠ 0 := fun c => by have := congrArg Fin.val c; simp only [Fin.ofNat, Fin.val_zero] at this; omega
  have same : (k.succ.castLE (by norm_num) : Fin 256) = Fin.ofNat 256 (k.val + 1) := Fin.ext (by simp only [Fin.ofNat, Fin.val_castLE, Fin.val_succ]; omega)
  simp only [f, neg k k.isLt, conj_self h ne, if_neg (Fin.succ_ne_zero k), folded, Fin.val_succ,
    Nat.succ_ne_zero, if_false, same]
  rw [mul_comm, mul_smul, ← Int.cast_smul_eq_zsmul Fp 2, smul_smul, Int.cast_ofNat, two_unit, one_smul, smul_sub, neg_smul, sub_eq_add_neg]
theorem folded_map {V V' : Type} [AddCommGroup V] [Module Fp V] [AddCommGroup V'] [Module Fp V'] (φ : V →ₗ[Fp] V') (g : Fin 256 → V) (i : ℕ) :
    φ (folded g i) = folded (fun j => φ (g j)) i := by unfold folded; split <;> simp
theorem gram_folded (key : Common.Pair) (i : ℕ) (hi : i < 128) :
    folded (fun j => (MoulinTables.gram key j : Fp)) i = MoulinTables.gram key (.ofNat _ i) := by
  unfold folded
  split
  · subst_vars; rfl
  · have ne : Fin.ofNat 256 i ≠ 0 := fun c => by have := congrArg Fin.val c; simp only [Fin.ofNat, Fin.val_zero] at this; omega
    simp only [conj_self (MoulinTables.conj_gram key) ne, smul_eq_mul]
    push_cast
    linear_combination (MoulinTables.gram key (.ofNat _ i) : Fp) * two_unit
section
variable {π : OutsideTables.Profile} {R : Rings π}
theorem along_eq {V : Type} [AddCommGroup V] [Module Fp V] (φ : V →ₗ[Fp] Fp) (c : Chal) (u : Slot R → Fin 256 → V) (g : Fin 256 → V) (r : V) :
    φ (OutsideTables.Wire.along c u g r) = MoulinTables.Two.weigh c (fun i => φ (u (slotOf i) (.ofNat _ (i / R.κ)))) (fun i => φ (folded g i)) + φ r := by
  rw [OutsideTables.Wire.along, fold_sum (conj_mul_conj c), map_add, map_add, map_sum, map_sum, MoulinTables.Two.weigh]
  simp only [map_zsmul, zsmul_eq_mul, MoulinTables.Two.weight]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) rfl) rfl
  rw [show Fin.ofNat 256 (i.val / R.κ) = ⟨i / R.κ, (Nat.div_le_self _ _).trans_lt i.2⟩ from
    Fin.ext (Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt i.2))]
theorem place_val (t : π.Place) : (place t.val : π.Place) = t := Fin.ext (Nat.mod_eq_of_lt t.isLt)
end
theorem cell_eq {p : Profile} (h : Row p) {π : OutsideTables.Profile} (a : π.M = p.m.val) (b : π.h = p.h.val) (c : π.seeds + 1 = π.M.choose π.h) (v : Fp) :
    cellOf π v = .ofNat _ (firstCell p.inner v.val) := by
  have l := (Frazil.Proof.levels_holds p.inner h.base.1.toTabled h.base.1.bare.1).2
  rw [if_pos h.base.2.1] at l
  have k : Frazil.known p.inner = π.seeds := by
    rw [Frazil.known, Frazil.setCount, h.base.1.all, (inner_n h).1, (inner_n h).2, ← a, ← b, ← c]; rfl
  rw [cellOf, ← k, ← l.2 v, Int.toNat_natCast]
theorem terms_all : Terms := by
  refine ⟨gram_folded, fun p π R ρ h r => ⟨fun σ x e l i c v y => ⟨?_, ⟨fun k hk => ?_, ?_⟩, fun t => ⟨fun k hk => ?_, fun u => ?_⟩, fun k => ?_⟩, ?_⟩⟩
  · refine (along_eq .id ..).trans ?_
    simp only [maskForm, tested, keyOf, Model.wiresOf, Model.secondOf, one_mul, add_zero, if_pos (Fin.isLt _), if_true, LinearMap.id_apply]
    rfl
  · have := along_eq (LinearMap.proj k ∘ₗ ρ.l) c.chal (σ .secondProd) (σ .keyProd 0) (σ .prodP (slotOf (l.at i).kit.unpair.2)).1
    simp only [LinearMap.comp_apply, LinearMap.proj_apply] at this
    simp only [term, OutsideTables.Wire.Label.position, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, this, openForm, tested, keyOf, Model.wiresOf,
      Model.productsOf, Model.lockedOf, if_pos hk, (div_mod hk _).1, (div_mod hk _).2, if_neg (show ¬ 128 + k < 128 by omega), Nat.add_sub_cancel_left,
      if_neg (show ¬ 1 + k = 0 by omega), if_pos (show 1 + k < 5 by omega), smul_eq_mul, ZMod.natCast_zmod_val]
  · simp only [term, OutsideTables.Wire.Label.position, map_add, openForm, keyOf, Model.wiresOf, Model.productsOf, if_true, keepers,
      ← r.sizes.2.1, if_neg (show ¬ 2 * (π.h + 1) + firstCell p.inner v.val < 2 * (π.h + 1) by omega), Nat.add_sub_cancel_left,
      cell_eq h r.sizes.1 r.sizes.2.1 r.sizes.2.2.2.2.1, CharTwo.sub_eq_add]
  · simp only [term, OutsideTables.Wire.Label.position, map_add, Pi.add_apply, r.circ _ _ k hk, answerForm, Model.wiresOf, Model.productsOf,
      (div_mod hk _).1, (div_mod hk _).2, if_neg (show ¬ 4 + (6 * t.val + k) < 4 by omega), Nat.add_sub_cancel_left, place_val]
    refine (add_rotate' ..).trans (congrArg (· + _ + _) (circ_congr (fun j hj => ?_) (fun _ _ => rfl) _))
    · rw [if_neg (by omega), if_neg (by omega), show 5 + 8 * t.val + j - 5 = 8 * t.val + j by omega, (div_mod hj _).1, (div_mod hj _).2, place_val]
  · have lt : u.toNat < 2 := by cases u <;> simp
    have := t.isLt
    simp only [term, OutsideTables.Wire.Label.position, map_add, map_mul, answerForm, Model.wiresOf, Model.productsOf,
      if_neg (show ¬ 1 + (2 * t.val + u.toNat) = 0 by omega), Nat.add_sub_cancel_left, (div_mod lt _).1, (div_mod lt _).2, place_val,
      if_pos (show 2 * t.val + u.toNat < 2 * (π.h + 1) by omega)]
    rw [show decide ((1 + (2 * t.val + u.toNat)) % 2 = 0) = u by cases u <;> simp <;> omega, show decide (u.toNat = 1) = u by cases u <;> rfl]
    ring
  · simp only [term, Pi.add_apply, Finset.sum_apply, scaledBy, keyOf, dif_pos k.isLt, dif_pos (Fin.isLt _)]
  · intro m kits b t s σ n lt
    have en : n = π.h + 1 := by rw [r.sizes.2.1]; rfl
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> refine if_ctx_congr .rfl (fun hi => ?_) fun _ => rfl
    · simp only [Model.productsOf, kitProducts, Model.wiresOf, σ, Mine.vectors, if_pos lt, if_true]
      split
      · rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      · rw [r.circ _ _ _ (Nat.mod_lt _ (by norm_num))]
        refine circ_congr (fun j hj => ?_) (fun j hj => ?_) _
        · rw [if_neg (by omega), if_neg (by omega), show 5 + 8 * ((i - 4) / 6) + j - 5 = 8 * ((i - 4) / 6) + j by omega, (div_mod hj _).1, (div_mod hj _).2]
        · rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    · simp only [Model.productsOf, kitProducts, Model.wiresOf, σ, Mine.vectors, if_pos lt, if_true, en]
      split
      · rw [if_neg (show ¬ 1 + i = 0 by omega), Nat.add_sub_cancel_left, map_mul, map_add,
          show decide ((1 + i) % 2 = 0) = decide (i % 2 = 1) by simp; omega]
        rcases Nat.mod_two_eq_zero_or_one i with c | c <;> simp [c]
      · rw [map_mul]

end Refine.OutsideTables.Proof
