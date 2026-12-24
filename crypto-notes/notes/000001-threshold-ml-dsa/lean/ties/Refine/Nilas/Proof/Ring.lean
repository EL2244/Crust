import Refine.Nilas.Values
import Refine.Mldsa.Proof.Ring
/-! # Arithmetic modulo q in the crate mldsa, in the terms of Refine.Nilas

Refine.Mldsa states what mldsa's calls compute on one polynomial as a Vector. This file reads those statements on flat
vectors (Within, modQ, Small, intVec), and takes one polynomial out of a flat vector. -/
namespace Refine.Flurry
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust
open Refine.Nilas (Within Small modQ intVec nat int)

theorem q_val : q = 8380417 := rfl
theorem Q_val : mldsa.ring.Q.val = 8380417 := by unfold mldsa.ring.Q; rfl

theorem ring_add_spec (a b : U32) (ha : a.val < q) (hb : b.val < q) :
    mldsa.ring.add a b ⦃ r => r.val < q ∧ (r.val : Fq) = a.val + b.val ⦄ := Refine.Mldsa.add_spec a b ha hb
theorem ring_sub_spec (a b : U32) (ha : a.val < q) (hb : b.val < q) :
    mldsa.ring.sub a b ⦃ r => r.val < q ∧ (r.val : Fq) = a.val - b.val ⦄ := Refine.Mldsa.sub_spec a b ha hb
theorem ring_mul_spec (a b : U32) (ha : a.val < q) (hb : b.val < q) :
    mldsa.ring.mul a b ⦃ r => r.val < q ∧ (r.val : Fq) = a.val * b.val ⦄ := Refine.Mldsa.mul_spec a b ha hb

/-! ## One polynomial of a vector -/

theorem nat_one (p : Refine.Nilas.Words) {j : ℕ} (h : j < 256) : nat [p] j = (p.val[j]!).val := by
  simp [nat, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
theorem int_one (p : Refine.Nilas.Ints) {j : ℕ} (h : j < 256) : int [p] j = (p.val[j]!).val := by
  simp [int, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
theorem within_one {m : ℕ} {p : Refine.Nilas.Words} : Within m 1 [p] ↔ ∀ j < 256, (p.val[j]!).val < m :=
  ⟨fun h j hj => nat_one p hj ▸ h j (by omega), fun h j hj => by rw [nat_one p (by omega)]; exact h j (by omega)⟩
theorem small_one {m : ℕ} {p : Refine.Nilas.Ints} : Small m 1 [p] ↔ ∀ j < 256, (p.val[j]!).val.natAbs < m :=
  ⟨fun h j hj => int_one p hj ▸ h j (by omega), fun h j hj => by rw [int_one p (by omega)]; exact h j (by omega)⟩
theorem modQ_one (p : Refine.Nilas.Words) (k : Fin (1 * 256)) : modQ 1 [p] k = ((p.val[k.val]!).val : Fq) := by
  rw [modQ, nat_one p (by have := k.isLt; omega)]
theorem intVec_one (p : Refine.Nilas.Ints) (k : Fin (1 * 256)) : intVec 1 [p] k = (p.val[k.val]!).val := by
  rw [intVec, int_one p (by have := k.isLt; omega)]
theorem within_iff {m n : ℕ} {v : List Refine.Nilas.Words} : Within m n v ↔ ∀ r < n, Within m 1 [v[r]!] := by
  simp only [within_one]
  refine ⟨fun h r hr j hj => ?_, fun h i hi => h (i / 256) (by omega) _ (Nat.mod_lt _ (by decide))⟩
  have := h (256 * r + j) (by nlinarith)
  rwa [nat, show (256 * r + j) / 256 = r by omega, show (256 * r + j) % 256 = j by omega] at this
theorem small_iff {m n : ℕ} {v : List Refine.Nilas.Ints} : Small m n v ↔ ∀ r < n, Small m 1 [v[r]!] := by
  simp only [small_one]
  refine ⟨fun h r hr j hj => ?_, fun h i hi => h (i / 256) (by omega) _ (Nat.mod_lt _ (by decide))⟩
  have := h (256 * r + j) (by nlinarith)
  rwa [int, show (256 * r + j) / 256 = r by omega, show (256 * r + j) % 256 = j by omega] at this

section
variable {n : ℕ} {S : Type}
theorem div_pair (r : Fin n) (e : Fin 256) : (finProdFinEquiv (r, e)).divNat = r :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (r, e))
theorem mod_pair (r : Fin n) (e : Fin 256) : (finProdFinEquiv (r, e)).modNat = e :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (r, e))
/-- Polynomial r of a vector, as a vector of one. -/
def polyOf (F : Vec n S) (r : Fin n) : Vec 1 S := fun k => F (finProdFinEquiv (r, k.modNat))
theorem polyOf_ext {F G : Vec n S} (h : ∀ r, polyOf F r = polyOf G r) : F = G := by
  funext i
  have := congrFun (h i.divNat) (finProdFinEquiv (0, i.modNat))
  simp only [polyOf, mod_pair] at this
  rwa [show finProdFinEquiv (i.divNat, i.modNat) = i from finProdFinEquiv.apply_symm_apply i] at this
theorem polyOf_modQ (v : List Refine.Nilas.Words) (r : Fin n) : polyOf (modQ n v) r = modQ 1 [v[r.val]!] := by
  funext k
  have hk := k.isLt
  rw [modQ_one, polyOf, modQ, nat]
  simp only [finProdFinEquiv_apply_val, Fin.coe_modNat]
  rw [show (k.val % 256 + 256 * r.val) / 256 = r.val by omega, show (k.val % 256 + 256 * r.val) % 256 = k.val by omega]
theorem polyOf_intVec (v : List Refine.Nilas.Ints) (r : Fin n) : polyOf (intVec n v) r = intVec 1 [v[r.val]!] := by
  funext k
  have hk := k.isLt
  rw [intVec_one, polyOf, intVec, int]
  simp only [finProdFinEquiv_apply_val, Fin.coe_modNat]
  rw [show (k.val % 256 + 256 * r.val) / 256 = r.val by omega, show (k.val % 256 + 256 * r.val) % 256 = k.val by omega]
variable [CommRing S]
theorem polyOf_add (F G : Vec n S) (r : Fin n) : polyOf (F + G) r = polyOf F r + polyOf G r := rfl
theorem polyOf_sub (F G : Vec n S) (r : Fin n) : polyOf (F - G) r = polyOf F r - polyOf G r := rfl
theorem polyOf_smul (w : S) (F : Vec n S) (r : Fin n) : polyOf (w • F) r = w • polyOf F r := rfl
theorem polyOf_modq (F : Vec n ℤ) (r : Fin n) : polyOf (modq F) r = modq (polyOf F r) := rfl
theorem polyOf_scale (c : Fin 256 → ℤ) (F : Vec n S) (r : Fin n) : polyOf (scale c F) r = scale c (polyOf F r) := by
  funext k
  simp only [polyOf, scale, ringMul, div_pair, mod_pair]
theorem polyOf_rot (g : ZMod 512) (F : Vec n S) (r : Fin n) : polyOf (rot g F) r = rot g (polyOf F r) :=
  polyOf_scale _ F r
end

/-! ## Calls on one polynomial -/

theorem modQ_rq (p : Refine.Nilas.Words) (k : Fin (1 * 256)) : modQ 1 [p] k = (Refine.Mldsa.rq p)[k.val] := by
  rw [modQ_one]; simp [Refine.Mldsa.rq]
theorem intVec_si (p : Refine.Nilas.Ints) (k : Fin (1 * 256)) : intVec 1 [p] k = (Refine.Mldsa.si p)[k.val] := by
  rw [intVec_one]; simp [Refine.Mldsa.si]
theorem foldl_max_lt {m : ℕ} (l : List ℤ) (s : ℕ) (hs : s < m) (h : ∀ x ∈ l, x.natAbs < m) :
    l.foldl (fun n x => max n x.natAbs) s < m := by
  induction l generalizing s with
  | nil => exact hs
  | cons x l ih => exact ih _ (max_lt hs (h x (by simp))) fun y hy => h y (by simp [hy])
theorem norm1_lt {m : ℕ} {p : Refine.Nilas.Ints} (hm : 0 < m) (h : Small m 1 [p]) :
    Refine.Mldsa.norm1 (Refine.Mldsa.si p) < m := by
  rw [Refine.Mldsa.norm1, ← Vector.foldl_toList]
  refine foldl_max_lt _ 0 hm fun x hx => ?_
  obtain ⟨j, hj, rfl⟩ := Vector.getElem_of_mem (Vector.mem_toList_iff.1 hx)
  rw [Refine.Mldsa.si, Vector.getElem_ofFn]
  exact small_one.1 h j hj

@[step] theorem add_assign_spec (a b : Refine.Nilas.Words) (ha : Within q 1 [a]) (hb : Within q 1 [b]) :
    mldsa.ring.add_assign a b ⦃ r => Within q 1 [r] ∧ modQ 1 [r] = modQ 1 [a] + modQ 1 [b] ⦄ :=
  spec_mono (Refine.Mldsa.add_assign_spec a b (within_one.1 ha) (within_one.1 hb)) fun _ ⟨r1, r2⟩ =>
    ⟨within_one.2 r1, funext fun k => by simp only [Pi.add_apply, modQ_rq, r2, Vector.getElem_zipWith]⟩

@[step] theorem sub_assign_spec (a b : Refine.Nilas.Words) (ha : Within q 1 [a]) (hb : Within q 1 [b]) :
    mldsa.ring.sub_assign a b ⦃ r => Within q 1 [r] ∧ modQ 1 [r] = modQ 1 [a] - modQ 1 [b] ⦄ :=
  spec_mono (Refine.Mldsa.sub_assign_spec a b (within_one.1 ha) (within_one.1 hb)) fun _ ⟨r1, r2⟩ =>
    ⟨within_one.2 r1, funext fun k => by simp only [Pi.sub_apply, modQ_rq, r2, Vector.getElem_zipWith]⟩

@[step] theorem scale_spec (a : Refine.Nilas.Words) (s : U32) (ha : Within q 1 [a]) (hs : s.val < q) :
    mldsa.ring.scale a s ⦃ r => Within q 1 [r] ∧ modQ 1 [r] = (s.val : Fq) • modQ 1 [a] ⦄ :=
  spec_mono (Refine.Mldsa.scale_spec a s (within_one.1 ha) hs) fun _ ⟨r1, r2⟩ =>
    ⟨within_one.2 r1, funext fun k => by simp only [Pi.smul_apply, smul_eq_mul, modQ_rq, r2, Vector.getElem_map]⟩

@[step] theorem lifted_spec (a : Refine.Nilas.Ints) (ha : Small q 1 [a]) :
    mldsa.ring.lifted a ⦃ r => Within q 1 [r] ∧ modQ 1 [r] = modq (intVec 1 [a]) ⦄ :=
  spec_mono (Refine.Mldsa.lifted_spec a (norm1_lt (by decide) ha)) fun _ ⟨r1, r2⟩ =>
    ⟨within_one.2 r1, funext fun k => by simp only [modq, modQ_rq, intVec_si, r2, Fips204.toRq, Vector.getElem_map]⟩

/-! ## Clearing returns -/

theorem each_returns {Z : Type} (f : Z → Result Z) (h : ∀ x, f x ⦃ _ => True ⦄) (l : List Z) :
    zeroize.each f l ⦃ _ => True ⦄ := by
  induction l with
  | nil => simp [zeroize.each]
  | cons x l ih =>
    unfold zeroize.each
    exact spec_bind (h x) fun _ _ => spec_bind ih fun _ _ => by simp
/-- The clearing of an array returns if the clearing of each item does. -/
theorem zeroize_array {Z : Type} {N : Usize} (inst : zeroize.Zeroize Z) (h : ∀ x, inst.zeroize x ⦃ _ => True ⦄)
    (a : Std.Array Z N) : Array.Insts.ZeroizeZeroize.zeroize inst a ⦃ _ => True ⦄ := by
  unfold Array.Insts.ZeroizeZeroize.zeroize
  exact spec_bind (each_returns _ h _) fun _ _ => by simp

end Refine.Flurry
