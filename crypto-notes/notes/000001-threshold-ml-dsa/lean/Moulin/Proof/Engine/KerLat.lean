import Shared.Games.Gadget.SmGadget
noncomputable section
namespace Moulin.Engine.Ker
open Classical Finset Module
variable {R : Type} [CommRing R] {n : ℕ} (b : Basis (Fin n) ℤ R)

def sqLen (y : R) : ℤ := ∑ i, b.repr y i ^ 2
def Box (B : ℕ) (y : R) : Prop := ∀ i, (b.repr y i).natAbs ≤ B
def Null (N : ℕ) (x : R) : Prop := ∀ i, (N : ℤ) ∣ b.repr x i
def ofFin {N : ℕ} (a : Fin n → Fin N) : R := ∑ i, ((a i).val : ℤ) • b i
def Turns : Prop := ∀ y j, sqLen b (y * b j) = sqLen b y
def Thin (N w : ℕ) : Prop := ∀ I : Ideal R, (N : R) ∈ I → ∀ x ∈ I, x ≠ 0 → ∀ m, Box b m x →
  ∃ y ∈ I, y ≠ 0 ∧ sqLen b y ≤ ((w * m : ℕ) : ℤ) ^ 2
def boxed (B : ℕ) : Finset R := (Fintype.piFinset fun _ : Fin n => Icc (-(B : ℤ)) B).image b.equivFun.symm

theorem mem_boxed {B : ℕ} {y : R} : y ∈ boxed b B ↔ Box b B y := by
  simp only [boxed, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc, Box]
  constructor
  · rintro ⟨v, hv, rfl⟩ i
    have e : b.repr (b.equivFun.symm v) i = v i := congrFun (b.equivFun.apply_symm_apply v) i
    rw [e]; have := hv i; omega
  · intro h
    refine ⟨b.equivFun y, fun i => ?_, b.equivFun.symm_apply_apply y⟩
    rw [Basis.equivFun_apply]; have := h i; omega
theorem card_boxed (B : ℕ) : #(boxed b B) ≤ (2 * B + 1) ^ n := by
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1; omega
theorem index_sq_le [IsDomain R] (hb : Turns b) (I : Ideal R) {y : R} (hy : y ∈ I) (h0 : y ≠ 0) :
    (I.toAddSubgroup.index : ℤ) ^ 2 ≤ sqLen b y ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (b.ext_elem fun i => i.elim0) h0
  have : Module.Free ℤ R := Module.Free.of_basis b
  have : Module.Finite ℤ R := Module.Finite.of_basis b
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set f : R →ₗ[ℤ] R := LinearMap.mulLeft ℤ y with hfdef
  have hf : Function.Injective f := fun a a' h => mul_left_cancel₀ h0 h
  set N := LinearMap.range f
  let e : R ≃ₗ[ℤ] N := LinearEquiv.ofInjective f hf
  have hdet := Submodule.natAbs_det_equiv N e
  have hcomp : N.subtype ∘ₗ AddMonoidHom.toIntLinearMap (e : R →+ N) = f := by ext x; rfl
  rw [hcomp] at hdet
  set M := LinearMap.toMatrix b b f
  have hne : LinearMap.det f ≠ 0 := by
    intro hz
    rw [← LinearMap.det_toMatrix b] at hz
    obtain ⟨v, hv, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    set x := b.equivFun.symm v
    have hxv : ⇑(b.repr x) = v := b.equivFun.apply_symm_apply v
    have hfx : ⇑(b.repr (f x)) = 0 := by rw [← LinearMap.toMatrix_mulVec_repr b b f x, hxv, hmul]
    have hfx0 : f x = 0 := b.repr.injective (by ext i; simpa using congrFun hfx i)
    have hx0 : x = 0 := hf (hfx0.trans (map_zero f).symm)
    exact hv (by rw [← hxv, hx0]; simp)
  have hle : N.toAddSubgroup ≤ I.toAddSubgroup := by
    rintro _ ⟨x, rfl⟩; exact I.mul_mem_right x hy
  have hdvd := AddSubgroup.index_dvd_of_le hle
  have hNidx : N.toAddSubgroup.index = Nat.card (R ⧸ N) := rfl
  have hidx : I.toAddSubgroup.index ≤ (LinearMap.det f).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 hne) (by rw [hdet, ← hNidx]; exact hdvd)
  have hcol : ∀ j, ∑ i, M i j ^ 2 = sqLen b y := fun j => by
    simp only [M, LinearMap.toMatrix_apply, hfdef, LinearMap.mulLeft_apply]
    exact hb y j
  have hM : ((LinearMap.det f : ℤ) : ℝ) ^ 2 ≤ (sqLen b y : ℝ) ^ n := by
    have h := Shared.FlRgSm.Gadget.Fresh.det_sq_le_frobenius (M.map (Int.castRingHom ℝ))
    have h2 : (M.map (Int.castRingHom ℝ)).det = ((LinearMap.det f : ℤ) : ℝ) := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, LinearMap.det_toMatrix]; rfl
    rw [h2] at h
    have hs : ∑ i, ∑ j, (M.map (Int.castRingHom ℝ)) i j ^ 2 = n * (sqLen b y : ℝ) := by
      rw [Finset.sum_comm]
      simp only [Matrix.map_apply, eq_intCast]
      have : ∀ j, ∑ i, ((M i j : ℤ) : ℝ) ^ 2 = (sqLen b y : ℝ) := fun j => by rw [← hcol j]; push_cast; rfl
      simp [this]
    rw [hs, Fintype.card_fin, mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne')] at h
    simpa using h
  have hM' : (LinearMap.det f) ^ 2 ≤ sqLen b y ^ n := by exact_mod_cast hM
  calc (I.toAddSubgroup.index : ℤ) ^ 2 ≤ ((LinearMap.det f).natAbs : ℤ) ^ 2 := by gcongr
    _ = (LinearMap.det f) ^ 2 := Int.natAbs_sq _
    _ ≤ _ := hM'
theorem card_box_le (L : AddSubgroup R) {m : ℕ} (hm : 0 < m) (h : ∀ y ∈ L, Box b (m - 1) y → y = 0) (F : ℕ)
    (S : Finset R) (hS : ∀ y ∈ S, y ∈ L ∧ Box b F y) : #S ≤ (2 * F / m + 1) ^ n := by
  let c : R → (Fin n → Fin (2 * F / m + 1)) := fun y i =>
    ⟨min ((b.repr y i + F).toNat / m) (2 * F / m), by omega⟩
  have key : ∀ y ∈ S, ∀ i, ((c y i : ℕ) : ℤ) = ((b.repr y i + F).toNat / m : ℕ) := fun y hy i => by
    have hb' := (hS y hy).2 i
    have : (b.repr y i + F).toNat ≤ 2 * F := by omega
    simp only [c]
    rw [min_eq_left (Nat.div_le_div_right this)]
  have hinj : Set.InjOn c S := by
    intro y hy y' hy' hc
    refine sub_eq_zero.1 (h _ (L.sub_mem (hS y hy).1 (hS y' hy').1) fun i => ?_)
    have e := key y hy i
    rw [congrFun hc i, key y' hy' i] at e
    have e' : (b.repr y i + F).toNat / m = (b.repr y' i + F).toNat / m := by exact_mod_cast e.symm
    have h1 := (hS y hy).2 i
    have h2 := (hS y' hy').2 i
    have d1 := Nat.div_add_mod ((b.repr y i + F).toNat) m
    have d2 := Nat.div_add_mod ((b.repr y' i + F).toNat) m
    have m1 := Nat.mod_lt ((b.repr y i + F).toNat) hm
    have m2 := Nat.mod_lt ((b.repr y' i + F).toNat) hm
    rw [e'] at d1
    rw [map_sub, Finsupp.sub_apply]
    omega
  calc #S ≤ #(Finset.univ : Finset (Fin n → Fin (2 * F / m + 1))) :=
        Finset.card_le_card_of_injOn c (fun _ _ => Finset.mem_univ _) hinj
    _ = _ := by simp
end Moulin.Engine.Ker
