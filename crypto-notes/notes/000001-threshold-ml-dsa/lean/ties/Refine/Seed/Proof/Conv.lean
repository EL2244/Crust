import Refine.Seed.Statement.Keys
import Refine.Seed.Proof.Ntt

/-! # The product in NTT form is the negacyclic product

Modulo X^2 - γ, with γ^128 = -1, a polynomial f of degree below 256 leaves the two coefficients psi γ f, and X^k leaves
rho γ k. Since X^2 - γ divides X^256 + 1, the negacyclic product leaves the product of the two residues, which is
baseMul's formula. nttOne reads these residues at γ = 17^(2 BitRev7(i) + 1). -/

namespace Refine.Seed.Proof

open Refine.Seed Finset

namespace Conv

/-- X^k modulo X^2 - γ, as its two coefficients. -/
def rho (γ : F) (k : ℕ) : F × F := if k % 2 = 0 then (γ ^ (k / 2), 0) else (0, γ ^ (k / 2))
/-- The product modulo X^2 - γ. -/
def mulG (γ : F) (x y : F × F) : F × F := (x.1 * y.1 + x.2 * y.2 * γ, x.1 * y.2 + x.2 * y.1)
/-- A polynomial modulo X^2 - γ. -/
def psi (γ : F) (f : Fin 256 → F) : F × F := ∑ k : Fin 256, f k • rho γ k.val
/-- The negacyclic product of two polynomials, as Seed.Keys.app takes it. -/
def nm (a b : Fin 256 → F) (k : Fin 256) : F := ∑ e : Fin 256, (if e ≤ k then b (k - e) else -b (k - e)) * a e

theorem rho_add (γ : F) (k l : ℕ) : mulG γ (rho γ k) (rho γ l) = rho γ (k + l) := by
  unfold rho mulG
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> rcases Nat.mod_two_eq_zero_or_one l with hl | hl
  · have h1 : (k + l) % 2 = 0 := by omega
    have e : (k + l) / 2 = k / 2 + l / 2 := by omega
    simp [hk, hl, h1, e, pow_add]
  · have h1 : (k + l) % 2 = 1 := by omega
    have e : (k + l) / 2 = k / 2 + l / 2 := by omega
    simp [hk, hl, h1, e, pow_add]
  · have h1 : (k + l) % 2 = 1 := by omega
    have e : (k + l) / 2 = k / 2 + l / 2 := by omega
    simp [hk, hl, h1, e, pow_add, mul_comm]
  · have h1 : (k + l) % 2 = 0 := by omega
    have e : (k + l) / 2 = k / 2 + l / 2 + 1 := by omega
    simp [hk, hl, h1, e, pow_add]

theorem rho_256 (γ : F) (hγ : γ ^ 128 = -1) (k : ℕ) : rho γ (k + 256) = -rho γ k := by
  unfold rho
  have h1 : (k + 256) % 2 = k % 2 := by omega
  have e : (k + 256) / 2 = k / 2 + 128 := by omega
  rw [h1, e, pow_add, hγ]
  split_ifs <;> simp

theorem mulG_sum_left {ι : Type} (γ : F) (s : Finset ι) (x : ι → F × F) (y : F × F) :
    mulG γ (∑ i ∈ s, x i) y = ∑ i ∈ s, mulG γ (x i) y := by
  unfold mulG
  ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_mul, Finset.sum_add_distrib]
theorem mulG_sum_right {ι : Type} (γ : F) (s : Finset ι) (x : F × F) (y : ι → F × F) :
    mulG γ x (∑ i ∈ s, y i) = ∑ i ∈ s, mulG γ x (y i) := by
  unfold mulG
  ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
theorem mulG_smul_left (γ c : F) (x y : F × F) : mulG γ (c • x) y = c • mulG γ x y := by
  unfold mulG; ext <;> simp <;> ring
theorem mulG_smul_right (γ c : F) (x y : F × F) : mulG γ x (c • y) = c • mulG γ x y := by
  unfold mulG; ext <;> simp <;> ring

/-- For fixed e, l ↦ e + l runs over Fin 256, and X^e X^l is X^(e + l) or -X^(e + l - 256). -/
theorem shift (γ : F) (hγ : γ ^ 128 = -1) (e l : Fin 256) :
    rho γ (e.val + l.val) = if e ≤ e + l then rho γ (e + l).val else -rho γ (e + l).val := by
  have he := e.isLt
  have hl := l.isLt
  rw [Fin.val_add]
  by_cases c : e.val + l.val < 256
  · have hle : e ≤ e + l := by rw [Fin.le_def, Fin.val_add, Nat.mod_eq_of_lt c]; omega
    rw [if_pos hle, Nat.mod_eq_of_lt c]
  · have hle : ¬ e ≤ e + l := by
      rw [Fin.le_def, Fin.val_add]
      have : (e.val + l.val) % 256 = e.val + l.val - 256 := by omega
      omega
    rw [if_neg hle]
    have : (e.val + l.val) % 256 = e.val + l.val - 256 := by omega
    rw [this, ← rho_256 γ hγ]
    exact congrArg (rho γ) (by omega)

theorem psi_nm (γ : F) (hγ : γ ^ 128 = -1) (a b : Fin 256 → F) :
    psi γ (nm a b) = mulG γ (psi γ a) (psi γ b) := by
  have rhs : mulG γ (psi γ a) (psi γ b) = ∑ e : Fin 256, ∑ l : Fin 256, (a e * b l) • rho γ (e.val + l.val) := by
    unfold psi
    rw [mulG_sum_left]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mulG_smul_left, mulG_sum_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mulG_smul_right, rho_add, smul_smul]
  have step : ∀ e : Fin 256, ∑ l : Fin 256, (a e * b l) • rho γ (e.val + l.val) =
      ∑ k : Fin 256, (a e * b (k - e)) • (if e ≤ k then rho γ k.val else -rho γ k.val) := by
    intro e
    refine Fintype.sum_equiv (Equiv.addLeft e) _ _ fun l => ?_
    show (a e * b l) • rho γ (e.val + l.val) =
      (a e * b (e + l - e)) • (if e ≤ e + l then rho γ (e + l).val else -rho γ (e + l).val)
    rw [add_sub_cancel_left, shift γ hγ e l]
  rw [rhs, Finset.sum_congr rfl fun e _ => step e, Finset.sum_comm]
  unfold psi nm
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp [smul_neg, neg_smul, mul_comm]

theorem gam_pow (i : ℕ) : gam i ^ 128 = -1 := by
  rw [gam, ← pow_mul, mul_comm, pow_mul, pow128]
  rw [pow_add, pow_mul]
  simp

/-- nttOne reads the residue of f modulo X^2 - gam (m / 2): its constant at even m, its other coefficient at odd m. -/
theorem nttOne_psi (f : Fin 256 → F) (m : Fin 256) :
    nttOne f m = if m.val % 2 = 0 then (psi (gam (m.val / 2)) f).1 else (psi (gam (m.val / 2)) f).2 := by
  have split : ∀ g : Fin 256 → F × F, ∑ k : Fin 256, g k =
      ∑ j : Fin 128, (g ⟨2 * j.val, by omega⟩ + g ⟨2 * j.val + 1, by omega⟩) := by
    intro g
    rw [Finset.sum_add_distrib]
    have := Fintype.sum_equiv (finProdFinEquiv (m := 128) (n := 2)) (fun x => g ⟨x.2.val + 2 * x.1.val, by omega⟩)
      (fun k => g ⟨k.val, by omega⟩) (fun x => by simp [finProdFinEquiv])
    rw [show (∑ k : Fin 256, g k) = ∑ k : Fin (128 * 2), g ⟨k.val, by omega⟩ from rfl, ← this,
      Fintype.sum_prod_type]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_two]
    exact congrArg₂ (· + ·) (congrArg g (Fin.ext (by simp))) (congrArg g (Fin.ext (by simp; omega)))
  unfold psi; rewrite [nttOne]; beta_reduce
  rw [split]
  rw [Prod.fst_sum, Prod.snd_sum]
  split_ifs with hm
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [rho, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    have e1 : 2 * j.val % 2 = 0 := by omega
    have e3 : 2 * j.val / 2 = j.val := by omega
    rw [if_pos e1, if_neg (by omega), e3]
    simp [gam, ← pow_mul, hm]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [rho, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    have e1 : 2 * j.val % 2 = 0 := by omega
    have e3 : (2 * j.val + 1) / 2 = j.val := by omega
    have hm1 : m.val % 2 = 1 := by omega
    rw [if_pos e1, if_neg (by omega), e3]
    simp [gam, ← pow_mul, hm1]

theorem baseMul_psi (a b : Fin 256 → F) (m : Fin 256) :
    baseMul (nttOne a) (nttOne b) m = if m.val % 2 = 0 then (mulG (gam (m.val / 2)) (psi (gam (m.val / 2)) a)
      (psi (gam (m.val / 2)) b)).1 else (mulG (gam (m.val / 2)) (psi (gam (m.val / 2)) a) (psi (gam (m.val / 2)) b)).2 := by
  have h0 : ∀ f : Fin 256 → F, nttOne f ⟨2 * (m.val / 2), by omega⟩ = (psi (gam (m.val / 2)) f).1 := by
    intro f; rw [nttOne_psi]; simp only
    rw [if_pos (by omega), show 2 * (m.val / 2) / 2 = m.val / 2 by omega]
  have h1 : ∀ f : Fin 256 → F, nttOne f ⟨2 * (m.val / 2) + 1, by omega⟩ = (psi (gam (m.val / 2)) f).2 := by
    intro f; rw [nttOne_psi]; simp only
    rw [if_neg (by omega), show (2 * (m.val / 2) + 1) / 2 = m.val / 2 by omega]
  rewrite [baseMul]; unfold mulG
  simp only [h0, h1]
  rfl

theorem nm_ntt (a b : Fin 256 → F) : baseMul (nttOne a) (nttOne b) = nttOne (nm a b) := by
  funext m
  rw [baseMul_psi, nttOne_psi, psi_nm _ (gam_pow _)]

theorem nttOne_sum {ι : Type} (s : Finset ι) (f : ι → Fin 256 → F) : nttOne (∑ i ∈ s, f i) = ∑ i ∈ s, nttOne (f i) := by
  funext m
  simp only [nttOne, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

end Conv

theorem convolution : Convolution := by
  intro A s i
  have happ : _root_.Seed.Keys.app A s i = ∑ j : Fin 4, Conv.nm (A i j) (s j) := by
    funext k
    simp only [_root_.Seed.Keys.app, Conv.nm, Finset.sum_apply]
  rw [happ, Conv.nttOne_sum]
  exact Finset.sum_congr rfl fun j _ => Conv.nm_ntt _ _

end Refine.Seed.Proof
