import Seed.Proof.MlKem
import Seed.Statement.KeyLayout
/-! # FIPS 203's transform: its inverse, and the product in NTT form

Modulo X^2 - γ, with γ^128 = -1, a polynomial f of degree below 256 leaves the two coefficients psi γ f, and X^k leaves
res γ k. Since X^2 - γ divides X^256 + 1, the negacyclic product leaves the product of the two residues, which is the
formula of mulNtt. ntt reads these residues at γ = 17^(2 BitRev7(i) + 1). -/
noncomputable section
namespace Seed.Phase
open Seed.Keys
export Seed.MlKem (bitRev7)
theorem ntt_form (g : Fin 256 → Zp) : ntt g = fun c =>
    ∑ j : Fin 128, g ⟨2 * j.val + c.val % 2, by omega⟩ * 17 ^ ((2 * bitRev7 (c.val / 2) + 1) * j.val) := by
  delta ntt; refine (Seal.wrap_eq _).trans ?_; exact funext (MlKem.NTT_form g)
theorem intt_form (g : Fin 256 → Zp) : intt g = fun c =>
    3303 * ∑ i : Fin 128, g ⟨2 * i.val + c.val % 2, by omega⟩ * 17 ^ ((255 - 2 * bitRev7 i.val) * (c.val / 2)) := by
  delta intt; refine (Seal.wrap_eq _).trans ?_; exact funext (MlKem.NTTinv_form g)
theorem mulNtt_form (a b : Fin 256 → Zp) : mulNtt a b = fun c =>
    let i := c.val / 2; let a0 := a ⟨2 * i, by omega⟩; let a1 := a ⟨2 * i + 1, by omega⟩
    let b0 := b ⟨2 * i, by omega⟩; let b1 := b ⟨2 * i + 1, by omega⟩
    if c.val % 2 = 0 then a0 * b0 + a1 * b1 * 17 ^ (2 * bitRev7 i + 1) else a0 * b1 + a1 * b0 := by
  delta mulNtt; refine (Seal.wrap_eq _).trans ?_; exact funext (MlKem.MultiplyNTTs_form a b)
attribute [eqns ntt_form] ntt
attribute [eqns intt_form] intt
attribute [eqns mulNtt_form] mulNtt
end Seed.Phase
namespace Seed.Phase.Ntt
open Finset Seed.Keys

def gam (i : ℕ) : Zp := 17 ^ (2 * bitRev7 i + 1)
theorem pow128 : (17 : Zp) ^ 128 = -1 := by decide +kernel
/-- X^k modulo X^2 - γ, as its two coefficients. -/
def res (γ : Zp) (k : ℕ) : Zp × Zp := if k % 2 = 0 then (γ ^ (k / 2), 0) else (0, γ ^ (k / 2))
/-- The product modulo X^2 - γ. -/
def mulG (γ : Zp) (x y : Zp × Zp) : Zp × Zp := (x.1 * y.1 + x.2 * y.2 * γ, x.1 * y.2 + x.2 * y.1)
/-- A polynomial modulo X^2 - γ. -/
def psi (γ : Zp) (f : Fin 256 → Zp) : Zp × Zp := ∑ k : Fin 256, f k • res γ k.val
/-- The negacyclic product of two polynomials, as Seed.Keys.app takes it. -/
def nm (a b : Fin 256 → Zp) (k : Fin 256) : Zp := ∑ e : Fin 256, (if e ≤ k then b (k - e) else -b (k - e)) * a e

theorem res_add (γ : Zp) (k l : ℕ) : mulG γ (res γ k) (res γ l) = res γ (k + l) := by
  unfold res mulG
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

theorem res_256 (γ : Zp) (hγ : γ ^ 128 = -1) (k : ℕ) : res γ (k + 256) = -res γ k := by
  unfold res
  have h1 : (k + 256) % 2 = k % 2 := by omega
  have e : (k + 256) / 2 = k / 2 + 128 := by omega
  rw [h1, e, pow_add, hγ]
  split_ifs <;> simp

theorem mulG_sum_left {ι : Type} (γ : Zp) (s : Finset ι) (x : ι → Zp × Zp) (y : Zp × Zp) :
    mulG γ (∑ i ∈ s, x i) y = ∑ i ∈ s, mulG γ (x i) y := by
  unfold mulG
  ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_mul, Finset.sum_add_distrib]
theorem mulG_sum_right {ι : Type} (γ : Zp) (s : Finset ι) (x : Zp × Zp) (y : ι → Zp × Zp) :
    mulG γ x (∑ i ∈ s, y i) = ∑ i ∈ s, mulG γ x (y i) := by
  unfold mulG
  ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
theorem mulG_smul_left (γ c : Zp) (x y : Zp × Zp) : mulG γ (c • x) y = c • mulG γ x y := by
  unfold mulG; ext <;> simp <;> ring
theorem mulG_smul_right (γ c : Zp) (x y : Zp × Zp) : mulG γ x (c • y) = c • mulG γ x y := by
  unfold mulG; ext <;> simp <;> ring

/-- For fixed e, l ↦ e + l runs over Fin 256, and X^e X^l is X^(e + l) or -X^(e + l - 256). -/
theorem shift (γ : Zp) (hγ : γ ^ 128 = -1) (e l : Fin 256) :
    res γ (e.val + l.val) = if e ≤ e + l then res γ (e + l).val else -res γ (e + l).val := by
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
    rw [this, ← res_256 γ hγ]
    exact congrArg (res γ) (by omega)

theorem psi_nm (γ : Zp) (hγ : γ ^ 128 = -1) (a b : Fin 256 → Zp) :
    psi γ (nm a b) = mulG γ (psi γ a) (psi γ b) := by
  have rhs : mulG γ (psi γ a) (psi γ b) = ∑ e : Fin 256, ∑ l : Fin 256, (a e * b l) • res γ (e.val + l.val) := by
    unfold psi
    rw [mulG_sum_left]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mulG_smul_left, mulG_sum_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mulG_smul_right, res_add, smul_smul]
  have step : ∀ e : Fin 256, ∑ l : Fin 256, (a e * b l) • res γ (e.val + l.val) =
      ∑ k : Fin 256, (a e * b (k - e)) • (if e ≤ k then res γ k.val else -res γ k.val) := by
    intro e
    refine Fintype.sum_equiv (Equiv.addLeft e) _ _ fun l => ?_
    show (a e * b l) • res γ (e.val + l.val) =
      (a e * b (e + l - e)) • (if e ≤ e + l then res γ (e + l).val else -res γ (e + l).val)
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

/-- ntt reads the residue of f modulo X^2 - gam (m / 2): its constant at even m, its other coefficient at odd m. -/
theorem ntt_psi (f : Fin 256 → Zp) (m : Fin 256) :
    ntt f m = if m.val % 2 = 0 then (psi (gam (m.val / 2)) f).1 else (psi (gam (m.val / 2)) f).2 := by
  have split : ∀ g : Fin 256 → Zp × Zp, ∑ k : Fin 256, g k =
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
  unfold psi; rewrite [ntt]; beta_reduce
  rw [split]
  rw [Prod.fst_sum, Prod.snd_sum]
  split_ifs with hm
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [res, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    have e1 : 2 * j.val % 2 = 0 := by omega
    have e3 : 2 * j.val / 2 = j.val := by omega
    rw [if_pos e1, if_neg (by omega), e3]
    simp [gam, ← pow_mul, hm]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [res, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    have e1 : 2 * j.val % 2 = 0 := by omega
    have e3 : (2 * j.val + 1) / 2 = j.val := by omega
    have hm1 : m.val % 2 = 1 := by omega
    rw [if_pos e1, if_neg (by omega), e3]
    simp [gam, ← pow_mul, hm1]

theorem mulNtt_psi (a b : Fin 256 → Zp) (m : Fin 256) :
    mulNtt (ntt a) (ntt b) m = if m.val % 2 = 0 then (mulG (gam (m.val / 2)) (psi (gam (m.val / 2)) a)
      (psi (gam (m.val / 2)) b)).1 else (mulG (gam (m.val / 2)) (psi (gam (m.val / 2)) a) (psi (gam (m.val / 2)) b)).2 := by
  have h0 : ∀ f : Fin 256 → Zp, ntt f ⟨2 * (m.val / 2), by omega⟩ = (psi (gam (m.val / 2)) f).1 := by
    intro f; rw [ntt_psi]; simp only
    rw [if_pos (by omega), show 2 * (m.val / 2) / 2 = m.val / 2 by omega]
  have h1 : ∀ f : Fin 256 → Zp, ntt f ⟨2 * (m.val / 2) + 1, by omega⟩ = (psi (gam (m.val / 2)) f).2 := by
    intro f; rw [ntt_psi]; simp only
    rw [if_neg (by omega), show (2 * (m.val / 2) + 1) / 2 = m.val / 2 by omega]
  rewrite [mulNtt]; unfold mulG
  simp only [h0, h1]
  rfl

theorem nm_ntt (a b : Fin 256 → Zp) : mulNtt (ntt a) (ntt b) = ntt (nm a b) := by
  funext m
  rw [mulNtt_psi, ntt_psi, psi_nm _ (gam_pow _)]

theorem ntt_sum {ι : Type} (s : Finset ι) (f : ι → Fin 256 → Zp) : ntt (∑ i ∈ s, f i) = ∑ i ∈ s, ntt (f i) := by
  funext m
  simp only [ntt, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem ntt_lin (c : Zp) (a b : Fin 256 → Zp) : ntt (c • a + b) = c • ntt a + ntt b := funext fun m => by
  simp only [ntt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_sum, mul_assoc]
theorem ntt_add (a b : Fin 256 → Zp) : ntt (a + b) = ntt a + ntt b := by simpa only [one_smul] using ntt_lin 1 a b
theorem convolution (A : Mat) (s : Keys.Vec) (i : Fin 4) : ∑ j, mulNtt (ntt (A i j)) (ntt (s j)) = ntt (app A s i) := by
  have e : app A s i = ∑ j : Fin 4, nm (A i j) (s j) := by
    funext k
    simp only [app, nm, Finset.sum_apply]
  rw [e, ntt_sum]
  exact sum_congr rfl fun j _ => nm_ntt _ _

theorem brv_lt : ∀ i < 128, bitRev7 i < 128 := by decide +kernel
theorem brv_brv : ∀ i < 128, bitRev7 (bitRev7 i) = i := by decide +kernel
theorem order17 : orderOf (17 : Zp) = 256 :=
  orderOf_eq_prime_pow (p := 2) (n := 7) (by decide +kernel) (by decide +kernel)
theorem orth {i k : ℕ} (hi : i < 128) (hk : k < 128) :
    ∑ j : Fin 128, (17 : Zp) ^ ((255 - 2 * bitRev7 i) * j.val) * 17 ^ ((2 * bitRev7 k + 1) * j.val) =
      if i = k then 128 else 0 := by
  have bi := brv_lt i hi
  have bk := brv_lt k hk
  obtain ⟨e, he⟩ : ∃ e, 255 - 2 * bitRev7 i + (2 * bitRev7 k + 1) = 2 * e := ⟨128 - bitRev7 i + bitRev7 k, by omega⟩
  have one : ∀ n, (17 : Zp) ^ n = 1 ↔ 256 ∣ n := fun n => by rw [← order17, orderOf_dvd_iff_pow_eq_one]
  simp only [← pow_add, ← add_mul, he, pow_mul (17 : Zp) (2 * e)]
  rw [Fin.sum_univ_eq_sum_range (fun j => ((17 : Zp) ^ (2 * e)) ^ j)]
  split
  · rename_i c
    rw [(one _).2 ⟨1, by subst c; omega⟩]
    simp
  · rename_i c
    rw [geom_sum_eq fun z => c ?_, ← pow_mul, (one _).2 ⟨e, by ring⟩, sub_self, zero_div]
    obtain ⟨d, hd⟩ := (one _).1 z
    rw [← brv_brv i hi, ← brv_brv k hk, show bitRev7 i = bitRev7 k by omega]
theorem ntt_intt (g : Fin 256 → Zp) : ntt (intt g) = g := funext fun m => by
  have hm := m.isLt
  have e : ∀ j : Fin 128, intt g ⟨2 * j.val + m.val % 2, by omega⟩ = 3303 *
      ∑ i : Fin 128, g ⟨2 * i.val + m.val % 2, by omega⟩ * 17 ^ ((255 - 2 * bitRev7 i.val) * j.val) := fun j => by
    simp only [intt, show (2 * j.val + m.val % 2) % 2 = m.val % 2 by omega,
      show (2 * j.val + m.val % 2) / 2 = j.val by omega]
  simp only [ntt, e, mul_assoc, ← mul_sum, sum_mul]
  rw [sum_comm]
  simp only [← mul_sum, orth (Fin.isLt _) (show m.val / 2 < 128 by omega)]
  rw [sum_eq_single ⟨m.val / 2, by omega⟩ (fun i _ c => by rw [if_neg fun z => c (Fin.ext z), mul_zero]) (by simp),
    if_pos rfl, mul_left_comm, show (3303 : Zp) * 128 = 1 by decide +kernel, mul_one]
  exact congrArg g (Fin.ext (by dsimp only; omega))
theorem intt_ntt (g : Fin 256 → Zp) : intt (ntt g) = g :=
  Finite.injective_iff_surjective.2 (fun g => ⟨_, ntt_intt g⟩) (ntt_intt _)
end Seed.Phase.Ntt
