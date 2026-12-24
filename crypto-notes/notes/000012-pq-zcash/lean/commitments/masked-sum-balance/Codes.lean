import Chance
/-! Codes (Lemma 1). -/
namespace MaskedSum
open Finset Polynomial BigOperators

/-- A code: assets A, group K, masks M, challenges Γ, the maps λ_γ and φ_γ(e_a), and the imbalances B. -/
structure Code (A K M Γ : Type*) [AddCommGroup K] [AddCommGroup M] where
  lam : Γ → M →+ K
  unit : Γ → A → K
  B : Set (A →₀ ℤ)

namespace Code
variable {A K M Γ Γ' : Type*} [AddCommGroup K] [AddCommGroup M] (C : Code A K M Γ)

/-- φ_γ, the homomorphism from ℤ^A with φ_γ(e_a) = unit γ a. -/
noncomputable def phi (γ : Γ) : (A →₀ ℤ) →+ K := (Finsupp.linearCombination ℤ (C.unit γ)).toAddMonoidHom

/-- ε-soundness. -/
def Sound [Fintype Γ] (ε : ℝ) : Prop :=
  ∀ Δ ∈ C.B, Δ ≠ 0 → ∀ μ, pr (fun γ => C.lam γ μ + C.phi γ Δ = 0) ≤ ε

/-- Every sum of at most N terms of size at most vmax lies in B. -/
def Fits (N vmax : ℕ) : Prop :=
  ∀ l : List (A × ℤ), l.length ≤ N → (∀ e ∈ l, |e.2| ≤ vmax) → (l.map fun e => Finsupp.single e.1 e.2).sum ∈ C.B

/-- The code that reads its challenge from a raw string. -/
def read (f : Γ' → Γ) : Code A K M Γ' := ⟨fun g => C.lam (f g), fun g => C.unit (f g), C.B⟩

theorem phi_apply (γ : Γ) (Δ : A →₀ ℤ) : C.phi γ Δ = ∑ a ∈ Δ.support, Δ a • C.unit γ a := rfl

theorem phi_one {K M : Type*} [Ring K] [AddCommGroup M] (C : Code Unit K M Γ) (γ : Γ) (Δ : Unit →₀ ℤ) :
    C.phi γ Δ = Δ () * C.unit γ () := by
  simp [phi, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
end Code

/-- One mask: λ_γ(w) = w. -/
def oneMask {K Γ : Type*} [AddCommGroup K] : Γ → K →+ K := fun _ => .id K

/-- Two masks: λ_γ(w, u) = w + γ u, for challenges that val places in K. -/
def twoMasks {K Γ : Type*} [CommRing K] (val : Γ → K) : Γ → K × K →+ K := fun γ =>
  ⟨⟨fun μ => μ.1 + val γ * μ.2, by simp⟩, fun μ ν => by simp; ring⟩

@[simp] theorem oneMask_apply {K Γ : Type*} [AddCommGroup K] (γ : Γ) (w : K) : oneMask γ w = w := rfl
@[simp] theorem twoMasks_apply {K Γ : Type*} [CommRing K] (val : Γ → K) (γ : Γ) (μ : K × K) :
    twoMasks val γ μ = μ.1 + val γ * μ.2 := rfl

/-! ### The six codes of the table, and the exact relation -/

def ringCode (k b : ℕ) : Code Unit (ZMod (2 ^ k)) (ZMod (2 ^ k)) (ZMod (2 ^ k)) :=
  ⟨oneMask, fun γ _ => γ, {Δ | |Δ ()| < 2 ^ b}⟩

def vectorCode (π l : ℕ) : Code Unit (Fin l → ZMod π) (Fin l → ZMod π) (Fin l → ZMod π) :=
  ⟨oneMask, fun γ _ => γ, {Δ | |Δ ()| < π}⟩

def vectorCode₂ (π l : ℕ) : Code Unit (Fin l → ZMod π) ((Fin l → ZMod π) × (Fin l → ZMod π)) (Fin l → ZMod π) :=
  ⟨twoMasks id, fun γ _ => γ ^ 2, {Δ | |Δ ()| < π}⟩

section
variable (π : ℕ) [Fact π.Prime] (A : Set (ZMod π)) (Γ : Finset (ZMod π)) (N : ℕ)

def recipCode : Code A (ZMod π) (ZMod π) Γ :=
  ⟨oneMask, fun γ a => 1 / (γ - a), {Δ | Δ.support.card ≤ N ∧ ∀ a, |Δ a| < π}⟩

def recipCode₂ : Code A (ZMod π) (ZMod π × ZMod π) Γ :=
  ⟨twoMasks (↑), fun γ a => 1 / (γ - a), {Δ | Δ.support.card ≤ N ∧ ∀ a, |Δ a| < π}⟩
end

/-- K is the multiplicative group of F, written additively. -/
def powerCode {F : Type*} [Field F] (A : Set F) (Γ : Finset F) (h : Disjoint A Γ) (L : ℕ) :
    Code A (Additive Fˣ) (Additive Fˣ) Γ :=
  ⟨oneMask, fun γ a => .ofMul (Units.mk0 (γ - a) (sub_ne_zero.2 fun e => Set.disjoint_left.1 h a.2 (e ▸ γ.2))),
    {Δ | ∑ a ∈ Δ.support, (Δ a).natAbs ≤ L}⟩

/-- The exact relation as a code: no mask, and the value itself in place of the masked value. -/
noncomputable def exactCode (A Γ : Type*) : Code A (A →₀ ℤ) Unit Γ :=
  ⟨fun _ => 0, fun _ a => Finsupp.single a 1, Set.univ⟩

/-! ### Root counts -/

theorem ring_count (k b : ℕ) (hb : b ≤ k) (d : ℤ) (h0 : d ≠ 0) (hd : |d| < 2 ^ b) (w : ZMod (2 ^ k)) :
    2 * (univ.filter fun γ : ZMod (2 ^ k) => w + d * γ = 0).card ≤ 2 ^ b := by
  obtain ⟨α, ρ, hρ, rfl⟩ : ∃ (α : ℕ) (ρ : ℤ), Odd ρ ∧ d = 2 ^ α * ρ := by
    obtain ⟨α, ρ, h1, h2⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.2 h0)
    rcases Int.natAbs_eq d with h | h
    · exact ⟨α, ρ, by exact_mod_cast h1, by rw [h, h2]; push_cast; ring⟩
    · exact ⟨α, -ρ, Odd.neg (by exact_mod_cast h1), by rw [h, h2]; push_cast; ring⟩
  have hα : α < b := by
    have h1 : 1 ≤ |ρ| := Int.one_le_abs (by rintro rfl; simp at h0)
    rw [abs_mul, abs_of_pos (by positivity)] at hd
    have : (2 : ℤ) ^ α < 2 ^ b := lt_of_le_of_lt (le_mul_of_one_le_right (by positivity) h1) hd
    exact (pow_lt_pow_iff_right₀ (by norm_num)).1 this
  obtain ⟨t, rfl⟩ : ∃ t, k = t + α := ⟨k - α, by omega⟩
  have hc : (univ.filter fun γ : ZMod (2 ^ (t + α)) => w + ((2 ^ α * ρ : ℤ) : ZMod _) * γ = 0).card
      ≤ (range (2 ^ α)).card := by
    apply card_le_card_of_injOn fun γ => γ.val / 2 ^ t
    · intro γ _
      exact mem_coe.2 (mem_range.2 (Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact γ.val_lt)))
    · intro x hx y hy hxy
      have h1 := (mem_filter.1 (mem_coe.1 hx)).2
      have h2 := (mem_filter.1 (mem_coe.1 hy)).2
      have h3 : (((2 ^ α * ρ) * ((y.val : ℤ) - x.val) : ℤ) : ZMod (2 ^ (t + α))) = 0 := by
        rw [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val]
        linear_combination h2 - h1
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
      push_cast at h3
      rw [pow_add, mul_comm, mul_assoc, mul_dvd_mul_iff_left (by positivity)] at h3
      obtain ⟨j, rfl⟩ := hρ
      have h4 := (IsCoprime.pow_left (m := t) (⟨-j, 1, by ring⟩ : IsCoprime (2 : ℤ) (2 * j + 1))).dvd_of_dvd_mul_left h3
      have h5 : x.val ≡ y.val [MOD 2 ^ t] := Nat.modEq_iff_dvd.2 (by exact_mod_cast h4)
      apply ZMod.val_injective
      have hxy' : x.val / 2 ^ t = y.val / 2 ^ t := hxy
      rw [← Nat.div_add_mod x.val (2 ^ t), ← Nat.div_add_mod y.val (2 ^ t), hxy', h5]
  rw [card_range] at hc
  calc _ ≤ 2 * 2 ^ α := Nat.mul_le_mul_left _ hc
    _ = 2 ^ (α + 1) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hα

section
variable {F : Type*} [Field F] [DecidableEq F]

theorem roots_le (Q : F[X]) (hQ : Q ≠ 0) (Z : Finset F) (h : ∀ γ ∈ Z, Q.eval γ = 0) : Z.card ≤ Q.natDegree :=
  card_le_degree_of_subset_roots fun γ hγ => (mem_roots hQ).2 (h γ hγ)

theorem deg_prod {ι : Type*} (S : Finset ι) (a : ι → F) (e : ι → ℕ) :
    (∏ i ∈ S, (X - C (a i)) ^ e i).natDegree ≤ ∑ i ∈ S, e i :=
  (natDegree_prod_le _ _).trans (sum_le_sum fun i _ => natDegree_pow_le.trans (by simp))

theorem deg_prod_one {ι : Type*} (S : Finset ι) (a : ι → F) : (∏ i ∈ S, (X - C (a i))).natDegree ≤ S.card := by
  simpa using deg_prod S a fun _ => 1

theorem recip_count {A : Set F} (Γ : Finset F) (hd : Disjoint A Γ) (S : Finset A) (d : A → F) (a0 : A) (ha : a0 ∈ S)
    (h0 : d a0 ≠ 0) (m : F[X]) :
    (Γ.filter fun γ => m.eval γ + ∑ a ∈ S, d a * (1 / (γ - a)) = 0).card ≤ S.card + m.natDegree := by
  classical
  set Q : F[X] := ∑ a ∈ S, C (d a) * ∏ a' ∈ S.erase a, (X - C (a' : F)) + m * ∏ a ∈ S, (X - C (a : F)) with hQ
  have ev : ∀ γ, Q.eval γ = ∑ a ∈ S, d a * ∏ a' ∈ S.erase a, (γ - a') + m.eval γ * ∏ a ∈ S, (γ - a) := by
    intro γ; simp [hQ, eval_finsetSum, eval_prod]
  have ne : Q ≠ 0 := by
    intro h
    have := ev a0
    rw [h, eval_zero, prod_eq_zero ha (sub_self (a0 : F)), mul_zero, add_zero, sum_eq_single_of_mem a0 ha] at this
    · refine mul_ne_zero h0 (prod_ne_zero_iff.2 fun a' h' => ?_) this.symm
      exact sub_ne_zero.2 fun e => ne_of_mem_erase h' (Subtype.ext e).symm
    · intro a _ hne
      rw [prod_eq_zero (mem_erase.2 ⟨hne.symm, ha⟩) (sub_self (a0 : F)), mul_zero]
  refine (roots_le Q ne _ fun γ hγ => ?_).trans ?_
  · obtain ⟨hγ, hc⟩ := mem_filter.1 hγ
    rw [ev, eq_neg_of_add_eq_zero_left hc, neg_mul, sum_mul, ← sub_eq_add_neg, ← sum_sub_distrib]
    refine sum_eq_zero fun a haS => ?_
    have : γ - a ≠ 0 := sub_ne_zero.2 fun e => Set.disjoint_left.1 hd a.2 (e ▸ hγ)
    rw [← mul_prod_erase S (fun a : A => γ - a) haS]
    field_simp
    ring
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
      exact (natDegree_C_mul_le _ _).trans ((deg_prod_one _ _).trans (card_erase_le.trans (Nat.le_add_right _ _)))
    · exact natDegree_mul_le.trans (by have := deg_prod_one S fun a : A => (a : F); omega)

theorem power_count {A : Set F} (Γ : Finset F) (hd : Disjoint A Γ) (S : Finset A) (d : A → ℤ) (a0 : A) (ha : a0 ∈ S)
    (h0 : d a0 ≠ 0) (w : F) (hw : w ≠ 0) :
    (Γ.filter fun γ => w * ∏ a ∈ S, (γ - (a : F)) ^ d a = 1).card ≤ ∑ a ∈ S, (d a).natAbs := by
  set Q : F[X] := C w * ∏ a ∈ S, (X - C (a : F)) ^ (d a).toNat - ∏ a ∈ S, (X - C (a : F)) ^ (-d a).toNat with hQ
  have ev : ∀ γ, Q.eval γ = w * ∏ a ∈ S, (γ - a) ^ (d a).toNat - ∏ a ∈ S, (γ - a) ^ (-d a).toNat := by
    intro γ; simp [hQ, eval_prod]
  have z : ∀ e : A → ℕ, e a0 ≠ 0 → ∏ a ∈ S, ((a0 : F) - a) ^ e a = 0 := fun e he =>
    prod_eq_zero ha (by rw [sub_self, zero_pow he])
  have n : ∀ e : A → ℕ, e a0 = 0 → ∏ a ∈ S, ((a0 : F) - a) ^ e a ≠ 0 := fun e he =>
    prod_ne_zero_iff.2 fun a _ => by
      by_cases h : a = a0
      · subst h; rw [he, pow_zero]; exact one_ne_zero
      · exact pow_ne_zero _ (sub_ne_zero.2 fun e => h (Subtype.ext e).symm)
  have ne : Q ≠ 0 := by
    intro h
    have := ev a0
    rw [h, eval_zero] at this
    rcases lt_or_gt_of_ne h0 with hl | hl
    · rw [z (fun a => (-d a).toNat) (by omega), sub_zero] at this
      exact mul_ne_zero hw (n (fun a => (d a).toNat) (by omega)) this.symm
    · rw [z (fun a => (d a).toNat) (by omega), mul_zero, zero_sub] at this
      exact n (fun a => (-d a).toNat) (by omega) (neg_eq_zero.1 this.symm)
  refine (roots_le Q ne _ fun γ hγ => ?_).trans ?_
  · obtain ⟨hγ, hc⟩ := mem_filter.1 hγ
    rw [ev, sub_eq_zero, ← one_mul (∏ a ∈ S, (γ - a) ^ (-d a).toNat), ← hc, mul_assoc, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun a _ => ?_
    have : γ - a ≠ 0 := sub_ne_zero.2 fun e => Set.disjoint_left.1 hd a.2 (e ▸ hγ)
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ this]
    congr 1; omega
  · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans ((deg_prod _ _ _).trans (sum_le_sum fun a _ => by omega))
    · exact (deg_prod _ _ _).trans (sum_le_sum fun a _ => by omega)

theorem pr_sub_le (Γ : Finset F) (p : F → Prop) [DecidablePred p] (n : ℕ) (h : (Γ.filter p).card ≤ n) :
    pr (fun γ : Γ => p γ) ≤ n / Γ.card := by
  have := pr_le_of_card (p := fun γ : Γ => p γ) (univ.filter fun γ : Γ => p γ) (by simp) (c := n) (by
    refine Nat.cast_le.2 (le_trans (card_le_card_of_injOn (↑) (fun a ha => ?_) Subtype.val_injective.injOn) h)
    simpa using ha)
  simpa using this
end

theorem cast_ne_zero {π : ℕ} {d : ℤ} (h0 : d ≠ 0) (h : |d| < π) : (d : ZMod π) ≠ 0 := fun e =>
  h0 (Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd d π).1 e) h)

theorem unit_ne {Δ : Unit →₀ ℤ} (h : Δ ≠ 0) : Δ () ≠ 0 := fun e => h (Finsupp.ext fun _ => e)

theorem pr_pi_le {π l : ℕ} [Fact π.Prime] (p : Fin l → ZMod π → Prop) [∀ i, DecidablePred (p i)] (n : ℕ)
    (h : ∀ i, (univ.filter (p i)).card ≤ n) : pr (fun γ : Fin l → ZMod π => ∀ i, p i (γ i)) ≤ (n / π) ^ l := by
  have := pr_le_of_card (p := fun γ : Fin l → ZMod π => ∀ i, p i (γ i)) (Fintype.piFinset fun i => univ.filter (p i))
    (by simp) (c := n ^ l) (by
      rw [Fintype.card_piFinset]
      exact_mod_cast (prod_le_pow_card _ _ n fun i _ => h i).trans (by simp))
  simpa [div_pow] using this

/-! ### Lemma 1 -/

theorem ring_sound (k b : ℕ) (hb : b ≤ k) : (ringCode k b).Sound (2 ^ (b - 1 - k : ℤ)) := by
  intro Δ hΔ h0 w
  have := ring_count k b hb (Δ ()) (unit_ne h0) hΔ w
  refine (pr_le_of_card (univ.filter fun γ : ZMod (2 ^ k) => w + (Δ () : ℤ) * γ = 0)
    (fun γ hγ => mem_filter.2 ⟨mem_univ _, ?_⟩) (c := 2 ^ b / 2) ?_).trans (le_of_eq ?_)
  rotate_left
  · have := (Nat.cast_le (α := ℝ)).2 this
    push_cast at this
    linarith
  · rw [ZMod.card, zpow_sub₀ two_ne_zero, zpow_sub₀ two_ne_zero]; simp
  · rwa [Code.phi_one] at hγ

variable (π : ℕ) [Fact π.Prime]

theorem vector_sound (l : ℕ) : (vectorCode π l).Sound ((1 / π) ^ l) := by
  intro Δ hΔ h0 w
  have hd := cast_ne_zero (unit_ne h0) hΔ
  refine le_trans (pr_mono fun γ hγ i => ?_)
    ((pr_pi_le (fun i (x : ZMod π) => w i + (Δ () : ZMod π) * x = 0) 1 fun i => ?_).trans (by simp))
  · rw [Code.phi_one] at hγ; exact congrFun hγ i
  · refine card_le_one.2 fun a ha b hb => mul_left_cancel₀ hd ?_
    linear_combination (mem_filter.1 ha).2 - (mem_filter.1 hb).2

theorem vector₂_sound (l : ℕ) : (vectorCode₂ π l).Sound ((2 / π) ^ l) := by
  intro Δ hΔ h0 μ
  have hd := cast_ne_zero (unit_ne h0) hΔ
  refine le_trans (pr_mono fun γ hγ i => ?_)
    ((pr_pi_le (fun i (x : ZMod π) => μ.1 i + x * μ.2 i + (Δ () : ZMod π) * x ^ 2 = 0) 2 fun i => ?_).trans (by simp))
  · rw [Code.phi_one] at hγ; exact congrFun hγ i
  · have hdeg := natDegree_quadratic (b := μ.2 i) (c := μ.1 i) hd
    refine (roots_le _ (fun h => by rw [h] at hdeg; simp at hdeg) _ fun x hx => ?_).trans hdeg.le
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linear_combination (mem_filter.1 hx).2

variable (A : Set (ZMod π)) (Γ : Finset (ZMod π)) (hd : Disjoint A Γ) (N : ℕ)
include hd

theorem recip_sound : (recipCode π A Γ N).Sound (N / Γ.card) := by
  intro Δ hΔ h0 w
  obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.2 h0
  have := recip_count Γ hd Δ.support (fun a => Δ a) a ha (cast_ne_zero (Finsupp.mem_support_iff.1 ha) (hΔ.2 a)) (C w)
  refine le_trans (le_of_eq ?_) (pr_sub_le Γ _ N (this.trans (by simpa using hΔ.1)))
  simp [Code.phi_apply, recipCode]

theorem recip₂_sound : (recipCode₂ π A Γ N).Sound ((N + 1) / Γ.card) := by
  intro Δ hΔ h0 μ
  obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.2 h0
  have := recip_count Γ hd Δ.support (fun a => Δ a) a ha (cast_ne_zero (Finsupp.mem_support_iff.1 ha) (hΔ.2 a))
    (C μ.2 * X + C μ.1)
  refine le_trans (le_of_eq ?_) ((pr_sub_le Γ _ (N + 1)
    (this.trans (Nat.add_le_add hΔ.1 natDegree_linear_le))).trans (by simp))
  congr 1; ext γ
  simp only [Code.phi_apply, recipCode₂, twoMasks_apply, zsmul_eq_mul, eval_add, eval_mul, eval_C, eval_X]
  rw [add_comm μ.1, mul_comm μ.2]

omit hd

theorem power_sound {F : Type*} [Field F] (A : Set F) (Γ : Finset F) (hd : Disjoint A Γ) (L : ℕ) :
    (powerCode A Γ hd L).Sound (L / Γ.card) := by
  classical
  intro Δ hΔ h0 w
  obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.2 h0
  have := power_count Γ hd Δ.support Δ a ha (Finsupp.mem_support_iff.1 ha) _ (Additive.toMul w).ne_zero
  refine le_trans (pr_mono fun γ hγ => ?_) (pr_sub_le Γ _ L (this.trans hΔ))
  have := congrArg (fun x : Additive Fˣ => ((Additive.toMul x : Fˣ) : F)) hγ
  simpa [Code.phi_apply, powerCode, toMul_sum] using this

theorem exact_phi {A Γ : Type*} (γ : Γ) (v : A →₀ ℤ) : (exactCode A Γ).phi γ v = v := by
  simp [exactCode, Code.phi, Finsupp.linearCombination_apply]

theorem exact_sound (A Γ : Type*) [Fintype Γ] : (exactCode A Γ).Sound 0 := by
  intro Δ _ h0 μ
  refine (pr_le_of_card ∅ (fun γ hγ => absurd ?_ h0) (c := 0) (by simp)).trans (by simp)
  rw [exact_phi] at hγ
  exact (zero_add Δ).symm.trans hγ

/-- A reading that gives each challenge at most ρ times its uniform probability multiplies the error by ρ. -/
theorem read_sound {A K M Γ Γ' : Type*} [AddCommGroup K] [AddCommGroup M] [Fintype Γ] [Fintype Γ'] (C : Code A K M Γ)
    {ε ρ : ℝ} (hρ : 0 ≤ ρ) (h : C.Sound ε) (f : Γ' → Γ) (hf : ∀ γ, pr (f · = γ) ≤ ρ / Fintype.card Γ) :
    (C.read f).Sound (ρ * ε) := by
  classical
  intro Δ hΔ h0 μ
  set p := fun γ => C.lam γ μ + C.phi γ Δ = 0
  calc pr (fun g => p (f g)) = 𝔼 g, ∑ γ, ind (p γ) * ind (f g = γ) := by
        rw [pr_eq]; congr 1; ext g; simp [ind]
    _ = ∑ γ, ind (p γ) * pr (f · = γ) := by simp only [expect_sum_comm, pr_eq, mul_expect]
    _ ≤ ∑ γ, ind (p γ) * (ρ / Fintype.card Γ) :=
        sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left (hf γ) (ind_nonneg _)
    _ = ρ * pr p := by rw [pr_eq, expect_eq_sum_div_card, card_univ, ← sum_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h Δ hΔ h0 μ) hρ

/-- Reducing a uniform number below n modulo π gives each residue at most 1 + π/n times its uniform probability. -/
theorem reduce_bias (n π : ℕ) [NeZero n] [NeZero π] (γ : ZMod π) :
    pr (fun g : Fin n => ((g : ℕ) : ZMod π) = γ) ≤ (1 + π / n) / Fintype.card (ZMod π) := by
  classical
  have p : (0 : ℝ) < π := Nat.cast_pos.2 (NeZero.pos π)
  have q : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have : (univ.filter fun g : Fin n => ((g : ℕ) : ZMod π) = γ).card ≤ (range (n / π + 1)).card :=
    card_le_card_of_injOn (fun g => g / π) (fun g _ => mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right g.2.le))))
      fun a ha b hb e => Fin.ext (by
        have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
        rw [← Nat.div_add_mod a π, ← Nat.div_add_mod b π, this, show (a : ℕ) / π = b / π from e])
  refine (pr_le_of_card _ (fun g h => mem_filter.2 ⟨mem_univ g, h⟩) (c := n / π + 1) ?_).trans (le_of_eq ?_)
  · rw [card_range] at this
    exact (Nat.cast_le.2 this).trans (by push_cast; exact add_le_add_left Nat.cast_div_le _)
  · rw [Fintype.card_fin, ZMod.card]; field_simp

/-! ### The range checks put the imbalance in B -/

theorem abs_sum_le {A : Type*} (a : A) (v : ℕ) : ∀ l : List (A × ℤ), (∀ e ∈ l, |e.2| ≤ v) →
    |(l.map fun e => Finsupp.single e.1 e.2).sum a| ≤ l.length * v
  | [], _ => by simp
  | e :: l, h => by
    classical
    have := abs_sum_le a v l fun e he => h e (List.mem_cons_of_mem _ he)
    have h1 : |Finsupp.single e.1 e.2 a| ≤ v := by
      rw [Finsupp.single_apply]; split_ifs
      · exact h e List.mem_cons_self
      · simp
    simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, List.length_cons]
    refine (abs_add_le _ _).trans ?_
    push_cast; linarith

theorem abs_sum_lt {A : Type*} {N v c : ℕ} (h : N * v < c) (l : List (A × ℤ)) (hl : l.length ≤ N)
    (he : ∀ e ∈ l, |e.2| ≤ v) (a : A) : |(l.map fun e => Finsupp.single e.1 e.2).sum a| < c :=
  (abs_sum_le a v l he).trans_lt (by exact_mod_cast (Nat.mul_le_mul_right v hl).trans_lt h)

theorem support_sum_le {A : Type*} : ∀ l : List (A × ℤ),
    (l.map fun e => Finsupp.single e.1 e.2).sum.support.card ≤ l.length
  | [] => by simp
  | e :: l => by
    classical
    have := support_sum_le l
    have h1 := card_le_card (Finsupp.support_single_subset (a := e.1) (b := e.2))
    have h2 := (card_le_card (Finsupp.support_add (g₁ := Finsupp.single e.1 e.2)
      (g₂ := (l.map fun e => Finsupp.single e.1 e.2).sum))).trans (card_union_le _ _)
    simp only [List.map_cons, List.sum_cons, List.length_cons, card_singleton] at *
    omega

theorem norm_sum_le {A : Type*} (v : ℕ) (S : Finset A) : ∀ l : List (A × ℤ), (∀ e ∈ l, |e.2| ≤ v) →
    ∑ a ∈ S, ((l.map fun e => Finsupp.single e.1 e.2).sum a).natAbs ≤ l.length * v
  | [], _ => by simp
  | e :: l, h => by
    classical
    have := norm_sum_le v S l fun e he => h e (List.mem_cons_of_mem _ he)
    have h0 := h e List.mem_cons_self
    have h1 : ∑ a ∈ S, (Finsupp.single e.1 e.2 a).natAbs ≤ v := by
      simp only [Finsupp.single_apply, apply_ite Int.natAbs, Int.natAbs_zero, sum_ite_eq]
      split_ifs
      · rw [Int.abs_eq_natAbs] at h0; exact_mod_cast h0
      · simp
    simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, List.length_cons]
    refine (sum_le_sum fun a _ => Int.natAbs_add_le _ _).trans ?_
    rw [sum_add_distrib, add_mul]; omega

theorem ring_fits {k b N v : ℕ} (h : N * v < 2 ^ b) : (ringCode k b).Fits N v :=
  fun l hl he => by simpa [ringCode] using abs_sum_lt h l hl he ()
theorem vector_fits {π l N v : ℕ} (h : N * v < π) : (vectorCode π l).Fits N v :=
  fun l hl he => abs_sum_lt h l hl he ()
theorem vector₂_fits {π l N v : ℕ} (h : N * v < π) : (vectorCode₂ π l).Fits N v :=
  fun l hl he => abs_sum_lt h l hl he ()
theorem recip_fits {v : ℕ} (h : N * v < π) : (recipCode π A Γ N).Fits N v :=
  fun l hl he => ⟨(support_sum_le l).trans hl, abs_sum_lt h l hl he⟩
theorem recip₂_fits {v : ℕ} (h : N * v < π) : (recipCode₂ π A Γ N).Fits N v :=
  fun l hl he => ⟨(support_sum_le l).trans hl, abs_sum_lt h l hl he⟩
theorem power_fits {F : Type*} [Field F] (A : Set F) (Γ : Finset F) (hd : Disjoint A Γ) {L N v : ℕ} (h : N * v ≤ L) :
    (powerCode A Γ hd L).Fits N v :=
  fun l hl he => (norm_sum_le v _ l he).trans ((Nat.mul_le_mul_right v hl).trans h)
theorem exact_fits (A Γ : Type*) (N v : ℕ) : (exactCode A Γ).Fits N v := fun _ _ _ => trivial

#print axioms ring_sound
#print axioms vector_sound
#print axioms vector₂_sound
#print axioms recip_sound
#print axioms recip₂_sound
#print axioms power_sound
#print axioms exact_phi
#print axioms exact_sound
#print axioms exact_fits
#print axioms read_sound
#print axioms reduce_bias
#print axioms ring_fits
#print axioms vector_fits
#print axioms vector₂_fits
#print axioms recip_fits
#print axioms recip₂_fits
#print axioms power_fits
end MaskedSum
