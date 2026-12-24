import Indifferentiability.Tools
/-! Pins of the definitions: the reflection, a distinguisher that wins, and numbers for SHAKE256. -/
open Finset Matrix Classical
open QueryEngine (pm UniM)
noncomputable section
namespace SpongeIndiff
open QueryEngine.IdealPermModel (Bits)

section swap
variable {B : Type} [Fintype B] {par : B → Option B}
/-- swp takes e to the uniform superposition of its kids and back, and fixes every vector orthogonal to these. -/
theorem swp_pin (w : WF par) : (∀ e, (kids par e).Nonempty →
      (swp par *ᵥ fun b => if b = e then 1 else 0) = (fun b => if par b = some e then (((√(kids par e).card)⁻¹ : ℝ) : ℂ) else 0) ∧
      (swp par *ᵥ fun b => if par b = some e then (((√(kids par e).card)⁻¹ : ℝ) : ℂ) else 0) = fun b => if b = e then 1 else 0) ∧
    ∀ v : B → ℂ, (∀ e, (kids par e).Nonempty → v e = 0 ∧ ∑ b ∈ kids par e, v b = 0) → swp par *ᵥ v = v := by
  refine ⟨fun e h => ?_, fun v h => funext fun b' => ?_⟩
  · have a : (swp par *ᵥ fun b => if b = e then 1 else 0) = fun b => if par b = some e then (((√(kids par e).card)⁻¹ : ℝ) : ℂ) else 0 :=
      funext fun b => by rw [← swp_root w h]; simp [mulVec, dotProduct]
    exact ⟨a, by rw [← a, swp_swp w]⟩
  simp only [swp, mulVec, dotProduct, of_apply, sub_mul, sum_sub_distrib, sum_mul]
  rw [sum_comm, sum_eq_zero (s := univ) (f := fun e => ∑ b, _) fun e _ => ?_]
  · simp
  by_cases k : (kids par e).Nonempty
  swap; · simp [k]
  have : ∑ b, (dif par e b : ℂ) * v b = 0 := by
    simp only [dif, Complex.ofReal_sub, sub_mul, sum_sub_distrib, apply_ite ((↑) : ℝ → ℂ), ite_mul, Complex.ofReal_zero, zero_mul,
      sum_ite_mem, univ_inter, ← mul_sum, (h e k).2]
    simp [(h e k).1]
  simp only [if_pos k, Complex.ofReal_mul, mul_assoc, ← mul_sum, this, mul_zero]
end swap

section tools
variable {A M Ω : Type} [Fintype A] [Fintype M] [Fintype Ω]
theorem pr_dens (φ : Ω → A × M → ℂ) (E : A → Prop) [DecidablePred E] :
    pr (dens φ) E = (∑ ω, ∑ x, if E x.1 then ‖φ ω x‖ ^ 2 else 0) / Fintype.card Ω := by
  simp only [pr, dens, of_apply, Fintype.sum_prod_type, sum_ite_irrel, sum_const_zero]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun a _ => ?_
  split_ifs
  · simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_natCast]; norm_cast
  · simp
theorem sum_pm {σ : A → A} (i : Function.Injective σ) (E : A → Prop) [DecidablePred E] (ψ : A → ℂ) :
    ∑ x, (if E x then ‖(pm σ *ᵥ ψ) x‖ ^ 2 else 0) = ∑ x, if E (σ x) then ‖ψ x‖ ^ 2 else 0 := by
  rw [← (Equiv.ofBijective σ (Finite.injective_iff_bijective.1 i)).sum_comp]
  exact sum_congr rfl fun x _ => by simp [pm, mulVec, dotProduct, i.eq_iff]
theorem lft_id (ψ : A × M → ℂ) : lft (pm fun a => a) *ᵥ ψ = ψ := by
  funext x; simp [lft, pm, mulVec, dotProduct, Fintype.sum_prod_type]
def dirac (a x : A) : ℂ := if x = a then 1 else 0
theorem pm_pt (σ : A → A) (a : A) : pm σ *ᵥ dirac a = dirac (σ a) := by
  funext x; simp [pm, dirac, mulVec, dotProduct]
theorem sum_pt (E : A → Prop) [DecidablePred E] (a : A) : ∑ x, (if E x then ‖dirac a x‖ ^ 2 else 0) = if E a then 1 else 0 := by
  rw [sum_eq_single a (fun x _ n => by simp [dirac, n]) (by simp)]; simp [dirac]
/-- A value of a uniform function is not guessed from the other values. -/
theorem guess {X R : Type} [Fintype X] [DecidableEq X] [Fintype R] [AddCommGroup R] (w : X) (p : (X → R) → Prop) [DecidablePred p] (g : (X → R) → R)
    (h : ∀ F, p F ↔ F w = g F) (k : ∀ F r, g (F + Pi.single w r) = g F) :
    ∑ F, (if p F then (1 : ℝ) else 0) = Fintype.card (X → R) / Fintype.card R := by
  rw [eq_div_iff (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const,
    sum_congr rfl fun r _ => (Equiv.sum_comp (Equiv.addRight (Pi.single w r : X → R)) fun F => if p F then (1 : ℝ) else 0).symm, sum_comm]
  simp [h, k, ← eq_sub_iff_add_eq']
/-- If shifts of the oracle move v through all of R, then v is 0 for one oracle in |R|. -/
theorem shift_count {R : Type} [Fintype R] [AddCommGroup R] (v : Ω → R) (T : R → Ω → Ω) (i : ∀ r, Function.Injective (T r))
    (k : ∀ r ω, v (T r ω) = v ω + r) (p : Ω → Prop) [DecidablePred p] (h : ∀ ω, p ω ↔ v ω = 0) :
    ∑ ω, (if p ω then (1 : ℝ) else 0) = Fintype.card Ω / Fintype.card R := by
  rw [eq_div_iff (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const,
    sum_congr rfl fun r _ => ((Finite.injective_iff_bijective.1 (i r)).sum_comp fun ω => if p ω then (1 : ℝ) else 0).symm, sum_comm]
  simp [h, k, add_eq_zero_iff_neg_eq]
theorem pm_single [DecidableEq A] (σ : A → A) (a : A) : pm σ *ᵥ Pi.single a 1 = Pi.single (σ a) 1 := by
  funext x; simp [pm, Pi.single_apply]
theorem start_eq (i : A → ℂ) (m : M) : (fun x : A × M => if x.2 = m then i x.1 else 0) = Function.extend (·, m) i 0 := by
  funext ⟨a, b⟩
  by_cases h : b = m
  · rw [if_pos h, h]; exact (Function.Injective.extend_apply (fun _ _ e => (Prod.mk.inj e).1) i 0 a).symm
  · rw [if_neg h, Function.extend_apply' _ _ _ fun ⟨_, e⟩ => h (Prod.mk.inj e).2.symm]; rfl
open Kronecker in
theorem lft_kron [DecidableEq M] (v : Matrix A A ℂ) : lft v = v ⊗ₖ (1 : Matrix M M ℂ) := by ext x y; simp [lft, one_apply]
theorem uni_iff (v : Matrix A A ℂ) : UniM v ↔ v ∈ unitaryGroup A ℂ := Iff.rfl
theorem nm_eq (v : A → ℂ) : nm v = √(∑ a, ‖v a‖ ^ 2) := by rw [← nm_sq, Real.sqrt_sq (nm0 _)]
theorem close_iff (ρ ρ' : Matrix A A ℂ) (δ : ℝ) : Close ρ ρ' δ ↔ ∃ (P : Type) (_ : Fintype P) (Ψ Ψ' : Matrix A P ℂ),
    Ψ * Ψᴴ = ρ ∧ Ψ' * Ψ'ᴴ = ρ' ∧ √(∑ a, ∑ p, ‖Ψ a p - Ψ' a p‖ ^ 2) ≤ δ :=
  ⟨fun ⟨P, i, Ψ, Ψ', a, b, d⟩ => ⟨P, i, of fun x p => Ψ (x, p), of fun x p => Ψ' (x, p), Matrix.ext a, Matrix.ext b, by
    rwa [nm_eq, Fintype.sum_prod_type] at d⟩, fun ⟨P, i, Ψ, Ψ', a, b, d⟩ => ⟨P, i, fun x => Ψ x.1 x.2, fun x => Ψ' x.1 x.2,
    fun x y => congrFun (congrFun a x) y, fun x y => congrFun (congrFun b x) y, by rwa [nm_eq, Fintype.sum_prod_type]⟩⟩
theorem pr_eq (ρ : Matrix A A ℂ) (E : A → Prop) : pr ρ E = (ρ * diagonal fun a => if E a then 1 else 0).trace.re := by
  simp [pr, trace, apply_ite Complex.re]
end tools

variable {R C : Type} [AddCommGroup R] [Module (ZMod 2) R] [Fintype R] [DecidableEq R]
  [AddCommGroup C] [Module (ZMod 2) C] [Fintype C] [DecidableEq C] {ℓ : ℕ} [NeZero ℓ]
def start : Regs Unit R C ℓ → ℂ := fun a => if a = ((), 0, 0) then 1 else 0
theorem start_unit : nm (start : Regs Unit R C ℓ → ℂ) = 1 := by
  rw [← sq_eq_sq₀ (nm0 _) one_pos.le, nm_sq]; simp [start, apply_ite]
/-- The construction query on the block m. -/
def hashOf (m : R) : Query Unit R C ℓ := .cons 1 (fun _ => .one m) (fun _ => le_rfl) fun _ _ => true
/-- Ask the permutation at 0, then the hash of the block 0. -/
def compare : Dist Unit R C ℓ := ⟨start, start_unit, [(.prim fun _ => some (false, 0), pm fun a => a), (hashOf 0, pm fun a => a)],
  by simpa using QueryEngine.pm_uni fun _ _ h => h⟩
theorem hashOf_inj {M : Type} (f : Str R ℓ → R) (m : R) :
    Function.Injective fun x : Regs Unit R C ℓ × M => (addF f (fun _ => .one m) (fun _ _ => true) x.1, x.2) := fun x y h => by
  simp only [addF, Prod.ext_iff, funext_iff, add_left_inj] at h ⊢; exact h
theorem addF_zero (f : Str R ℓ → R) (m : R) (a : Regs Unit R C ℓ) :
    (addF f (fun _ => .one m) (fun _ _ => true) a).2.2 0 = a.2.2 0 + f (.one m) := by
  simp only [addF]; rw [if_pos ⟨trivial, Nat.one_pos⟩]; rfl
theorem out_pt {M : Type} [Fintype M] {A : Dist Unit R C ℓ} (h : A.init = start) (f : Str R ℓ → R) P (m : M) :
    A.out f P m = run f P A.prog (dirac (((), 0, 0), m)) := by
  rw [Dist.out, h]; congr 1
  funext x; by_cases a : x.2 = m <;> simp [start, dirac, Prod.ext_iff, a]
/-- A simulator that never asks F is caught, whatever its memory. -/
theorem blind_caught {M : Type} [Fintype M] (S : (Unit → Addr R C) → Matrix (Regs Unit R C ℓ × M) (Regs Unit R C ℓ × M) ℂ)
    (u : ∀ ad, UniM (S ad)) (m : M) : (compare : Dist Unit R C ℓ).cost = 2 ∧
    pr (compare : Dist Unit R C ℓ).real (fun a => a.2.1.1 = a.2.2 0) = 1 ∧
    pr ((compare : Dist Unit R C ℓ).idealWith (fun _ => S) m) (fun a => a.2.1.1 = a.2.2 0) = 1 / Fintype.card R := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [Dist.real, pr_dens, div_eq_one_iff_eq (Nat.cast_ne_zero.2 Fintype.card_ne_zero), ← card_univ, card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun π _ => ?_
    rw [out_pt rfl]
    simp only [compare, run, hashOf, Query.mat, lft_id, pm_pt]
    rw [sum_pt fun x : Regs Unit R C ℓ × Unit => x.1.2.1.1 = x.1.2.2 0, if_pos]
    · simp
    · rw [addF_zero]; simp [addF, addZ, ans, sponge, absorb, Str.one, Prod.mk_zero_zero]
  · rw [Dist.idealWith, pr_dens]
    simp only [out_pt (A := compare) rfl]
    simp only [compare, run, hashOf, Query.mat, lft_id, sum_pm (hashOf_inj _ _) fun x => x.1.2.1.1 = x.1.2.2 0, addF_zero]
    have n := (uni_gram (u fun _ => some (false, 0))).nm (v := dirac (((), 0, 0), m)) fun _ _ => trivial
    generalize S _ *ᵥ _ = ψ at n ⊢
    have n2 : ∑ x, ‖ψ x‖ ^ 2 = 1 := by rw [← nm_sq, n, nm_sq]; simp [dirac, apply_ite]
    rw [sum_comm, sum_congr rfl (g := fun x => Fintype.card (Str R ℓ → R) / Fintype.card R * ‖ψ x‖ ^ 2) fun x _ => by
      rw [← guess (.one 0) (fun F => x.1.2.1.1 = x.1.2.2 0 + F (.one 0)) (fun _ => x.1.2.1.1 - x.1.2.2 0)
        (fun F => by rw [eq_sub_iff_add_eq', eq_comm]) fun _ _ => rfl, sum_mul]
      exact sum_congr rfl fun F _ => by simp only [addF]; split_ifs <;> simp, ← mul_sum, n2, mul_one, div_right_comm,
      div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
/-- The bound at rate 1088 and capacity 512. -/
theorem shake256_numbers :
    12 * √((2 ^ 168 : ℕ) : ℝ) ^ 3 / √(2 ^ 512) + 9 * √((2 ^ 168 : ℕ) : ℝ) ^ 3 / √(2 ^ (1088 + 512)) < 0.76 ∧
    12 * √((2 ^ 128 : ℕ) : ℝ) ^ 3 / √(2 ^ 512) + 9 * √((2 ^ 128 : ℕ) : ℝ) ^ 3 / √(2 ^ (1088 + 512)) < 1 / 2 ^ 60 ∧
    22 * √((2 ^ 128 : ℕ) : ℝ) ^ 3 / √(2 ^ 512) + 9 * √((2 ^ 128 : ℕ) : ℝ) ^ 3 / √(2 ^ (1088 + 512)) < 1 / 2 ^ 59 := by
  have k : ∀ n : ℕ, √((2 : ℝ) ^ (2 * n)) = 2 ^ n := fun n => by rw [pow_mul', Real.sqrt_sq (by positivity)]
  have a : (2 : ℝ) ^ 800 = 2 ^ 256 * 2 ^ 256 * 2 ^ 256 * 2 ^ 32 := by rw [← pow_add, ← pow_add, ← pow_add]
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, show √((2 : ℝ) ^ 168) = _ from k 84, show √((2 : ℝ) ^ 128) = _ from k 64,
    show √((2 : ℝ) ^ 512) = _ from k 256, show √((2 : ℝ) ^ (1088 + 512)) = _ from k 800, a]
  norm_num

end SpongeIndiff
