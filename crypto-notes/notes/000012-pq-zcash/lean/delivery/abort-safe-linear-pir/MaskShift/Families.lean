import MaskShift.SmallBiasMask
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain
/-! Biases of the families mixA and mixC, and tau L = Lambda tau'. -/
open Finset
noncomputable section
namespace MaskShift
open Law Polynomial
theorem Law.Pr_mono {α} [Fintype α] (L : Law α) {p q : α → Prop} (h : ∀ a, p a → q a) : L.Pr p ≤ L.Pr q :=
  L.E_mono fun a => by by_cases k : p a; rw [ind_pos k, ind_pos (h a k)]; rw [ind_neg k]; exact ind_nn _
theorem Law.Pr_nn {α} [Fintype α] (L : Law α) (p) : 0 ≤ L.Pr p := L.le_E fun _ => ind_nn _
theorem Pr_pi {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [Nonempty V] (p : V → Prop) :
    (unif (ι → V)).Pr (fun r => ∀ j, p (r j)) = (unif V).Pr p ^ Fintype.card ι := by
  have : ∀ r : ι → V, ind (∀ j, p (r j)) = ∏ j, ind (p (r j)) := fun r => by
    by_cases h : ∀ j, p (r j)
    · simp [ind, h]
    · obtain ⟨j, k⟩ := not_forall.1 h; rw [ind_neg h, prod_eq_zero (mem_univ j) (ind_neg k)]
  simp only [Pr, E_unif, this]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (f := fun _ v => ind (p v))]; simp [div_pow]
/-- an additive map that takes |A| values vanishes with chance at most 1/|A| -/
theorem Pr_ker {V Q A : Type} [AddCommGroup V] [Fintype V] [AddCommGroup Q] [Fintype A] [Nonempty A] (φ : V →+ Q) (i : A → V) (h : Function.Injective fun a => φ (i a)) :
    (unif V).Pr (φ · = 0) ≤ (Fintype.card A : ℝ)⁻¹ := by
  have c : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have : ∑ a : A, (unif V).E (fun v => ind (φ (Equiv.subRight (i a) v) = 0)) ≤ 1 := by
    rw [← E_sum]; refine E_le _ fun v => ?_
    simp only [Equiv.subRight_apply, map_sub, sub_eq_zero]
    by_cases k : ∃ a, φ v = φ (i a)
    · obtain ⟨a, k⟩ := k; rw [sum_eq_single a (fun b _ n => ind_neg fun e => n (h (e.symm.trans k))) (by simp)]; exact ind_le _
    · rw [sum_eq_zero fun a _ => ind_neg fun e => k ⟨a, e⟩]; norm_num
  simp only [unif_equiv (fun v => ind (φ v = 0)), sum_const, card_univ, nsmul_eq_mul] at this
  rw [← one_div, le_div_iff₀' c]; exact this
variable {F : Type} [Field F] [Fintype F]
theorem Pr_dual {V Q : Type} [AddCommGroup V] [Module F V] [Fintype V] [AddCommGroup Q] [Module F Q] {y : V →ₗ[F] Q} (h : y ≠ 0) : (unif V).Pr (y · = 0) ≤ (Fintype.card F : ℝ)⁻¹ := by
  obtain ⟨v, k⟩ := DFunLike.ne_iff.1 h
  exact Pr_ker y.toAddMonoidHom (· • v) fun a b e => smul_left_injective F k (by simpa using e)
section Prelim
variable {I J V Y : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [AddCommGroup V] [Module F V] [AddCommGroup Y] [Module F Y]
variable (F I) in
/-- L and Lambda are one map -/
def mixA (r : J → V) : (I → J → F) →ₗ[F] (I → V) where
  toFun μ i := ∑ j, μ i j • r j
  map_add' a b := by funext i; simp [add_smul, sum_add_distrib]
  map_smul' a b := by funext i; simp [smul_sum, smul_smul]
omit [Fintype F] [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem commA (τ : V →ₗ[F] Y) (r : J → V) (μ) : τ.compLeft I (mixA F I r μ) = mixA F I (τ.compLeft J r) μ := by funext i; simp [mixA]
omit [Fintype F] in
/-- any law of r': the bias is the chance that one functional kills all r'_j -/
theorem biasA' [Fintype V] {S} [Fintype S] (n : Need F (I → V)) (ρ : Law S) (r : S → J → V) {l2} (h : ∀ y : Module.Dual F V, y ≠ 0 → ρ.Pr (fun s => ∀ j, y (r s j) = 0) ≤ l2) :
    Bias n ρ (fun s => mixA F I (r s)) l2 := fun z z0 _ => by
  obtain ⟨i, k⟩ : ∃ i, z.comp (LinearMap.single F (fun _ => V) i) ≠ 0 := not_forall.1 fun k => z0 (LinearMap.pi_ext' k)
  refine (ρ.Pr_mono fun s a j => ?_).trans (h _ k)
  rw [← a (Pi.single i (Pi.single j 1)), LinearMap.comp_apply]; congr 1; funext x
  by_cases e : x = i <;> simp [mixA, e, Pi.single_apply]
theorem biasA [Fintype V] (n : Need F (I → V)) : Bias n (unif (J → V)) (mixA F I) ((Fintype.card F : ℝ)⁻¹ ^ Fintype.card J) :=
  biasA' n _ id fun y h => (Pr_pi (y · = 0)).trans_le (pow_le_pow_left₀ (Pr_nn ..) (Pr_dual h) _)
/-- a nonzero bilinear form vanishes at a uniform pair with chance at most 2/|F| -/
theorem Pr_bilin {U W : Type} [AddCommGroup U] [Module F U] [Fintype U] [AddCommGroup W] [Module F W] [Fintype W] {y : U →ₗ[F] W →ₗ[F] F} (h : y ≠ 0) :
    (unif (U × W)).Pr (fun x => y x.1 x.2 = 0) ≤ 2 / Fintype.card F := by
  have a : ∀ u, (unif W).E (fun w => ind (y u w = 0)) ≤ ind (y u = 0) + (Fintype.card F : ℝ)⁻¹ := fun u => by
    by_cases k : y u = 0
    · rw [ind_pos k]; exact (E_le _ fun _ => ind_le _).trans (le_add_of_nonneg_right (by positivity))
    · rw [ind_neg k, zero_add]; exact Pr_dual k
  rw [Pr, E_prod]
  refine (E_mono _ a).trans ?_
  rw [E_add, E_const]; have := Pr_dual h; rw [Pr] at this; rw [div_eq_mul_inv]; linarith
/-- the tensor product of two vectors -/
def tens {A B : Type} (s : (A → F) × (B → F)) : A × B → F := fun x => s.1 x.1 * s.2 x.2
theorem Pr_tens {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {y : Module.Dual F (A × B → F)} (h : y ≠ 0) :
    (unif ((A → F) × (B → F))).Pr (fun s => y (tens s) = 0) ≤ 2 / Fintype.card F := by
  let b : (A → F) →ₗ[F] (B → F) →ₗ[F] F := LinearMap.mk₂ F (fun u w => y (tens (u, w)))
    (fun _ _ _ => by rw [← map_add]; congr 1; funext x; simp [tens, add_mul]) (fun _ _ _ => by rw [← map_smul]; congr 1; funext x; simp [tens, mul_assoc])
    (fun _ _ _ => by rw [← map_add]; congr 1; funext x; simp [tens, mul_add]) (fun _ _ _ => by rw [← map_smul]; congr 1; funext x; simp [tens, mul_left_comm])
  have b0 : b ≠ 0 := fun e => h (LinearMap.pi_ext' fun x => LinearMap.ext_ring (by
    have k : y (tens (Pi.single x.1 1, Pi.single x.2 1)) = 0 := DFunLike.congr_fun (DFunLike.congr_fun e (Pi.single x.1 1)) (Pi.single x.2 1)
    have q : tens ((Pi.single x.1 1 : A → F), (Pi.single x.2 1 : B → F)) = Pi.single x 1 := by
      funext z; by_cases a : z.1 = x.1 <;> by_cases c : z.2 = x.2 <;> simp [tens, Pi.single_apply, Prod.ext_iff, a, c]
    rw [q] at k; simpa using k))
  exact Pr_bilin b0
/-- family (a) when each r'_j is a tensor product of two uniform vectors -/
theorem biasT {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (n : Need F (I → A × B → F)) :
    Bias n (unif (J → (A → F) × (B → F))) (fun s => mixA F I fun j => tens (s j)) ((2 / Fintype.card F) ^ Fintype.card J) := by
  have k : ∀ y : Module.Dual F (A × B → F), y ≠ 0 → (unif (J → (A → F) × (B → F))).Pr (fun s => ∀ j, y (tens (s j)) = 0) ≤ (2 / Fintype.card F) ^ Fintype.card J := fun y h =>
    (Pr_pi (ι := J) fun s : (A → F) × (B → F) => y (tens s) = 0).trans_le (pow_le_pow_left₀ (Pr_nn ..) (Pr_tens h) _)
  exact biasA' (I := I) (J := J) (V := A × B → F) n (unif (J → (A → F) × (B → F))) (fun s j => tens (s j)) k
end Prelim
section Bounds
instance (n) : Fintype (degreeLT F n) := Fintype.ofEquiv _ (degreeLTEquiv F n).toEquiv.symm
theorem card_lt (n) : Fintype.card (degreeLT F n) = Fintype.card F ^ n := by rw [Fintype.ofEquiv_card]; simp
variable {A J : Type} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J] {D e : ℕ}
omit [Fintype F] in
theorem mul_lt (a : degreeLT F D) (b : degreeLT F (e + 1)) : a.1 * b.1 ∈ degreeLT F (D + e) := by
  have x := mem_degreeLT.1 a.2; have y := mem_degreeLE.1 (degreeLT_succ_eq_degreeLE.le b.2)
  rw [mem_degreeLT, degree_mul, Nat.cast_add]
  by_cases h : b.1 = 0; simp [h, ← Nat.cast_add]
  exact WithBot.add_lt_add_of_lt_of_le (by simpa using h) x y
variable (D) in
/-- degrees of mu below D, of r' below e + 1, of queries below T = D + e (e = 2 in use); replies mix by the same map -/
def mixC (r : J → A → degreeLT F (e + 1)) : (J → degreeLT F D) →ₗ[F] (A → degreeLT F (D + e)) where
  toFun μ a := ∑ j, ⟨_, mul_lt (μ j) (r j a)⟩
  map_add' x y := by funext a; ext1; simp [add_mul, sum_add_distrib]
  map_smul' x y := by funext a; ext1; simp [smul_sum]
omit [Fintype F] [DecidableEq A] [DecidableEq J] in
theorem commC (P : A → F[X]) (r : J → A → degreeLT F (e + 1)) (μ) : ∑ a, P a * (mixC D r μ a).1 = ∑ j, (μ j).1 * ∑ a, P a * (r j a).1 := by
  simp only [mixC, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum, mul_sum, mul_left_comm (P _)]; exact sum_comm
/-- needs that leave free all multiples of a product of monic primes of degree e + 1, of total degree at most D (distinct or not) -/
theorem biasC (n : Need F (A → degreeLT F (D + e))) (ps : List F[X]) (hp : ∀ π ∈ ps, π.Monic ∧ Irreducible π ∧ π.degree = (e + 1 : ℕ)) (hD : ps.prod.degree ≤ D)
    (h0 : ∀ g : A → degreeLT F (D + e), (∀ a, ps.prod ∣ (g a).1) → g ∈ n.G0) :
    Bias n (unif (J → A → degreeLT F (e + 1))) (mixC D) (((Fintype.card F : ℝ) ^ (e + 1))⁻¹ ^ Fintype.card J) := fun z z0 zg => by
  have mo : ps.prod.Monic := List.prod_induction _ (fun _ _ => Monic.mul) monic_one fun π m => (hp π m).1
  have lt : ∀ f, f %ₘ ps.prod ∈ degreeLT F D := fun f => mem_degreeLT.2 ((degree_modByMonic_lt f mo).trans_le hD)
  let red : F[X] →ₗ[F] degreeLT F (D + e) := (modByMonicHom ps.prod).codRestrict _ fun f => degreeLT_mono (Nat.le_add_right ..) (lt f)
  let y := z.comp (red.compLeft A)
  have dv : ∀ f, ps.prod ∣ f %ₘ ps.prod - f := fun f => ⟨-(f /ₘ ps.prod), by rw [modByMonic_eq_sub_mul_div]; ring⟩
  have yz : ∀ (f : A → F[X]) (g : A → degreeLT F (D + e)), (∀ a, ps.prod ∣ f a - g a) → y f = z g := fun f g k =>
    sub_eq_zero.1 ((map_sub z ..).symm.trans (zg _ (h0 _ fun a => by simpa [red] using dvd_add (dv (f a)) (k a))))
  let N : Submodule F[X] (A → F[X]) := ⟨⟨⟨{f | ∀ m : F[X], y (m • f) = 0}, fun u v m => by rw [smul_add, map_add, u m, v m, add_zero]⟩, fun m => by simp⟩,
    fun c g x m => by rw [smul_smul]; exact x _⟩
  obtain ⟨π, mp, q, nq⟩ : ∃ π ∈ ps, ∃ q, q ∉ N ⊔ LinearMap.range (LinearMap.lsmul F[X] (A → F[X]) π) := by
    by_contra c; push Not at c
    have : ∀ l : List F[X], l ⊆ ps → ∀ q, ∃ w, q - l.prod • w ∈ N := fun l => by
      induction l with
      | nil => exact fun _ q => ⟨q, by simp⟩
      | cons π l ih =>
        intro s q; obtain ⟨u, mu, _, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (c π (s (.head _)) q); obtain ⟨w, k⟩ := ih (List.cons_subset.1 s).2 v
        exact ⟨w, by simpa [mul_smul, smul_sub, add_sub_assoc] using N.add_mem mu (N.smul_mem π k)⟩
    refine z0 (LinearMap.ext fun g => ?_)
    obtain ⟨w, k⟩ := this ps (List.Subset.refl _) fun a => g a
    exact (yz _ g fun a => by simp).symm.trans (k 1)
  obtain ⟨p1, p2, p3⟩ := hp π mp
  generalize hN : N ⊔ LinearMap.range (LinearMap.lsmul F[X] (A → F[X]) π) = N' at nq
  have pm : ∀ w, π • w ∈ N' := fun w => hN ▸ Submodule.mem_sup_right ⟨w, rfl⟩
  let φ : (A → degreeLT F (e + 1)) →+ _ := N'.mkQ.toAddMonoidHom.comp ((degreeLT F (e + 1)).subtype.compLeft A).toAddMonoidHom
  have b := Pr_ker φ (fun (g : degreeLT F (e + 1)) a => ⟨(g.1 * q a) %ₘ π, mem_degreeLT.2 (p3 ▸ degree_modByMonic_lt _ p1)⟩) fun g g' k => by
    have k : (fun a => (g.1 * q a) %ₘ π) - (fun a => (g'.1 * q a) %ₘ π) ∈ N' := (Submodule.Quotient.eq _).1 k
    have k : (g - g').1 • q ∈ N' := by
      convert N'.add_mem k (pm fun a => (g.1 * q a) /ₘ π - (g'.1 * q a) /ₘ π) using 1
      funext a; simp [modByMonic_eq_sub_mul_div]; ring
    by_contra ne
    obtain ⟨u, v, w⟩ := p2.coprime_iff_not_dvd.2 (p1.not_dvd_of_degree_lt (q := (g - g').1) (by simpa [sub_eq_zero] using ne) (p3 ▸ mem_degreeLT.1 (g - g').2))
    exact nq (by simpa only [smul_smul, ← add_smul, w, one_smul] using N'.add_mem (N'.smul_mem u (pm q)) (N'.smul_mem v k))
  rw [card_lt, Nat.cast_pow] at b
  refine (Pr_mono _ fun r a j => ?_).trans ((Pr_pi (φ · = 0)).trans_le (pow_le_pow_left₀ (Pr_nn ..) b _))
  refine (Submodule.Quotient.mk_eq_zero _).2 (hN ▸ Submodule.mem_sup_left fun m => (yz _ _ fun x => ?_).trans (a (Pi.single j ⟨_, lt m⟩)))
  have : (mixC D r (Pi.single j ⟨_, lt m⟩) x).1 = m %ₘ ps.prod * r j x := by
    simp only [mixC, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum]; rw [sum_eq_single j (fun i _ n => by simp [n]) (by simp)]; simp
  rw [this]; simpa [sub_mul] using (dvd_sub_comm.1 (dv m)).mul_right (r j x).1
end Bounds
end MaskShift
#print axioms MaskShift.biasA
#print axioms MaskShift.biasT
#print axioms MaskShift.biasC
