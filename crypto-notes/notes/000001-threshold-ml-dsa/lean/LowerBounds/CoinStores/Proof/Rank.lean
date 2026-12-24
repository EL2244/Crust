import LowerBounds.CoinStores.Proof.Private

/-! # The rank bound

Relations among residues in which the masks cancel form a space `W`. Its restriction to the residues of the `m` parties
outside a coalition must carry each mixed difference that leaves the coalition, and it is orthogonal to what the masks
leave free there. -/

set_option linter.unusedSectionVars false

noncomputable section

namespace LowerBounds.CoinStores

open Finset LowerBounds.Entropy Module
open scoped Classical

theorem finrank_le_of_factor {F V A B : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] [FiniteDimensional F V] (W : Submodule F V) (Λ : V →ₗ[F] A) (ρ : V →ₗ[F] B)
    (h : ∀ w ∈ W, ρ w = 0 → Λ w = 0) (hs : W.map Λ = ⊤) : finrank F A ≤ finrank F (W.map ρ) := by
  have e1 := LinearMap.finrank_range_add_finrank_ker (Λ.domRestrict W)
  have e2 := LinearMap.finrank_range_add_finrank_ker (ρ.domRestrict W)
  rw [LinearMap.range_domRestrict] at e1 e2
  rw [hs, finrank_top] at e1
  have : finrank F (LinearMap.ker (ρ.domRestrict W)) ≤ finrank F (LinearMap.ker (Λ.domRestrict W)) :=
    Submodule.finrank_mono fun w hw => h w w.2 hw
  omega

theorem finrank_add_le_of_orthogonal {F ι : Type} [Field F] [Fintype ι] (P Z : Submodule F (ι → F))
    (h : ∀ p ∈ P, ∀ z ∈ Z, p ⬝ᵥ z = 0) : finrank F P + finrank F Z ≤ Fintype.card ι := by
  have e := Subspace.finrank_add_finrank_dualAnnihilator_eq Z
  rw [finrank_fintype_fun_eq_card] at e
  have : finrank F (P.map (dotProductEquiv F ι).toLinearMap) ≤ finrank F Z.dualAnnihilator := by
    refine Submodule.finrank_mono ?_
    rintro _ ⟨p, hp, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro z hz
    simpa using h p hp z hz
  rw [LinearEquiv.finrank_map_eq] at this
  omega

section Mixed
variable {F : Type} [Field F] {N : ℕ} {Y : Fin N → Type}

/-- A function that does not see the change at one member has no mixed difference. -/
theorem mixed_eq_zero {S : Finset (Fin N)} {a b : ∀ i, Y i} {f : (∀ i, Y i) → F} {i : Fin N} (hi : i ∈ S)
    (h : ∀ A : Finset (Fin N), i ∉ A →
      f (fun j => if j ∈ insert i A then a j else b j) = f fun j => if j ∈ A then a j else b j) : mixed S a b f = 0 := by
  unfold mixed
  rw [← insert_erase hi, sum_powerset_insert (notMem_erase i S), ← sum_add_distrib]
  refine sum_eq_zero fun A hA => ?_
  have hiA : i ∉ A := fun hm => notMem_erase i S (mem_powerset.1 hA hm)
  rw [h A hiA, card_insert_of_notMem hiA]
  ring

theorem mixed_eq_zero_of_ignores {S : Finset (Fin N)} (a b : ∀ i, Y i) {f : (∀ i, Y i) → F} {i : Fin N} (hi : i ∈ S)
    (h : ∀ x x', (∀ j, j ≠ i → x j = x' j) → f x = f x') : mixed S a b f = 0 :=
  mixed_eq_zero hi fun A _ => h _ _ fun j hj => by simp [hj]

/-- The mixed difference as a linear map on functions. -/
def mixedLin (S : Finset (Fin N)) (a b : ∀ i, Y i) : ((∀ i, Y i) → F) →ₗ[F] F where
  toFun := mixed S a b
  map_add' f g := by simp [mixed, mul_add, sum_add_distrib]
  map_smul' c f := by simp [mixed, mul_sum, mul_left_comm]

end Mixed

/-- The mixed differences over sets of `g` parties, read on the targets, determine their weights. -/
def Spans {F : Type} [Field F] {N : ℕ} {Y : Fin N → Type} (T g : ℕ) (target : Finset (Fin N) → (∀ i, Y i) → F)
    (a b : Finset (Fin N) → ∀ i, Y i) : Prop :=
  ∀ μ : Finset (Fin N) → F, (∀ S : Finset (Fin N), S.card = T →
    ∑ e ∈ powersetCard g univ, μ e * mixed e (a e) (b e) (target S) = 0) → ∀ e, e.card = g → μ e = 0

namespace LinearStore

variable {F : Type} [Field F] [Fintype F] {N : ℕ} {Y : Fin N → Type} [∀ i, Fintype (Y i)] {T q : ℕ}
  {target : Finset (Fin N) → (∀ i, Y i) → F} (s : LinearStore F Y T q target)

/-- The places of all residues. -/
abbrev Place : Type := Σ i, Fin (s.d i)

/-- Restriction to the residues of `H`. -/
def onto (H : Finset (Fin N)) : (s.Place → F) →ₗ[F] ({k : s.Place // k.1 ∈ H} → F) := LinearMap.funLeft F F Subtype.val

/-- What the masks leave free at `H` when the residues of all others stay. -/
def free (H : Finset (Fin N)) : Submodule F ({k : s.Place // k.1 ∈ H} → F) :=
  (LinearMap.range s.U.mulVecLin ⊓ ⨅ k : {k : s.Place // k.1 ∉ H}, LinearMap.ker (LinearMap.proj k.1)).map (s.onto H)

theorem mem_free (H : Finset (Fin N)) (r : Fin s.masks → F) (h : ∀ k : s.Place, k.1 ∉ H → s.U.mulVec r k = 0) :
    s.onto H (s.U.mulVec r) ∈ s.free H :=
  Submodule.mem_map_of_mem ⟨⟨r, rfl⟩, (Submodule.mem_iInf _).2 fun k => h k.1 k.2⟩

/-- The form of all members of a set, as one vector. -/
def whole (l : Fin q) (S : Finset (Fin N)) : s.Place → F := fun k => if k.1 ∈ S then s.form l S k.1 k.2 else 0

theorem whole_dot (l : Fin q) (S : Finset (Fin N)) (v : s.Place → F) :
    s.whole l S ⬝ᵥ v = ∑ i ∈ S, ∑ c, s.form l S i c * v ⟨i, c⟩ := by
  unfold dotProduct whole
  rw [Fintype.sum_sigma, ← sum_subset (subset_univ S) fun i _ hi => by simp [hi]]
  exact sum_congr rfl fun i hi => by simp [hi]

theorem whole_ψ (l : Fin q) {S : Finset (Fin N)} (hS : S.card = T) (x : ∀ i, Fin q → Y i) :
    s.whole l S ⬝ᵥ s.ψ x = target S (fun i => x i l) - ∑ i ∈ S, s.own l S i (x i) := by
  have := s.sums l S hS x 0
  rw [Matrix.mulVec_zero, zero_add, sum_add_distrib] at this
  rw [whole_dot, ← this]
  ring

theorem whole_masks (l : Fin q) {S : Finset (Fin N)} (hS : S.card = T) (x : ∀ i, Fin q → Y i) (r : Fin s.masks → F) :
    s.whole l S ⬝ᵥ s.U.mulVec r = 0 := by
  have e := s.sums l S hS x r
  rw [sum_add_distrib, ← whole_dot, dotProduct_add, s.whole_ψ l hS] at e
  linear_combination e

theorem card_places (H : Finset (Fin N)) : Fintype.card {k : s.Place // k.1 ∈ H} = ∑ i ∈ H, s.d i := by
  rw [Fintype.card_subtype, card_eq_sum_ones, sum_filter, Fintype.sum_sigma,
    ← sum_subset (subset_univ H) fun i _ hi => by simp [hi]]
  exact sum_congr rfl fun i hi => by simp [hi]

theorem rank_bound {g : ℕ} (hg : 2 ≤ g) {a b : Finset (Fin N) → ∀ i, Y i} (hab : Spans T g target a b)
    (x₀ : ∀ i, Fin q → Y i) (H : Finset (Fin N)) (hs : s.Shifts Hᶜ) :
    q * ((powersetCard g univ).filter fun e => ¬ e ⊆ Hᶜ).card + finrank F (s.free H) ≤ ∑ i ∈ H, s.d i := by
  let G := (powersetCard g (univ : Finset (Fin N))).filter fun e => ¬ e ⊆ Hᶜ
  let up (l : Fin q) (y : ∀ i, Y i) : ∀ i, Fin q → Y i := fun i => Function.update (x₀ i) l (y i)
  let W : Submodule F (s.Place → F) := LinearMap.ker s.U.vecMulLinear
  let φ : (s.Place → F) →ₗ[F] ((∀ i, Fin q → Y i) → F) := LinearMap.pi fun x => (dotProductBilin F F).flip (s.ψ x)
  let Δ : ((∀ i, Fin q → Y i) → F) →ₗ[F] (Fin q × G → F) :=
    LinearMap.pi fun z => mixedLin z.2.1 (up z.1 (a z.2.1)) (up z.1 (b z.2.1))
  have hW : ∀ w ∈ W, ∀ r, w ⬝ᵥ s.U.mulVec r = 0 := fun w hw r => by
    rw [Matrix.dotProduct_mulVec, show Matrix.vecMul w s.U = 0 from hw, zero_dotProduct]
  have hcard : ∀ e : G, e.1.card = g := fun e => (mem_powersetCard.1 (mem_filter.1 e.2).1).2
  have h1 : ∀ w ∈ W, s.onto H w = 0 → (Δ ∘ₗ φ) w = 0 := by
    intro w hw h0
    funext z
    obtain ⟨i, hi, hiH⟩ := not_subset.1 (mem_filter.1 z.2.2).2
    refine mixed_eq_zero_of_ignores _ _ hi fun x x' hx => ?_
    obtain ⟨r, hr⟩ := hs x x' fun j hj => hx j fun e => hiH (e ▸ hj)
    show w ⬝ᵥ s.ψ x = w ⬝ᵥ s.ψ x'
    rw [← sub_eq_zero, ← dotProduct_sub, ← hW w hw r]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : k.1 ∈ H
    · rw [show w k = 0 from congrFun h0 ⟨k, hk⟩, zero_mul, zero_mul]
    · rw [hr k (mem_compl.2 hk), Pi.sub_apply]
  have hval : ∀ l (S : Finset (Fin N)), S.card = T → ∀ z : Fin q × G, (Δ ∘ₗ φ) (s.whole l S) z =
      if z.1 = l then mixed z.2.1 (a z.2.1) (b z.2.1) (target S) else 0 := by
    intro l S hS z
    have e : φ (s.whole l S) = (fun x => target S fun i => x i l) - ∑ i ∈ S, fun x => s.own l S i (x i) := by
      funext x
      rw [Pi.sub_apply, Finset.sum_apply]
      exact s.whole_ψ l hS x
    show mixedLin z.2.1 (up z.1 (a z.2.1)) (up z.1 (b z.2.1)) (φ (s.whole l S)) = _
    rw [e, map_sub, map_sum, sum_eq_zero, sub_zero]
    · change mixed z.2.1 (up z.1 (a z.2.1)) (up z.1 (b z.2.1)) (fun x => target S fun i => x i l) = _
      split_ifs with hz
      · subst hz
        unfold mixed
        refine sum_congr rfl fun A _ => congrArg _ (congrArg _ (funext fun i => ?_))
        by_cases hi : i ∈ A <;> simp only [hi, if_true, if_false, up, Function.update_self]
      · obtain ⟨i, hi⟩ : z.2.1.Nonempty := card_pos.1 (by rw [hcard]; omega)
        refine mixed_eq_zero hi fun A _ => congrArg _ (funext fun j => ?_)
        have hz' : l ≠ z.1 := fun e => hz e.symm
        beta_reduce
        split_ifs <;> simp only [up, Function.update_of_ne hz']
    · intro i _
      obtain ⟨j, hj, hji⟩ := exists_mem_ne (s := z.2.1) (by rw [hcard]; omega) i
      change mixed z.2.1 (up z.1 (a z.2.1)) (up z.1 (b z.2.1)) (fun x => s.own l S i (x i)) = 0
      exact mixed_eq_zero_of_ignores _ _ hj fun x x' hx => by rw [hx i hji.symm]
  have h2 : W.map (Δ ∘ₗ φ) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    refine hf ((Pi.basisFun F (Fin q × G)).ext fun z => ?_)
    let μ : Finset (Fin N) → F := fun e => if he : e ∈ G then f (Pi.single (z.1, ⟨e, he⟩) 1) else 0
    have hμ := hab μ (fun S hS => ?_) z.2.1 (hcard z.2)
    · simpa [μ, z.2.2] using hμ
    have hmem : s.whole z.1 S ∈ W := by
      funext k
      have := s.whole_masks z.1 hS x₀ (Pi.single k 1)
      rw [Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at this
      exact this
    have h0 : f ((Δ ∘ₗ φ) (s.whole z.1 S)) = 0 := hle (Submodule.mem_map_of_mem hmem)
    rw [← univ_sum_single ((Δ ∘ₗ φ) (s.whole z.1 S)), map_sum, Fintype.sum_prod_type,
      sum_eq_single z.1 (fun l _ hl => sum_eq_zero fun e _ => by rw [hval _ _ hS, if_neg hl]; simp) (by simp)] at h0
    rw [← h0, ← sum_subset (filter_subset (fun e => ¬ e ⊆ Hᶜ) _) fun e h1 h2 => by
      rw [show μ e = 0 from dif_neg h2, zero_mul], ← sum_coe_sort]
    refine sum_congr rfl fun e _ => ?_
    rw [hval _ _ hS, if_pos rfl, show μ e = f (Pi.single (z.1, e) 1) from dif_pos e.2, mul_comm, ← smul_eq_mul, ← map_smul,
      ← Pi.single_smul, smul_eq_mul, mul_one]
  have h3 := finrank_le_of_factor W (Δ ∘ₗ φ) (s.onto H) h1 h2
  have h4 := finrank_add_le_of_orthogonal (W.map (s.onto H)) (s.free H) (by
    rintro _ ⟨w, hw, rfl⟩ _ ⟨u, ⟨⟨r, rfl⟩, hu⟩, rfl⟩
    have hu' : ∀ k : s.Place, k.1 ∉ H → s.U.mulVec r k = 0 := fun k hk => (Submodule.mem_iInf _).1 hu ⟨k, hk⟩
    rw [← hW w hw r]
    unfold dotProduct
    rw [← sum_subset (subset_univ (univ.filter fun k : s.Place => k.1 ∈ H)) fun k _ hk => by
      rw [hu' k (by simpa using hk), mul_zero]]
    exact (sum_subtype _ (by simp) fun k => w k * s.U.mulVec r k).symm)
  rw [finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at h3
  rw [s.card_places] at h4
  exact (Nat.add_le_add_right h3 _).trans h4

end LinearStore

end LowerBounds.CoinStores

end
