import Mathlib
section
namespace LeafLowerBound
open Finset Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {K R W L : Type*} [Field K] [AddCommGroup R] [Module K R] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W] [DecidableEq L]

/-- T is private: every data value is the data part of a row vanishing on T. -/
def Priv (π : R →ₗ[K] W) (ℓ : L → R →ₗ[K] K) (T : Finset L) : Prop :=
  ∀ w, ∃ r, π r = w ∧ ∀ l ∈ T, ℓ l r = 0

/-- Priv is the condition "span(T) meets W* in 0". -/
theorem priv_iff (π : R →ₗ[K] W) (ℓ : L → R →ₗ[K] K) (T : Finset L) :
    Priv π ℓ T ↔ ∀ φ : W →ₗ[K] K, φ ∘ₗ π ∈ Submodule.span K (ℓ '' (T : Set L)) → φ = 0 := by
  constructor
  · intro h φ hφ
    ext w
    obtain ⟨r, rfl, hr⟩ := h w
    have : ∀ ψ ∈ Submodule.span K (ℓ '' (T : Set L)), ψ r = 0 := by
      intro ψ hψ
      induction hψ using Submodule.span_induction with
      | mem x hx => obtain ⟨l, hl, rfl⟩ := hx; exact hr l hl
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | smul a x _ hx => simp [hx]
    simpa using this _ hφ
  · intro h w
    by_contra hw
    let N : Submodule K R := ⨅ l : T, LinearMap.ker (ℓ l)
    have hwn : w ∉ N.map π := by
      rintro ⟨r, hr, rfl⟩
      exact hw ⟨r, rfl, fun l hl => by simpa using (Submodule.mem_iInf _).1 hr ⟨l, hl⟩⟩
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_notMem hwn
    have h1 : φ ∘ₗ π ∈ Submodule.span K (Set.range fun l : T => ℓ l) := by
      apply mem_span_of_iInf_ker_le_ker
      intro r hr
      exact hφ ⟨r, hr, rfl⟩
    have h2 : (Set.range fun l : T => ℓ l) = ℓ '' (T : Set L) := by
      ext ψ; simp
    rw [h2] at h1
    exact hφ0 (by rw [h φ h1]; rfl)

theorem exists_del (π : R →ₗ[K] W) (ℓ : L → R →ₗ[K] K) (T S : Finset L) (hT : Priv π ℓ T)
    (hc : (S \ T).card < finrank K W) : ∃ δ, π δ ≠ 0 ∧ ∀ l ∈ S, ℓ l δ = 0 := by
  classical
  let b := Module.finBasis K W
  choose g hg1 hg2 using hT
  let σ : W →ₗ[K] R := b.constr K (fun i => g (b i))
  have h1 : ∀ w, π (σ w) = w := by
    have : π ∘ₗ σ = LinearMap.id := b.ext (fun i => by simp [σ, hg1])
    intro w; simpa using LinearMap.congr_fun this w
  have h2 : ∀ l ∈ T, ∀ w, ℓ l (σ w) = 0 := by
    intro l hl w
    have : ℓ l ∘ₗ σ = 0 := b.ext (fun i => by simp [σ, hg2 _ l hl])
    simpa using LinearMap.congr_fun this w
  let f : W →ₗ[K] (↥(S \ T) → K) := LinearMap.pi (fun l => ℓ l ∘ₗ σ)
  have hk : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hc)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨σ w, by rwa [h1], fun l hl => ?_⟩
  by_cases hlT : l ∈ T
  · exact h2 l hlT w
  · have := congrFun (LinearMap.mem_ker.1 hw) ⟨l, by simp [hl, hlT]⟩
    simpa [f] using this

variable {Sd Hd : Type*} [Fintype Sd] [Fintype Hd] [DecidableEq Sd] [DecidableEq Hd]

/-- Seeded leaves are free: independent of each other and of the data. -/
def Seeded (π : R →ₗ[K] W) (ℓ : Sd ⊕ Hd → R →ₗ[K] K) : Prop :=
  ∀ i, ∃ e, π e = 0 ∧ ∀ i', ℓ (.inl i') e = if i' = i then 1 else 0

theorem rank_step (π : R →ₗ[K] W) (ℓ : Sd ⊕ Hd → R →ₗ[K] K) (hs : Seeded π ℓ)
    (H : Finset Sd) (Th : Finset Hd) (hT : Priv π ℓ (Hᶜ.disjSum Th)) (hc : Th.card < H.card) :
    ∃ i ∈ H, Priv π ℓ ((H.erase i)ᶜ.disjSum Th) := by
  classical
  choose e he1 he2 using hs
  let c : (↥H → K) →ₗ[K] R := Fintype.linearCombination K (fun i : H => e i)
  let f : (↥H → K) →ₗ[K] (↥Th → K) := LinearMap.pi (fun j => ℓ (.inr j) ∘ₗ c)
  have hk : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hc)
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs0
  have hi : s i ≠ 0 := hi
  have c1 : π (c s) = 0 := by simp [c, Fintype.linearCombination_apply, he1]
  have c2 : ℓ (.inl i) (c s) = s i := by
    simp only [c, Fintype.linearCombination_apply, map_sum, map_smul, he2, smul_eq_mul]
    rw [Finset.sum_eq_single i] <;> simp
    intro a ha h1 h2; exact absurd h2.symm h1
  have c3 : ∀ i', i' ∉ H → ℓ (.inl i') (c s) = 0 := by
    intro i' hi'
    simp only [c, Fintype.linearCombination_apply, map_sum, map_smul, he2, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro a _
    have : i' ≠ a := by rintro rfl; exact hi' a.2
    simp [this]
  have c4 : ∀ j ∈ Th, ℓ (.inr j) (c s) = 0 := by
    intro j hj
    have := congrFun (LinearMap.mem_ker.1 hs) ⟨j, hj⟩
    simpa [f] using this
  refine ⟨i, i.2, fun w => ?_⟩
  obtain ⟨r, hr1, hr2⟩ := hT w
  refine ⟨r - (ℓ (.inl i) r / s i) • c s, by simp [c1, hr1], ?_⟩
  rintro (a | j) hl
  · by_cases ha : a = i
    · subst ha; simp [c2, hi]
    · have haH : a ∉ H := by simpa [ha] using hl
      simp [c3 a haH, hr2 (.inl a) (by simpa using haH)]
  · have hj : j ∈ Th := by simpa using hl
    simp [c4 j hj, hr2 (.inr j) (by simpa using hj)]

/-- rank step of claim_forgery: H = hidden seeds; keep u = min(|H|, th) of them. -/
theorem rank_carry (π : R →ₗ[K] W) (ℓ : Sd ⊕ Hd → R →ₗ[K] K) (hs : Seeded π ℓ) (Th : Finset Hd) :
    ∀ (n : ℕ) (H : Finset Sd), H.card = n → Priv π ℓ (Hᶜ.disjSum Th) →
      ∃ H' ⊆ H, H'.card = min n Th.card ∧ Priv π ℓ (H'ᶜ.disjSum Th) := by
  intro n
  induction n with
  | zero => intro H h hp; exact ⟨H, subset_rfl, by simp [h], hp⟩
  | succ n ih =>
    intro H h hp
    by_cases hc : Th.card < H.card
    · obtain ⟨i, hi, hp'⟩ := rank_step π ℓ hs H Th hp hc
      obtain ⟨H', h1, h2, h3⟩ := ih (H.erase i) (by rw [card_erase_of_mem hi, h]; rfl) hp'
      exact ⟨H', h1.trans (erase_subset _ _), by omega, h3⟩
    · exact ⟨H, subset_rfl, by omega, hp⟩

theorem avg {Ω I : Type*} [Fintype Ω] (F : Finset I) (hF : F.Nonempty) (p : Ω → ℝ) (hp : ∀ t, 0 ≤ p t)
    (hp1 : ∑ t, p t = 1) (C : I → Ω → Prop) [∀ i t, Decidable (C i t)] (P : ℝ)
    (h : ∀ t, P * F.card ≤ (F.filter (C · t)).card) :
    ∃ i ∈ F, P ≤ ∑ t, if C i t then p t else 0 := by
  apply exists_le_of_sum_le hF
  rw [sum_comm]
  calc ∑ _i ∈ F, P = ∑ t, p t * (P * F.card) := by rw [← sum_mul, hp1]; simp [mul_comm]
    _ ≤ _ := by
      apply sum_le_sum; intro t _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm _ (p t)]
      exact mul_le_mul_of_nonneg_left (h t) (hp t)

theorem sup_count {α : Type*} [Fintype α] [DecidableEq α] (T : Finset α) (a : ℕ) (ha : a ≤ Fintype.card α) :
    ((a.choose T.card : ℝ) / (Fintype.card α).choose T.card) * (powersetCard a (univ : Finset α)).card
      ≤ ((powersetCard a (univ : Finset α)).filter (T ⊆ ·)).card := by
  by_cases h : T.card ≤ a
  · rw [card_filter_powersetCard_subset T univ a (subset_univ _) h, card_powersetCard, card_univ]
    have h1 := Nat.choose_mul (n := Fintype.card α) (k := a) (s := T.card) h
    have h2 : (0:ℝ) < (Fintype.card α).choose T.card := by
      exact_mod_cast Nat.choose_pos (h.trans ha)
    rw [div_mul_eq_mul_div, div_le_iff₀ h2]
    have : ((Fintype.card α).choose a * a.choose T.card : ℝ) = (Fintype.card α).choose T.card * (Fintype.card α - T.card).choose (a - T.card) := by exact_mod_cast h1
    linarith
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

open Classical in
/-- Some del, fixed before every coin, has nonzero data and vanishes on T with probability >= P. -/
theorem private_del_exists {Ω I : Type*} [Fintype Ω] (π : R →ₗ[K] W) (ℓ : L → R →ₗ[K] K) (hW : 0 < finrank K W)
    (F : Finset I) (hF : F.Nonempty) (S : I → Finset L) (p : Ω → ℝ) (hp : ∀ t, 0 ≤ p t)
    (hp1 : ∑ t, p t = 1) (T T' : Ω → Finset L) (hTT : ∀ t, T t ⊆ T' t) (hpr : ∀ t, Priv π ℓ (T' t))
    (hc : ∀ i ∈ F, ∀ t, T' t ⊆ S i → (S i \ T' t).card < finrank K W) (P : ℝ)
    (h : ∀ t, P * F.card ≤ (F.filter (fun i => T' t ⊆ S i)).card) :
    ∃ δ, π δ ≠ 0 ∧ P ≤ ∑ t, if ∀ l ∈ T t, ℓ l δ = 0 then p t else 0 := by
  obtain ⟨i, hi, hP⟩ := avg F hF p hp hp1 (fun i t => T' t ⊆ S i) P h
  by_cases hex : ∃ t, T' t ⊆ S i
  · obtain ⟨t0, ht0⟩ := hex
    obtain ⟨δ, h1, h2⟩ := exists_del π ℓ _ _ (hpr t0) (hc i hi t0 ht0)
    refine ⟨δ, h1, hP.trans (sum_le_sum fun t _ => ?_)⟩
    by_cases ht : T' t ⊆ S i
    · have : ∀ l ∈ T t, ℓ l δ = 0 := fun l hl => h2 l (ht (hTT t hl))
      simp only [ht, if_true]; rw [if_pos this]
    · simp only [ht, if_false]; split_ifs; exacts [hp t, le_rfl]
  · have hne : Nonempty Ω := by
      by_contra hn
      rw [not_nonempty_iff] at hn
      simp at hp1
    obtain ⟨t0⟩ := hne
    obtain ⟨δ, h1, -⟩ := exists_del π ℓ (T' t0) (T' t0) (hpr t0) (by simpa using hW)
    refine ⟨δ, h1, hP.trans (sum_le_sum fun t _ => ?_)⟩
    have ht : ¬ T' t ⊆ S i := fun ht => hex ⟨t, ht⟩
    simp only [ht, if_false]; split_ifs; exacts [hp t, le_rfl]

/-- A scheme in the leaf model after the fold. O = coins up to the last (they fix the claim functional om),
Ω = the last coin (independent of O, reads no message). -/
structure LeafScheme (π : R →ₗ[K] W) (ℓ : L → R →ₗ[K] K) (O Ω Msg : Type*) [Fintype O] [Fintype Ω] where
  q : O → ℝ
  p : Ω → ℝ
  q0 : ∀ o, 0 ≤ q o
  q1 : ∑ o, q o = 1
  p0 : ∀ t, 0 ≤ p t
  p1 : ∑ t, p t = 1
  om : O → W →ₗ[K] K
  T : Ω → Finset L
  priv : ∀ t, Priv π ℓ (T t)
  msg : O → R → Msg
  V : O → Ω → K → (L → K) → Msg → Prop
  loc : ∀ o t v a b m, (∀ l ∈ T t, a l = b l) → V o t v a m → V o t v b m
  complete : ∀ o t r, V o t (om o (π r)) (fun l => ℓ l r) (msg o r)

variable {O Ω Msg : Type*} [Fintype O] [Fintype Ω]

open Classical in
/-- acceptance probability of the prover that is bound to the folded row r o, claims v o, and goes on honestly on r + c del. -/
noncomputable def LeafScheme.win {π : R →ₗ[K] W} {ℓ : L → R →ₗ[K] K} (M : LeafScheme π ℓ O Ω Msg) (δ : R) (r : O → R) (v : O → K) : ℝ :=
  ∑ o, ∑ t, if M.V o t (v o) (fun l => ℓ l (r o))
      (M.msg o (r o + ((v o - M.om o (π (r o))) / M.om o (π δ)) • δ)) then M.q o * M.p t else 0

open Classical in
/-- om lies in any fixed proper subspace with probability <= eta. -/
def LeafScheme.Gen {π : R →ₗ[K] W} {ℓ : L → R →ₗ[K] K} (M : LeafScheme π ℓ O Ω Msg) (η : ℝ) : Prop :=
  ∀ U : Submodule K (W →ₗ[K] K), U ≠ ⊤ → (∑ o, if M.om o ∈ U then M.q o else 0) ≤ η

open Classical in
theorem win_ge {π : R →ₗ[K] W} {ℓ : L → R →ₗ[K] K} (M : LeafScheme π ℓ O Ω Msg) (η : ℝ) (hη : M.Gen η)
    (δ : R) (hδ : π δ ≠ 0) (P : ℝ) (hP0 : 0 ≤ P)
    (hP : P ≤ ∑ t, if ∀ l ∈ M.T t, ℓ l δ = 0 then M.p t else 0) (r : O → R) (v : O → K) :
    P * (1 - η) ≤ M.win δ r v := by
  let U : Submodule K (W →ₗ[K] K) := LinearMap.ker (LinearMap.applyₗ (π δ))
  have hU : U ≠ ⊤ := by
    intro h
    apply hδ
    rw [← Module.forall_dual_apply_eq_zero_iff K]
    intro φ
    have : φ ∈ U := h ▸ Submodule.mem_top
    simpa [U] using this
  have h1 := hη U hU
  have h2 : 1 - η ≤ ∑ o, if M.om o ∈ U then 0 else M.q o := by
    have : (∑ o, if M.om o ∈ U then M.q o else 0) + (∑ o, if M.om o ∈ U then 0 else M.q o) = 1 := by
      rw [← sum_add_distrib, ← M.q1]; apply sum_congr rfl; intro o _; split_ifs <;> simp
    linarith
  refine (mul_le_mul_of_nonneg_left h2 hP0).trans ?_
  rw [mul_sum]
  apply sum_le_sum; intro o _
  split_ifs with ho
  · rw [mul_zero]; apply sum_nonneg; intro t _; split_ifs; exacts [mul_nonneg (M.q0 o) (M.p0 t), le_rfl]
  · have ho' : M.om o (π δ) ≠ 0 := by simpa [U] using ho
    refine (mul_le_mul_of_nonneg_right hP (M.q0 o)).trans ?_
    rw [sum_mul]
    apply sum_le_sum; intro t _
    by_cases ht : ∀ l ∈ M.T t, ℓ l δ = 0
    · have hc := M.complete o t (r o + ((v o - M.om o (π (r o))) / M.om o (π δ)) • δ)
      have hv : M.om o (π (r o + ((v o - M.om o (π (r o))) / M.om o (π δ)) • δ)) = v o := by
        simp only [map_add, map_smul, smul_eq_mul]; field_simp; ring
      rw [hv] at hc
      have := M.loc o t _ _ (fun l => ℓ l (r o)) _ (fun l hl => by simp [ht l hl]) hc
      rw [if_pos ht, if_pos this, mul_comm]
    · rw [if_neg ht, zero_mul]; split_ifs; exacts [mul_nonneg (M.q0 o) (M.p0 t), le_rfl]

/-- any law with |T|=t on n leaves. -/
theorem claim_forgery_any [Fintype L] {π : R →ₗ[K] W} {ℓ : L → R →ₗ[K] K} (M : LeafScheme π ℓ O Ω Msg) (η : ℝ)
    (hη : M.Gen η) (kd t : ℕ) (hkd : finrank K W = kd) (h0 : 0 < kd) (hT : ∀ τ, (M.T τ).card = t) :
    ∃ δ, ∀ r v, (((min (Fintype.card L) (t + kd - 1)).choose t : ℝ) / (Fintype.card L).choose t) * (1 - η)
      ≤ M.win δ r v := by
  classical
  obtain ⟨δ, h1, h2⟩ := private_del_exists π ℓ (by omega) (powersetCard (min (Fintype.card L) (t + kd - 1)) univ)
    (by rw [powersetCard_nonempty]; simp) (fun i => i) M.p M.p0 M.p1 M.T M.T (fun _ => subset_rfl) M.priv
    (by
      intro i hi τ hs
      have := (mem_powersetCard.1 hi).2
      have h3 := hT τ
      rw [card_sdiff_of_subset hs]; omega)
    (((min (Fintype.card L) (t + kd - 1)).choose t : ℝ) / (Fintype.card L).choose t)
    (by
      intro τ
      have := sup_count (M.T τ) (min (Fintype.card L) (t + kd - 1)) (min_le_left _ _)
      rw [hT τ] at this
      convert this)
  exact ⟨δ, win_ge M η hη δ h1 _ (by positivity) h2⟩

/-- The bound of claim_forgery at x. -/
noncomputable def bnd (m nh kd ts th x : ℕ) : ℝ :=
  (((min (m - ts) th).choose x : ℝ) * (min nh (kd - 1 + x + th - min (m - ts) th)).choose th) /
    (m.choose x * nh.choose th)

/-- claim_forgery: for every x, one del makes EVERY claim v (false ones included) about every
committed row r pass with probability >= p_x (1-eta). -/
theorem claim_forgery {π : R →ₗ[K] W} {ℓ : Sd ⊕ Hd → R →ₗ[K] K} (hs : Seeded π ℓ) (M : LeafScheme π ℓ O Ω Msg) (η : ℝ)
    (hη : M.Gen η) (kd ts th : ℕ) (hkd : finrank K W = kd) (h0 : 0 < kd)
    (hts : ∀ τ, (M.T τ).toLeft.card = ts) (hth : ∀ τ, (M.T τ).toRight.card = th) (x : ℕ) :
    ∃ δ, ∀ r v, bnd (Fintype.card Sd) (Fintype.card Hd) kd ts th x * (1 - η) ≤ M.win δ r v := by
  classical
  set m := Fintype.card Sd with hm
  set nh := Fintype.card Hd with hnh
  set u := min (m - ts) th with hu
  set a := min nh (kd - 1 + x + th - u) with ha
  by_cases hx : x ≤ m
  swap
  · refine ⟨0, fun r v => ?_⟩
    have : bnd m nh kd ts th x = 0 := by
      unfold bnd; rw [Nat.choose_eq_zero_of_lt (n := m) (by omega)]; simp
    rw [this, zero_mul]
    apply sum_nonneg; intro o _; apply sum_nonneg; intro t _
    split_ifs; exacts [mul_nonneg (M.q0 o) (M.p0 t), le_rfl]
  have hH : ∀ τ, ∃ H' ⊆ (M.T τ).toLeftᶜ, H'.card = u ∧ Priv π ℓ (H'ᶜ.disjSum (M.T τ).toRight) := by
    intro τ
    have := rank_carry π ℓ hs (M.T τ).toRight (m - ts) (M.T τ).toLeftᶜ (by rw [card_compl, hts])
      (by rw [compl_compl, toLeft_disjSum_toRight]; exact M.priv τ)
    rwa [hth] at this
  choose H hH1 hH2 hH3 using hH
  have hsub : ∀ τ (X : Finset Sd) (Y : Finset Hd),
      (H τ)ᶜ.disjSum (M.T τ).toRight ⊆ Xᶜ.disjSum Y ↔ X ⊆ H τ ∧ (M.T τ).toRight ⊆ Y := by
    intro τ X Y
    rw [disjSum_subset, toLeft_disjSum, toRight_disjSum, compl_subset_compl]
  obtain ⟨δ, h1, h2⟩ := private_del_exists π ℓ (by omega)
    (powersetCard x (univ : Finset Sd) ×ˢ powersetCard a (univ : Finset Hd))
    (by
      apply Nonempty.product <;> rw [powersetCard_nonempty, card_univ]
      exacts [hx, min_le_left _ _])
    (fun i => i.1ᶜ.disjSum i.2) M.p M.p0 M.p1 M.T (fun τ => (H τ)ᶜ.disjSum (M.T τ).toRight)
    (by
      intro τ
      rw [subset_disjSum]
      exact ⟨subset_compl_comm.1 (hH1 τ), subset_rfl⟩) hH3
    (by
      intro i hi τ hs
      obtain ⟨hX, hY⟩ := mem_product.1 hi
      have hX := (mem_powersetCard.1 hX).2
      have hY := (mem_powersetCard.1 hY).2
      obtain ⟨s1, s2⟩ := (hsub τ _ _).1 hs
      have s1 := card_le_card s1
      have s2 := card_le_card s2
      rw [card_sdiff_of_subset hs, card_disjSum, card_disjSum, card_compl, card_compl, hX, hY, hH2, hth]
      rw [hX, hH2] at s1; rw [hY, hth] at s2
      omega)
    (bnd m nh kd ts th x)
    (by
      intro τ
      have e : (powersetCard x (univ : Finset Sd) ×ˢ powersetCard a (univ : Finset Hd)).filter
          (fun i => (H τ)ᶜ.disjSum (M.T τ).toRight ⊆ i.1ᶜ.disjSum i.2) =
          powersetCard x (H τ) ×ˢ (powersetCard a (univ : Finset Hd)).filter ((M.T τ).toRight ⊆ ·) := by
        ext ⟨X, Y⟩
        simp only [mem_filter, mem_product, mem_powersetCard, hsub, subset_univ, true_and]
        tauto
      have c := sup_count (M.T τ).toRight a (min_le_left _ _)
      rw [hth] at c
      have e2 : bnd m nh kd ts th x * ((powersetCard x (univ : Finset Sd) ×ˢ powersetCard a (univ : Finset Hd)).card : ℝ)
          = u.choose x * (((a.choose th : ℝ) / nh.choose th) * (powersetCard a (univ : Finset Hd)).card) := by
        have : (m.choose x : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hx).ne'
        rw [card_product, card_powersetCard, card_univ]
        unfold bnd
        rw [← hu, ← ha, ← hm]
        push_cast
        field_simp
      rw [e2]
      refine le_trans (mul_le_mul_of_nonneg_left c (by positivity)) (le_of_eq ?_)
      rw [← hH2 τ, ← card_powersetCard, ← Nat.cast_mul, ← card_product, ← e])
  exact ⟨δ, win_ge M η hη δ h1 _ (by unfold bnd; positivity) h2⟩

/-! Converse: uniform strata, MDS (Reed-Solomon) rows -/
theorem choose_swap (m x ts : ℕ) : m.choose x * (m - x).choose ts = m.choose ts * (m - ts).choose x := by
  have h1 := Nat.choose_mul (n := m) (k := x + ts) (s := x) (by omega)
  have h2 := Nat.choose_mul (n := m) (k := x + ts) (s := ts) (by omega)
  rw [Nat.add_sub_cancel_left] at h1
  rw [Nat.add_sub_cancel] at h2
  rw [← h1, ← h2, Nat.choose_symm_add]

/-- the strata coin space -/
def strata (Sd Hd : Type*) [Fintype Sd] [Fintype Hd] (ts th : ℕ) : Finset (Finset Sd × Finset Hd) :=
  powersetCard ts univ ×ˢ powersetCard th univ

theorem strata_upper (A : Finset (Sd ⊕ Hd)) (k ts th : ℕ) (hA : A.card < k)
    (hts : ts ≤ Fintype.card Sd) (hth : th ≤ Fintype.card Hd) :
    ∃ x ≤ Fintype.card Sd, (((strata Sd Hd ts th).filter (fun T => T.1.disjSum T.2 ⊆ A)).card : ℝ)
        / (strata Sd Hd ts th).card ≤
      (((Fintype.card Sd - ts).choose x : ℝ) * (min (Fintype.card Hd) (k - 1 + x - Fintype.card Sd)).choose th) /
        ((Fintype.card Sd).choose x * (Fintype.card Hd).choose th) := by
  set m := Fintype.card Sd with hm
  set nh := Fintype.card Hd with hnh
  have hl : A.toLeft.card ≤ m := card_le_univ _
  have hr : A.toRight.card ≤ nh := card_le_univ _
  have hlr := card_toLeft_add_card_toRight (u := A)
  refine ⟨m - A.toLeft.card, by omega, ?_⟩
  set x := m - A.toLeft.card with hx
  have e : (strata Sd Hd ts th).filter (fun T => T.1.disjSum T.2 ⊆ A) =
      powersetCard ts A.toLeft ×ˢ powersetCard th A.toRight := by
    ext ⟨X, Y⟩
    simp only [strata, mem_filter, mem_product, mem_powersetCard, disjSum_subset, subset_univ, true_and]
    tauto
  rw [e, strata, card_product, card_product, card_powersetCard, card_powersetCard, card_powersetCard,
    card_powersetCard, card_univ, card_univ, ← hm, ← hnh, show A.toLeft.card = m - x by omega]
  have p1 : (0:ℝ) < m.choose ts := by exact_mod_cast Nat.choose_pos hts
  have p2 : (0:ℝ) < m.choose x := by exact_mod_cast Nat.choose_pos (by omega)
  have p3 : (0:ℝ) < nh.choose th := by exact_mod_cast Nat.choose_pos hth
  have s : (m.choose x * (m - x).choose ts : ℝ) = m.choose ts * (m - ts).choose x := by
    exact_mod_cast choose_swap m x ts
  have b : (A.toRight.card.choose th : ℝ) ≤ (min nh (k - 1 + x - m)).choose th := by
    exact_mod_cast Nat.choose_le_choose _ (by omega)
  push_cast
  rw [← div_mul_div_comm, ← div_mul_div_comm]
  have : (((m - x).choose ts : ℝ)) / m.choose ts = ((m - ts).choose x : ℝ) / m.choose x := by
    rw [div_eq_div_iff p1.ne' p2.ne']; linarith
  rw [this]
  gcongr

open Polynomial in
theorem zeros_lt [Fintype L] [DecidableEq K] (pt : L → K) (hpt : Function.Injective pt) (f : K[X]) (hf : f ≠ 0)
    (k : ℕ) (hd : f.degree < k) : (univ.filter (fun l => f.eval (pt l) = 0)).card < k := by
  by_contra h
  apply hf
  refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (v := pt) (univ.filter (fun l => f.eval (pt l) = 0))
    hpt.injOn (hd.trans_le (by exact_mod_cast not_lt.1 h)) (fun i hi => (mem_filter.1 hi).2)

open Polynomial in
/-- T-error of a degree<k row: two distinct rows agree on T with probability <= the strata bound. -/
theorem rs_upper [DecidableEq K] (pt : Sd ⊕ Hd → K) (hpt : Function.Injective pt) (f g : K[X]) (hfg : f ≠ g)
    (k ts th : ℕ) (hf : f.degree < k) (hg : g.degree < k)
    (hts : ts ≤ Fintype.card Sd) (hth : th ≤ Fintype.card Hd) :
    ∃ x ≤ Fintype.card Sd, (((strata Sd Hd ts th).filter
        (fun T => ∀ l ∈ T.1.disjSum T.2, f.eval (pt l) = g.eval (pt l))).card : ℝ) / (strata Sd Hd ts th).card ≤
      (((Fintype.card Sd - ts).choose x : ℝ) * (min (Fintype.card Hd) (k - 1 + x - Fintype.card Sd)).choose th) /
        ((Fintype.card Sd).choose x * (Fintype.card Hd).choose th) := by
  have := strata_upper _ k ts th (zeros_lt pt hpt (f - g) (sub_ne_zero.2 hfg) k
    ((degree_sub_le _ _).trans_lt (max_lt hf hg))) hts hth
  convert this using 7 with x T
  simp [subset_iff, sub_eq_zero]

open Polynomial in
/-- attainment: k = kd+ts+th, ts+th >= m: the T-error is at most max_x bnd. -/
theorem attain [DecidableEq K] (pt : Sd ⊕ Hd → K) (hpt : Function.Injective pt) (f g : K[X]) (hfg : f ≠ g)
    (kd ts th : ℕ) (h0 : 0 < kd) (hf : f.degree < (ts + th + kd : ℕ)) (hg : g.degree < (ts + th + kd : ℕ))
    (hts : ts ≤ Fintype.card Sd) (hth : th ≤ Fintype.card Hd) (hm : Fintype.card Sd ≤ ts + th) :
    ∃ x ≤ Fintype.card Sd, (((strata Sd Hd ts th).filter
        (fun T => ∀ l ∈ T.1.disjSum T.2, f.eval (pt l) = g.eval (pt l))).card : ℝ) / (strata Sd Hd ts th).card ≤
      bnd (Fintype.card Sd) (Fintype.card Hd) kd ts th x := by
  obtain ⟨x, hx, h⟩ := rs_upper pt hpt f g hfg _ ts th hf hg hts hth
  refine ⟨x, hx, ?_⟩
  unfold bnd
  rw [min_eq_left (show Fintype.card Sd - ts ≤ th by omega),
    show kd - 1 + x + th - (Fintype.card Sd - ts) = ts + th + kd - 1 + x - Fintype.card Sd by omega]
  exact h

/-- seeded_last_count, error at T (g=0): k=m+kd, ts+th=m-1, any set of < k positions. -/
theorem seeded_last_count (A : Finset (Sd ⊕ Hd)) (kd ts th : ℕ) (h0 : 0 < kd) (hA : A.card < Fintype.card Sd + kd)
    (ht : ts + th + 1 = Fintype.card Sd) (hth : th ≤ Fintype.card Hd) :
    ∃ x ≤ Fintype.card Sd, (((strata Sd Hd ts th).filter (fun T => T.1.disjSum T.2 ⊆ A)).card : ℝ)
        / (strata Sd Hd ts th).card ≤
      (((th + 1).choose x : ℝ) * (min (Fintype.card Hd) (kd - 1 + x)).choose th) /
        ((Fintype.card Sd).choose x * (Fintype.card Hd).choose th) := by
  obtain ⟨x, hx, h⟩ := strata_upper A _ ts th hA (by omega) hth
  refine ⟨x, hx, h.trans ?_⟩
  rw [show Fintype.card Sd - ts = th + 1 by omega]
  have b : ((min (Fintype.card Hd) (Fintype.card Sd + kd - 1 + x - Fintype.card Sd)).choose th : ℝ)
      ≤ (min (Fintype.card Hd) (kd - 1 + x)).choose th := by exact_mod_cast Nat.choose_le_choose _ (by omega)
  gcongr

section RS
open Polynomial
/-- data = the top kd coefficients of a polynomial of degree < t+kd -/
noncomputable def rsπ (K : Type*) [Field K] (t kd : ℕ) : degreeLT K (t + kd) →ₗ[K] (Fin kd → K) :=
  LinearMap.pi (fun j => lcoeff K (t + j) ∘ₗ Submodule.subtype _)
noncomputable def rsℓ (t kd : ℕ) (pt : L → K) (l : L) : degreeLT K (t + kd) →ₗ[K] K :=
  leval (pt l) ∘ₗ Submodule.subtype _

theorem rs_low (t kd : ℕ) (pt : L → K) (hpt : Function.Injective pt) (T : Finset L) (hT : T.card ≤ t) (y : L → K) :
    ∃ e, rsπ K t kd e = 0 ∧ ∀ l ∈ T, rsℓ t kd pt l e = y l := by
  have hd : (Lagrange.interpolate T pt y).degree < t :=
    (Lagrange.degree_interpolate_lt _ hpt.injOn).trans_le (by exact_mod_cast hT)
  refine ⟨⟨Lagrange.interpolate T pt y, mem_degreeLT.2 (hd.trans_le (by exact_mod_cast Nat.le_add_right _ _))⟩, ?_, ?_⟩
  · ext j
    exact coeff_eq_zero_of_degree_lt (hd.trans_le (by exact_mod_cast Nat.le_add_right _ _))
  · intro l hl
    have := Lagrange.eval_interpolate_at_node y hpt.injOn hl
    simpa [rsℓ, -Lagrange.interpolate_apply] using this

theorem rs_priv (t kd : ℕ) (pt : L → K) (hpt : Function.Injective pt) (T : Finset L) (hT : T.card ≤ t) :
    Priv (rsπ K t kd) (rsℓ t kd pt) T := by
  intro w
  let g : degreeLT K (t + kd) := (degreeLTEquiv K (t + kd)).symm (Fin.append 0 w)
  have hg : rsπ K t kd g = w := by
    ext j
    have := congrFun ((degreeLTEquiv K (t + kd)).apply_symm_apply (Fin.append 0 w)) (Fin.natAdd t j)
    rw [Fin.append_right] at this
    exact this
  obtain ⟨e, h1, h2⟩ := rs_low t kd pt hpt T hT (fun l => rsℓ t kd pt l g)
  exact ⟨g - e, by simp [hg, h1], fun l hl => by simp [h2 l hl]⟩

theorem rs_seeded (t kd : ℕ) (pt : Sd ⊕ Hd → K) (hpt : Function.Injective pt) (hm : Fintype.card Sd ≤ t) :
    Seeded (rsπ K t kd) (rsℓ t kd pt) := by
  intro i
  obtain ⟨e, h1, h2⟩ := rs_low t kd pt hpt ((univ : Finset Sd).disjSum ∅) (by simpa using hm)
    (fun l => if l = .inl i then 1 else 0)
  exact ⟨e, h1, fun i' => by simpa using h2 (.inl i') (by simp)⟩
end RS

/-- least leaf counts for 128 bits under claim_forgery_any (eta=0): 132/165/236/310 at kd=1/8/32/64 -/
def Ok (kd n : ℕ) : Prop := ∃ t ≤ n, 2 ^ 128 * (min n (t + kd - 1)).choose t ≤ n.choose t
theorem least_aux (kd n : ℕ)
    (h : ∀ t ≤ n, n.descFactorial t < 2 ^ 128 * (t + kd - 1).descFactorial t) : ∀ n' ≤ n, ¬ Ok kd n' := by
  rintro n' hn ⟨t, ht, hc⟩
  rcases le_total n' (t + kd - 1) with h1 | h1
  · rw [min_eq_left h1] at hc
    have := Nat.choose_pos ht
    omega
  · rw [min_eq_right h1] at hc
    have h2 := h t (ht.trans hn)
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose, mul_left_comm] at h2
    have h3 := Nat.lt_of_mul_lt_mul_left h2
    have := Nat.choose_le_choose t hn
    omega
theorem least_n : (∀ n ≤ 131, ¬ Ok 1 n) ∧ (∀ n ≤ 164, ¬ Ok 8 n) ∧ (∀ n ≤ 235, ¬ Ok 32 n) ∧ (∀ n ≤ 309, ¬ Ok 64 n)
    ∧ Ok 1 132 ∧ Ok 8 165 ∧ Ok 32 236 ∧ Ok 64 310 := by
  refine ⟨least_aux _ _ (by decide +kernel), least_aux _ _ (by decide +kernel),
    least_aux _ _ (by decide +kernel), least_aux _ _ (by decide +kernel), ?_, ?_, ?_, ?_⟩ <;>
  · unfold Ok
    simp only [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel

/-! Non-vacuity: a concrete LeafScheme instance with Gen(1/|K|) -/
section Inst
variable [Fintype K] [DecidableEq K]
/-- uniform weights om(w)=<o,w>, T = any private family under any law, the message is the row itself -/
noncomputable def inst {kd : ℕ} (π : R →ₗ[K] (Fin kd → K)) (ℓ : L → R →ₗ[K] K) (p : Ω → ℝ) (p0 : ∀ t, 0 ≤ p t)
    (p1 : ∑ t, p t = 1) (T : Ω → Finset L) (hT : ∀ t, Priv π ℓ (T t)) : LeafScheme π ℓ (Fin kd → K) Ω R where
  q _ := 1 / Fintype.card (Fin kd → K)
  p := p
  q0 _ := by positivity
  q1 := by
    have : (Fintype.card (Fin kd → K) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [sum_const, card_univ, nsmul_eq_mul]; field_simp
  p0 := p0
  p1 := p1
  om o := dotProductEquiv K (Fin kd) o
  T := T
  priv := hT
  msg _ r := r
  V o t v a y := dotProductEquiv K (Fin kd) o (π y) = v ∧ ∀ l ∈ T t, a l = ℓ l y
  loc := fun _ _ _ _ _ _ h h2 => ⟨h2.1, fun l hl => (h l hl).symm.trans (h2.2 l hl)⟩
  complete := fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩

theorem inst_gen {kd : ℕ} (π : R →ₗ[K] (Fin kd → K)) (ℓ : L → R →ₗ[K] K) (p : Ω → ℝ) (p0 : ∀ t, 0 ≤ p t)
    (p1 : ∑ t, p t = 1) (T : Ω → Finset L) (hT : ∀ t, Priv π ℓ (T t)) :
    (inst π ℓ p p0 p1 T hT).Gen (1 / Fintype.card K) := by
  classical
  intro U hU
  let U' : Submodule K (Fin kd → K) := U.comap (dotProductEquiv K (Fin kd)).toLinearMap
  have hU' : U' ≠ ⊤ := by
    intro h; apply hU
    rw [eq_top_iff]; intro φ _
    have : (dotProductEquiv K (Fin kd)).symm φ ∈ U' := h ▸ Submodule.mem_top
    simpa [U'] using this
  have h1 : finrank K U' < kd := by simpa using Submodule.finrank_lt hU'
  have h2 : Fintype.card U' = Fintype.card K ^ finrank K U' := Module.card_eq_pow_finrank
  have h3 : (univ.filter (fun o : Fin kd → K => dotProductEquiv K (Fin kd) o ∈ U)).card = Fintype.card U' := by
    rw [Fintype.card_subtype]; congr
  have h4 : Fintype.card U' * Fintype.card K ≤ Fintype.card (Fin kd → K) := by
    rw [h2, ← pow_succ, Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_right Fintype.card_pos h1
  have a : (0:ℝ) < Fintype.card (Fin kd → K) := by exact_mod_cast Fintype.card_pos
  have b : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  rw [← sum_filter]
  change ∑ _o ∈ univ.filter (fun o : Fin kd → K => dotProductEquiv K (Fin kd) o ∈ U), (1 / (Fintype.card (Fin kd → K) : ℝ)) ≤ _
  rw [sum_const, h3, nsmul_eq_mul, mul_one_div, div_le_div_iff₀ a b, one_mul]
  exact_mod_cast h4

/-- Reed-Solomon rows of degree < t+kd with the data on top, and a uniform set of t leaves -/
noncomputable def rsInst [Fintype L] (t kd : ℕ) (pt : L → K) (hpt : Function.Injective pt) (ht : t ≤ Fintype.card L) :
    LeafScheme (rsπ K t kd) (rsℓ t kd pt) (Fin kd → K) (powersetCard t (univ : Finset L)) (Polynomial.degreeLT K (t + kd)) :=
  inst _ _ (fun _ => 1 / (Fintype.card L).choose t) (fun _ => by positivity)
    (by
      have : ((Fintype.card L).choose t : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos ht).ne'
      simp [this]) (fun τ => τ.1) (fun τ => rs_priv t kd pt hpt _ (mem_powersetCard.1 τ.2).2.le)

open Classical in
/-- The hypotheses of claim_forgery_any hold for rsInst with eta = 1/|K|, and there no false claim passes with more than the bound
at eta = 0, whatever message y the prover sends; the last part is the case of the prover in win. -/
theorem rs_tight [Fintype L] (t kd : ℕ) (pt : L → K) (hpt : Function.Injective pt) (ht : t ≤ Fintype.card L) :
    (rsInst t kd pt hpt ht).Gen (1 / Fintype.card K) ∧ (∀ τ, ((rsInst t kd pt hpt ht).T τ).card = t) ∧
    ∀ r v, (∀ o, v o ≠ (rsInst t kd pt hpt ht).om o (rsπ K t kd (r o))) →
      (∀ y : (Fin kd → K) → Polynomial.degreeLT K (t + kd),
        (∑ o, ∑ τ, if (rsInst t kd pt hpt ht).V o τ (v o) (fun l => rsℓ t kd pt l (r o)) (y o)
          then (rsInst t kd pt hpt ht).q o * (rsInst t kd pt hpt ht).p τ else 0)
          ≤ ((t + kd - 1).choose t : ℝ) / (Fintype.card L).choose t) ∧
      ∀ δ, (rsInst t kd pt hpt ht).win δ r v ≤ ((t + kd - 1).choose t : ℝ) / (Fintype.card L).choose t := by
  refine ⟨inst_gen _ _ _ _ _ _ _, fun τ => (mem_powersetCard.1 τ.2).2, fun r v hv => ?_⟩
  set M := rsInst t kd pt hpt ht
  have key : ∀ o (y : Polynomial.degreeLT K (t + kd)),
      (∑ τ, if M.V o τ (v o) (fun l => rsℓ t kd pt l (r o)) y then M.q o * M.p τ else 0)
        ≤ M.q o * (((t + kd - 1).choose t : ℝ) / (Fintype.card L).choose t) := by
    intro o y
    have q0 := M.q0 o
    by_cases hy : y = r o
    · rw [sum_eq_zero fun τ _ => if_neg fun h => hv o (by rw [← hy]; exact h.1.symm)]
      positivity
    · have hz := zeros_lt pt hpt (r o - y).1 (fun h => hy (sub_eq_zero.1 (Subtype.ext h)).symm) _
        (Polynomial.mem_degreeLT.1 (r o - y).2)
      have hc : (univ.filter fun τ : powersetCard t (univ : Finset L) =>
          M.V o τ (v o) (fun l => rsℓ t kd pt l (r o)) y).card ≤ (t + kd - 1).choose t := by
        refine le_trans ?_ (Nat.choose_le_choose t (Nat.le_sub_one_of_lt hz))
        rw [← card_powersetCard]
        refine card_le_card_of_injOn (fun τ => τ.1) (fun τ hτ => ?_) Subtype.val_injective.injOn
        have h := (mem_filter.1 (mem_coe.1 hτ)).2.2
        refine mem_coe.2 (mem_powersetCard.2 ⟨fun l hl => mem_filter.2 ⟨mem_univ _, ?_⟩, (mem_powersetCard.1 τ.2).2⟩)
        simpa [rsℓ, sub_eq_zero] using h l hl
      rw [← sum_filter]
      change ∑ _τ ∈ _, M.q o * (1 / ((Fintype.card L).choose t : ℝ)) ≤ _
      rw [sum_const, nsmul_eq_mul, mul_left_comm, mul_one_div]
      gcongr
  refine ⟨fun y => ?_, fun δ => ?_⟩ <;>
  · refine (sum_le_sum fun o _ => key o _).trans ?_
    rw [← sum_mul, M.q1, one_mul]

/-- The hypotheses of claim_forgery hold for Reed-Solomon rows of degree < n+kd and uniform strata, if n ≥ m and n ≥ ts+th. -/
theorem rs_strata (n kd ts th : ℕ) (pt : Sd ⊕ Hd → K) (hpt : Function.Injective pt) (hm : Fintype.card Sd ≤ n)
    (hn : ts + th ≤ n) (hts : ts ≤ Fintype.card Sd) (hth : th ≤ Fintype.card Hd) :
    Seeded (rsπ K n kd) (rsℓ n kd pt) ∧
    ∃ M : LeafScheme (rsπ K n kd) (rsℓ n kd pt) (Fin kd → K) (strata Sd Hd ts th) (Polynomial.degreeLT K (n + kd)),
      M.Gen (1 / Fintype.card K) ∧ (∀ τ, (M.T τ).toLeft.card = ts) ∧ ∀ τ, (M.T τ).toRight.card = th := by
  have c : ∀ τ : strata Sd Hd ts th, τ.1.1.card = ts ∧ τ.1.2.card = th := fun τ =>
    ⟨(mem_powersetCard.1 (mem_product.1 τ.2).1).2, (mem_powersetCard.1 (mem_product.1 τ.2).2).2⟩
  have z : ((strata Sd Hd ts th).card : ℝ) ≠ 0 := by
    rw [strata, card_product, card_powersetCard, card_powersetCard]
    exact_mod_cast (Nat.mul_pos (Nat.choose_pos hts) (Nat.choose_pos hth)).ne'
  exact ⟨rs_seeded n kd pt hpt hm, inst _ _ (fun _ => 1 / (strata Sd Hd ts th).card) (fun _ => by positivity)
    (by simp [z]) (fun τ => τ.1.1.disjSum τ.1.2)
    (fun τ => rs_priv n kd pt hpt _ (by rw [card_disjSum, (c τ).1, (c τ).2]; exact hn)),
    inst_gen _ _ _ _ _ _ _, fun τ => by simp [inst, (c τ).1], fun τ => by simp [inst, (c τ).2]⟩
end Inst

/-! Error at R -/
section Test
variable [Fintype K] [DecidableEq K]
/-- Toeplitz fold (columns indexed so that entry (i,j) is c(i+j)): s -> R_c s, linear in c -/
def toep (h N : ℕ) (s : Fin N → K) : (Fin (h + N - 1) → K) →ₗ[K] (Fin h → K) where
  toFun c i := ∑ j : Fin N, c ⟨i + j, by omega⟩ * s j
  map_add' a b := by ext i; simp [add_mul, sum_add_distrib]
  map_smul' a b := by ext i; simp [mul_sum, mul_assoc]

theorem toep_onto (h N : ℕ) (s : Fin N → K) (hs : s ≠ 0) : Function.Surjective (toep h N s) := by
  classical
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  obtain ⟨a, rfl⟩ := (dotProductEquiv K (Fin h)).surjective φ
  have ha : a ≠ 0 := by rintro rfl; simp at hφ0
  obtain ⟨i0, hi0, mi⟩ := exists_min_image (univ.filter (fun i => a i ≠ 0)) id
    (by obtain ⟨i, hi⟩ := Function.ne_iff.1 ha; exact ⟨i, by simpa using hi⟩)
  obtain ⟨j0, hj0, mj⟩ := exists_min_image (univ.filter (fun i => s i ≠ 0)) id
    (by obtain ⟨i, hi⟩ := Function.ne_iff.1 hs; exact ⟨i, by simpa using hi⟩)
  simp only [mem_filter, mem_univ, true_and, id] at hi0 hj0 mi mj
  have := hφ ⟨fun n => if n.1 = i0.1 + j0.1 then 1 else 0, rfl⟩
  simp only [LinearMap.mem_ker, dotProductEquiv_apply_apply, dotProduct, toep, LinearMap.coe_mk, AddHom.coe_mk] at this
  rw [sum_eq_single i0, sum_eq_single j0] at this
  · simp [hi0, hj0] at this
  · intro j _ hj; have : j.1 ≠ j0.1 := fun e => hj (Fin.ext e); simp [this]
  · simp
  · intro i _ hi
    by_cases h0 : a i = 0
    · simp [h0]
    · have h1 : i0.1 ≤ i.1 := mi i h0
      have h2 : i.1 ≠ i0.1 := fun e => hi (Fin.ext e)
      rw [sum_eq_zero, mul_zero]
      intro j _
      by_cases h3 : s j = 0
      · simp [h3]
      · have : j0.1 ≤ j.1 := mj j h3
        rw [if_neg (by omega), zero_mul]
  · simp

theorem fibre_count {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B] [DecidableEq B]
    (f : A →+ B) (hf : Function.Surjective f) (y : B) :
    (univ.filter (fun a => f a = y)).card * Fintype.card B = Fintype.card A := by
  have h : ∀ z, (univ.filter (fun a => f a = z)).card = (univ.filter (fun a => f a = y)).card :=
    fun z => AddMonoidHom.card_fiber_eq_of_mem_range f (hf z) (hf y)
  rw [← card_univ (α := A), card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) (by simp)]
  simp [h, mul_comm]

/-- a nonzero syndrome vector (s0 on the h mask rows, s on the others) survives [I|R] w.p. <= |F|^-h -/
theorem survive (h N : ℕ) (s0 : Fin h → K) (s : Fin N → K) (hs : s0 ≠ 0 ∨ s ≠ 0) :
    (univ.filter (fun c => s0 + toep h N s c = 0)).card * Fintype.card K ^ h ≤ Fintype.card (Fin (h + N - 1) → K) := by
  by_cases h0 : s = 0
  · have h1 : s0 ≠ 0 := hs.resolve_right (by simp [h0])
    have : (univ.filter (fun c => s0 + toep h N s c = 0)) = ∅ := by
      rw [filter_eq_empty_iff]; intro c _
      have : toep h N s c = 0 := by ext i; simp [toep, h0]
      simpa [this] using h1
    simp [this]
  · have := fibre_count (toep h N s).toAddMonoidHom (toep_onto h N s h0) (-s0)
    rw [Fintype.card_fun (α := Fin h), Fintype.card_fin] at this
    rw [← this]
    apply le_of_eq; congr 2; ext c
    simp [eq_neg_iff_add_eq_zero, add_comm]

open Polynomial
/-- word y agrees on E with a polynomial of degree < k -/
def Fits (pt : L → K) (k : ℕ) (E : Finset L) (y : L → K) : Prop :=
  ∃ f : K[X], f.degree < k ∧ ∀ l ∈ E, f.eval (pt l) = y l

theorem fits_iff (pt : L → K) (hpt : Function.Injective pt) (k : ℕ) (E : Finset L) (hE : E.card = k + 1) (y : L → K) :
    Fits pt k E y ↔ (Lagrange.interpolate E pt y).coeff k = 0 := by
  have hd : (Lagrange.interpolate E pt y).degree < (k + 1 : ℕ) := hE ▸ Lagrange.degree_interpolate_lt _ hpt.injOn
  constructor
  · rintro ⟨f, h1, h2⟩
    rw [← Lagrange.eq_interpolate_of_eval_eq y hpt.injOn
      (h1.trans_le (by rw [hE]; exact_mod_cast Nat.le_succ k)) h2]
    exact coeff_eq_zero_of_degree_lt h1
  · intro h
    refine ⟨_, ?_, fun l hl => Lagrange.eval_interpolate_at_node y hpt.injOn hl⟩
    rw [degree_lt_iff_coeff_zero] at hd ⊢
    intro n hn
    rcases hn.eq_or_lt with rfl | hn
    exacts [h, hd n hn]

theorem fits_mono {pt : L → K} {k : ℕ} {E A : Finset L} {y : L → K} (h : Fits pt k A y) (hE : E ⊆ A) : Fits pt k E y := by
  obtain ⟨f, h1, h2⟩ := h; exact ⟨f, h1, fun l hl => h2 l (hE hl)⟩

theorem fits_of_subsets (pt : L → K) (hpt : Function.Injective pt) (k : ℕ) (A : Finset L) (y : L → K)
    (h : ∀ E ⊆ A, E.card = k + 1 → Fits pt k E y) : Fits pt k A y := by
  by_cases hA : A.card ≤ k
  · exact ⟨_, (Lagrange.degree_interpolate_lt y hpt.injOn).trans_le (by exact_mod_cast hA),
      fun l hl => Lagrange.eval_interpolate_at_node y hpt.injOn hl⟩
  · obtain ⟨B, hB, hc⟩ := exists_subset_card_eq (s := A) (n := k) (by omega)
    refine ⟨Lagrange.interpolate B pt y, hc ▸ Lagrange.degree_interpolate_lt y hpt.injOn, fun l hl => ?_⟩
    by_cases hl' : l ∈ B
    · exact Lagrange.eval_interpolate_at_node y hpt.injOn hl'
    · obtain ⟨f, h1, h2⟩ := h (insert l B) (insert_subset hl hB) (by rw [card_insert_of_notMem hl', hc])
      rw [← Lagrange.eq_interpolate_of_eval_eq y hpt.injOn (hc ▸ h1) (fun i hi => h2 i (mem_insert_of_mem hi))]
      exact h2 l (mem_insert_self _ _)

open Classical in
/-- fold_test_count: columns (mask rows M, other rows D) fixed first. Except with probability C(n,k+1)|F|^-h over
the Toeplitz coin, on EVERY set A where all folded rows fit degree<k, every committed row fits degree<k. -/
theorem fold_test_count [Fintype L] (pt : L → K) (hpt : Function.Injective pt) (k h N : ℕ) (M : Fin h → L → K) (D : Fin N → L → K) :
    (univ.filter (fun c : Fin (h + N - 1) → K => ∃ A : Finset L,
        (∀ i, Fits pt k A (fun l => M i l + toep h N (fun j => D j l) c i)) ∧
        ¬ ((∀ i, Fits pt k A (M i)) ∧ ∀ j, Fits pt k A (D j)))).card * Fintype.card K ^ h
      ≤ (Fintype.card L).choose (k + 1) * Fintype.card (Fin (h + N - 1) → K) := by
  let syn : Finset L → (L → K) →ₗ[K] K := fun E => lcoeff K k ∘ₗ Lagrange.interpolate E pt
  let bad : Finset L → Finset (Fin (h + N - 1) → K) := fun E =>
    univ.filter (fun c => ((fun i => syn E (M i)) ≠ 0 ∨ (fun j => syn E (D j)) ≠ 0) ∧
      (fun i => syn E (M i)) + toep h N (fun j => syn E (D j)) c = 0)
  have hb : ∀ E, (bad E).card * Fintype.card K ^ h ≤ Fintype.card (Fin (h + N - 1) → K) := by
    intro E
    by_cases hs : ((fun i => syn E (M i)) ≠ 0 ∨ (fun j => syn E (D j)) ≠ 0)
    · refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (survive h N _ _ hs)
      intro c hc; simp only [bad, mem_filter] at hc ⊢; exact ⟨hc.1, hc.2.2⟩
    · have : bad E = ∅ := by
        simp only [bad]; rw [filter_eq_empty_iff]; intro c _ hc; exact hs hc.1
      simp [this]
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card (t := (powersetCard (k + 1) univ).biUnion bad) ?_)) ?_
  · intro c hc
    obtain ⟨A, h1, h2⟩ := (mem_filter.1 hc).2
    by_contra hn
    apply h2
    have key : ∀ E ⊆ A, E.card = k + 1 → (fun i => syn E (M i)) = 0 ∧ (fun j => syn E (D j)) = 0 := by
      intro E hE hc
      by_contra hh
      apply hn
      refine mem_biUnion.2 ⟨E, mem_powersetCard.2 ⟨subset_univ _, hc⟩, mem_filter.2 ⟨mem_univ _, by tauto, ?_⟩⟩
      ext i
      have h3 : syn E (fun l => M i l + toep h N (fun j => D j l) c i) = 0 :=
        (fits_iff pt hpt k E hc _).1 (fits_mono (h1 i) hE)
      have h4 : (fun l => M i l + toep h N (fun j => D j l) c i) = M i + ∑ j : Fin N, c ⟨i + j, by omega⟩ • D j := by
        ext l; simp [toep, Finset.sum_apply]
      rw [h4, map_add, map_sum] at h3
      simpa [toep] using h3
    exact ⟨fun i => fits_of_subsets pt hpt k A _ fun E hE hc => (fits_iff pt hpt k E hc _).2 (congrFun (key E hE hc).1 i),
      fun j => fits_of_subsets pt hpt k A _ fun E hE hc => (fits_iff pt hpt k E hc _).2 (congrFun (key E hE hc).2 j)⟩
  · refine le_trans (Nat.mul_le_mul_right _ card_biUnion_le) ?_
    rw [sum_mul]
    refine (sum_le_sum fun E _ => hb E).trans ?_
    simp
end Test

end LeafLowerBound
#print axioms LeafLowerBound.priv_iff
#print axioms LeafLowerBound.exists_del
#print axioms LeafLowerBound.rank_carry
#print axioms LeafLowerBound.private_del_exists
#print axioms LeafLowerBound.win_ge
#print axioms LeafLowerBound.claim_forgery
#print axioms LeafLowerBound.claim_forgery_any
#print axioms LeafLowerBound.strata_upper
#print axioms LeafLowerBound.rs_upper
#print axioms LeafLowerBound.attain
#print axioms LeafLowerBound.seeded_last_count
#print axioms LeafLowerBound.rs_priv
#print axioms LeafLowerBound.rs_seeded
#print axioms LeafLowerBound.least_n
#print axioms LeafLowerBound.inst_gen
#print axioms LeafLowerBound.rs_tight
#print axioms LeafLowerBound.rs_strata
#print axioms LeafLowerBound.toep_onto
#print axioms LeafLowerBound.survive
#print axioms LeafLowerBound.fold_test_count
