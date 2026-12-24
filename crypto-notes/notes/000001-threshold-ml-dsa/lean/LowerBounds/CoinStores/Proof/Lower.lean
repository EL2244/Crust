import LowerBounds.CoinStores.Proof.Rank

/-! # The lower bounds for squares and for finished coins -/

set_option linter.unusedSectionVars false

noncomputable section

namespace LowerBounds.CoinStores

open Finset LowerBounds.Entropy Module
open scoped Classical

theorem card_leaving {N g : ℕ} (C : Finset (Fin N)) :
    ((powersetCard g (univ : Finset (Fin N))).filter fun e => ¬ e ⊆ C).card + C.card.choose g = N.choose g := by
  have e := card_filter_add_card_filter_not (s := powersetCard g (univ : Finset (Fin N))) fun e => e ⊆ C
  have e' : (powersetCard g (univ : Finset (Fin N))).filter (fun e => e ⊆ C) = powersetCard g C := by
    ext e; simp [mem_powersetCard, and_comm]
  rw [e', card_powersetCard, card_powersetCard, card_univ, Fintype.card_fin] at e
  omega

namespace LinearStore

variable {F : Type} [Field F] [Fintype F] {N : ℕ} {Y : Fin N → Type} [∀ i, Fintype (Y i)] {T q : ℕ}
  {target : Finset (Fin N) → (∀ i, Y i) → F} (s : LinearStore F Y T q target)

theorem finrank_free_of_uniform {ν : (∀ i, Fin q → Y i) → ℝ} (hν : ∀ x, 0 < ν x) (x₀ : ∀ i, Fin q → Y i)
    {H : Finset (Fin N)} (h : s.SharesUniform ν H) : q * H.card ≤ finrank F (s.free H) + q := by
  obtain ⟨S, -, h⟩ := h
  let sh : ({k : s.Place // k.1 ∈ H} → F) →ₗ[F] (Fin q → H → F) :=
    LinearMap.pi fun l => LinearMap.pi fun i => ∑ c, s.form l (S l) i c • LinearMap.proj ⟨⟨i, c⟩, i.2⟩
  let tot : (Fin q → H → F) →ₗ[F] (Fin q → F) := LinearMap.pi fun l => ∑ i : H, LinearMap.proj i ∘ₗ LinearMap.proj l
  have hle : LinearMap.ker tot ≤ (s.free H).map sh := by
    intro z hz
    have hz' : ∀ l, ∑ i, z l i = 0 := fun l => by simpa [tot] using congrFun hz l
    let view := fun ω : s.Dealing =>
      (fun l (i : H) => s.share ω l (S l) i, ω.1, fun i : {i // i ∉ H} => s.residues ω i)
    have p := mass_pos (s.weight_pos hν) view (x₀, 0)
    have e := h (view (x₀, 0)).1 ((view (x₀, 0)).1 + z) (fun l => by simp only [Pi.add_apply, sum_add_distrib, hz', add_zero]) (view (x₀, 0)).2
    obtain ⟨ω, hω⟩ := exists_of_mass_ne_zero (e.symm.trans_ne p.ne')
    simp only [view, Prod.mk.injEq] at hω
    obtain ⟨x, r⟩ := ω
    obtain ⟨h1, rfl, h3⟩ := hω
    refine ⟨_, s.mem_free H r fun k hk => ?_, ?_⟩
    · simpa [residues] using congrFun (congrFun h3 ⟨k.1, hk⟩) k.2
    · funext l i
      have := congrFun (congrFun h1 l) i
      simp only [share, residues, Pi.add_apply, Matrix.mulVec_zero, Pi.zero_apply, zero_add, mul_add,
        sum_add_distrib] at this
      simp only [sh, onto, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        LinearMap.funLeft_apply, smul_eq_mul]
      linear_combination this
  have e := LinearMap.finrank_range_add_finrank_ker tot
  have h1 := Submodule.finrank_le (LinearMap.range tot)
  have h2 := (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le sh (s.free H))
  rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
  rw [Module.finrank_pi_fintype, sum_const, finrank_fintype_fun_eq_card, Fintype.card_coe, card_univ, Fintype.card_fin,
    smul_eq_mul] at e
  omega

end LinearStore

theorem atLeast_of_spans {F : Type} [Field F] [Fintype F] {N : ℕ} {Y : Fin N → Type} [∀ i, Fintype (Y i)] {T g : ℕ}
    {target : Finset (Fin N) → (∀ i, Y i) → F} (hg : 2 ≤ g) (hT : 1 ≤ T) (hN : T ≤ N) {a b : Finset (Fin N) → ∀ i, Y i}
    (hab : Spans T g target a b) : AtLeast F Y T g target := by
  intro q s ν hp hν hs H hH
  obtain ⟨x₀⟩ : Nonempty (∀ i, Fin q → Y i) := by
    by_contra hn
    have := hp.sum_one
    rw [not_nonempty_iff] at hn
    simp at this
  have hC : Hᶜ.card = T - 1 := by rw [card_compl, Fintype.card_fin, hH]; omega
  have hr := s.rank_bound hg hab x₀ H (s.shifts_of_private hν hs hC)
  have hc := card_leaving (g := g) Hᶜ
  rw [hC] at hc
  set n := ((powersetCard g (univ : Finset (Fin N))).filter fun e => ¬ e ⊆ Hᶜ).card
  have hm : (0 : ℚ) < N - T + 1 := by
    have : (T : ℚ) ≤ N := by exact_mod_cast hN
    linarith
  have hl : least N T g = n / (N - T + 1) := by
    unfold least
    rw [← hc]; push_cast; ring
  have hr' : (q * n + finrank F (s.free H) : ℚ) ≤ ∑ i ∈ H, (s.d i : ℚ) := by exact_mod_cast hr
  have h0 : (0 : ℚ) ≤ finrank F (s.free H) := Nat.cast_nonneg _
  rw [hl]
  refine ⟨?_, fun he ω ω' hx hres i hi => ?_, fun hpad => ?_⟩
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hm.le
  · rw [← mul_div_assoc, div_left_inj' hm.ne'] at he
    have hz : finrank F (s.free H) = 0 := by
      have : (finrank F (s.free H) : ℚ) = 0 := by linarith
      exact_mod_cast this
    have hmem := s.mem_free H (ω.2 - ω'.2) fun k hk => by
      have := congrFun (hres k.1 hk) k.2
      simp only [LinearStore.residues, hx, Pi.add_apply, add_left_inj] at this
      rw [Matrix.mulVec_sub, Pi.sub_apply]
      exact sub_eq_zero.2 this
    rw [Submodule.finrank_eq_zero.1 hz, Submodule.mem_bot] at hmem
    funext c
    have := congrFun hmem ⟨⟨i, c⟩, hi⟩
    simp only [LinearStore.onto, LinearMap.funLeft_apply, Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply] at this
    simp only [LinearStore.residues, hx, Pi.add_apply, sub_eq_zero.1 this]
  · have hf := s.finrank_free_of_uniform hν x₀ hpad
    rw [hH] at hf
    have hf' : (q * (N - T + 1) : ℚ) ≤ finrank F (s.free H) + q := by
      have : ((q * (N - T + 1) : ℕ) : ℚ) ≤ (finrank F (s.free H) + q : ℕ) := by exact_mod_cast hf
      push_cast [Nat.cast_sub hN] at this
      exact this
    rw [← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hm.le

theorem sum_pairs_insert {α M : Type} [DecidableEq α] [AddCommMonoid M] {B : Finset α} {i : α} (h : i ∉ B)
    (μ : Finset α → M) :
    ∑ e ∈ powersetCard 2 (insert i B), μ e = ∑ e ∈ powersetCard 2 B, μ e + ∑ k ∈ B, μ {i, k} := by
  rw [powersetCard_succ_insert h 1, sum_union, powersetCard_one, sum_image, sum_map]
  · rfl
  · intro x hx y hy e
    obtain ⟨x, hx', rfl⟩ := mem_map.1 hx
    obtain ⟨y, hy', rfl⟩ := mem_map.1 hy
    have : x ∈ insert i ({y} : Finset α) := e ▸ (by simp : x ∈ insert i ({x} : Finset α))
    rcases mem_insert.1 this with rfl | hxy
    · exact absurd hx' h
    · rw [mem_singleton.1 hxy]
  · refine disjoint_left.2 fun e he he' => ?_
    obtain ⟨y, -, rfl⟩ := mem_image.1 he'
    exact h ((mem_powersetCard.1 he).1 (mem_insert_self _ _))

/-- Weights on pairs that sum to zero inside each set of `T` parties vanish. -/
theorem pairs_vanish {F : Type} [Field F] {N T : ℕ} (hT : 2 ≤ T) (hN : T + 2 ≤ N) (h1 : ((T - 1 : ℕ) : F) ≠ 0)
    (h2 : (T.choose 2 : F) ≠ 0) (μ : Finset (Fin N) → F)
    (h : ∀ S : Finset (Fin N), S.card = T → ∑ e ∈ powersetCard 2 S, μ e = 0) : ∀ e, e.card = 2 → μ e = 0 := by
  have four : ∀ i i' j j' : Fin N, i ≠ i' → j ≠ j' → i ≠ j → i ≠ j' → i' ≠ j → i' ≠ j' →
      μ {i, j} - μ {i', j} = μ {i, j'} - μ {i', j'} := by
    intro i i' j j' _ _ _ _ _ _
    obtain ⟨B, hB, hc⟩ := exists_subset_card_eq (s := ({i, i', j, j'} : Finset (Fin N))ᶜ) (n := T - 2) (by
      have := card_le_four (a := i) (b := i') (c := j) (d := j')
      rw [card_compl, Fintype.card_fin]; omega)
    have out : ∀ k ∈ ({i, i', j, j'} : Finset (Fin N)), k ∉ B := fun k hk hB' => mem_compl.1 (hB hB') hk
    have two : ∀ u v : Fin N, u ≠ v → u ∉ B → v ∉ B →
        ∑ e ∈ powersetCard 2 B, μ e + ∑ k ∈ B, μ {v, k} + (μ {u, v} + ∑ k ∈ B, μ {u, k}) = 0 := by
      intro u v huv hu hv
      have hu' : u ∉ insert v B := by simp [huv, hu]
      rw [← h (insert u (insert v B)) (by rw [card_insert_of_notMem hu', card_insert_of_notMem hv, hc]; omega),
        sum_pairs_insert hu', sum_pairs_insert hv, sum_insert hv]
    linear_combination two i j ‹_› (out i (by simp)) (out j (by simp)) - two i' j ‹_› (out i' (by simp)) (out j (by simp))
      - two i j' ‹_› (out i (by simp)) (out j' (by simp)) + two i' j' ‹_› (out i' (by simp)) (out j' (by simp))
  have move : ∀ i i' j : Fin N, i ≠ j → i' ≠ j → μ {i, j} = μ {i', j} := by
    intro i i' j hij hij'
    by_cases hi : i = i'
    · rw [hi]
    obtain ⟨B, hB, hc⟩ := exists_subset_card_eq (s := ({i, i'} : Finset (Fin N))ᶜ) (n := T - 1) (by
      have := card_le_two (a := i) (b := i')
      rw [card_compl, Fintype.card_fin]; omega)
    have o1 : i ∉ B := fun hB' => mem_compl.1 (hB hB') (by simp)
    have o2 : i' ∉ B := fun hB' => mem_compl.1 (hB hB') (by simp)
    have e1 := h (insert i B) (by rw [card_insert_of_notMem o1, hc]; omega)
    have e2 := h (insert i' B) (by rw [card_insert_of_notMem o2, hc]; omega)
    rw [sum_pairs_insert o1] at e1
    rw [sum_pairs_insert o2] at e2
    have e3 : ∑ k ∈ B, (μ {i, k} - μ {i', k}) = ∑ _k ∈ B, (μ {i, j} - μ {i', j}) := sum_congr rfl fun k hk => by
      by_cases hkj : k = j
      · rw [hkj]
      · exact four i i' k j hi hkj (fun e => o1 (e ▸ hk)) hij (fun e => o2 (e ▸ hk)) hij'
    rw [sum_sub_distrib, sum_const, hc, nsmul_eq_mul] at e3
    have : ((T - 1 : ℕ) : F) * (μ {i, j} - μ {i', j}) = 0 := by linear_combination e1 - e2 - e3
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h1)
  have same : ∀ e e' : Finset (Fin N), e.card = 2 → e'.card = 2 → μ e = μ e' := by
    intro e e' he he'
    obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 he
    obtain ⟨k, l, hkl, rfl⟩ := card_eq_two.1 he'
    by_cases hjk : j = k
    · subst hjk
      rw [move i l j hij hkl.symm, pair_comm]
    · rw [move i k j hij (Ne.symm hjk), pair_comm k j, move j l k hjk hkl.symm, pair_comm]
  intro e he
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := T) (by simp; omega)
  have := h S hS
  rw [sum_congr rfl fun e' he' => same e' e (mem_powersetCard.1 he').2 he, sum_const, card_powersetCard, hS,
    nsmul_eq_mul] at this
  exact (mul_eq_zero.1 this).resolve_left h2

theorem mixed_square {F : Type} [Field F] {N : ℕ} (S e : Finset (Fin N)) (he : e.card = 2) :
    mixed e (fun _ => (1 : F)) (fun _ => 0) (square S) = if e ⊆ S then 2 else 0 := by
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 he
  have hi : i ∉ ({j} : Finset (Fin N)) := by simpa using hij
  have count : ∀ A : Finset (Fin N), ∑ k ∈ S, (if k ∈ A then (1 : F) else 0) = ∑ k ∈ A, if k ∈ S then 1 else 0 :=
    fun A => by rw [sum_ite_mem, sum_ite_mem, inter_comm]
  unfold mixed square
  simp only [count]
  rw [sum_powerset_insert hi, show ({j} : Finset (Fin N)).powerset = {∅, {j}} from by ext; simp [subset_singleton_iff],
    sum_pair (singleton_ne_empty j).symm, sum_pair (singleton_ne_empty j).symm, card_insert_of_notMem hi, sum_insert hi]
  by_cases h1 : i ∈ S <;> by_cases h2 : j ∈ S <;> simp [h1, h2, insert_subset_iff]
  norm_num

theorem squaresAtLeast : SquaresAtLeast := by
  intro P N T _ hT hN hP
  have ne : ∀ n : ℕ, 0 < n → n < P → (n : ZMod P) ≠ 0 := fun n h0 hn e =>
    absurd (Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff n P).1 e)) (by omega)
  have two : (2 : ZMod P) ≠ 0 := by exact_mod_cast ne 2 (by omega) (by omega)
  refine atLeast_of_spans le_rfl (by omega) (by omega) (a := fun _ _ => 1) (b := fun _ _ => 0) fun μ h => ?_
  refine pairs_vanish hT hN (ne _ (by omega) (by omega)) (fun e => ?_) μ fun S hS => ?_
  · have : ((T.choose 2 * 2 : ℕ) : ZMod P) = T * (T - 1 : ℕ) := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self T).two_dvd, Nat.cast_mul]
    rw [Nat.cast_mul, e, zero_mul] at this
    exact mul_ne_zero (ne _ (by omega) (by omega)) (ne _ (by omega) (by omega)) this.symm
  · have := h S hS
    rw [sum_congr rfl fun e he => by rw [mixed_square S e (mem_powersetCard.1 he).2, mul_ite, mul_zero], ← sum_filter,
      ← sum_mul, show (powersetCard 2 (univ : Finset (Fin N))).filter (fun e => e ⊆ S) = powersetCard 2 S from by
        ext e; simp [mem_powersetCard, and_comm]] at this
    exact (mul_eq_zero.1 this).resolve_right two

theorem coinsAtLeast : CoinsAtLeast := by
  intro P N T _ Y _ target hT hN hr hm
  obtain ⟨S₀, -, hS₀⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := T) (by simpa using hN)
  obtain ⟨y₀, -, -⟩ := hm S₀ hS₀
  have : ∀ S : Finset (Fin N), ∃ a b : ∀ i, Y i, S.card = T → mixed S a b (target S) ≠ 0 := fun S => by
    by_cases hS : S.card = T
    · obtain ⟨a, b, h⟩ := hm S hS
      exact ⟨a, b, fun _ => h⟩
    · exact ⟨y₀, y₀, fun h => absurd h hS⟩
  choose a b hab using this
  refine atLeast_of_spans hT (by omega) hN (a := a) (b := b) fun μ h S hS => ?_
  have := h S hS
  rw [sum_eq_single_of_mem S (by simp [mem_powersetCard, hS]) fun e he hne => ?_] at this
  · exact (mul_eq_zero.1 this).resolve_right (hab S hS)
  · obtain ⟨i, hi, hiS⟩ := not_subset.1 fun hsub : e ⊆ S =>
      hne (eq_of_subset_of_card_le hsub (by rw [hS, (mem_powersetCard.1 he).2]))
    rw [mixed_eq_zero_of_ignores _ _ hi fun x x' hx => hr S hS x x' fun j hj => hx j fun e => hiS (e ▸ hj), mul_zero]

end LowerBounds.CoinStores

end
