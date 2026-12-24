import HashSignerSecurity.BinomialMeans
/-! The cover lemma. -/
open Finset BigOperators
namespace HashSigs.Cover
noncomputable def e1 (t : ℝ) (g : ℕ) : ℝ := 1 - (1 - 1 / t) ^ g
noncomputable def e2 (t : ℝ) (g : ℕ) : ℝ := 1 - 2 * (1 - 1 / t) ^ g + (1 - 2 / t) ^ g
/-- The binomial mean X, with p = 2^-h. -/
noncomputable def X1 (Q : ℕ) (p t : ℝ) (k : ℕ) : ℝ := bin Q p fun g => e1 t g ^ k
/-- The binomial mean X_2. -/
noncomputable def X2 (Q : ℕ) (p t : ℝ) (k : ℕ) : ℝ :=
  bin Q p fun g => (e1 t g / t + (1 - 1 / t) * e2 t g) ^ k

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty J] {Q k : ℕ}
/-- Share of digests covered by the list L. -/
noncomputable def share (L : Fin Q → I × (Fin k → J)) : ℝ :=
  pr fun D : I × (Fin k → J) => ∀ i, ∃ j, (L j).1 = D.1 ∧ (L j).2 i = D.2 i

def miss (a : Fin Q → I) (i : I) (c : Fin Q → J) (x : J) : ℝ :=
  ∏ j, if a j = i then (1 - if c j = x then 1 else 0) else 1
noncomputable def opn (a : Fin Q → I) (i : I) (c : Fin Q → J) : ℝ := 𝔼 x, (1 - miss a i c x)

theorem ex_one (x : J) : 𝔼 y : J, (1 - if y = x then (1 : ℝ) else 0) = 1 - 1 / crd J := by
  rw [Finset.expect_sub_distrib, ex_ind]; simp

theorem prod_cnt (a : Fin Q → I) (i : I) (r : ℝ) : (∏ j, if a j = i then r else 1) = r ^ cnt a i := by
  rw [← Finset.prod_filter, Finset.prod_const, cnt]

theorem ex_miss (a : Fin Q → I) (i : I) (x : J) :
    𝔼 c, miss a i c x = (1 - 1 / crd J) ^ cnt a i := by
  unfold miss
  rw [ex_pi (fun j (y : J) => if a j = i then (1 - if y = x then (1 : ℝ) else 0) else 1), ← prod_cnt]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · exact ex_one x
  · simp

theorem ex_miss2 (a : Fin Q → I) (i i' : I) (x x' : J) :
    𝔼 c, miss a i c x * miss a i' c x' =
      if i = i' then (1 - 2 / crd J) ^ cnt a i +
          if x' = x then (1 - 1 / crd J) ^ cnt a i - (1 - 2 / crd J) ^ cnt a i else 0
      else (1 - 1 / crd J) ^ cnt a i * (1 - 1 / crd J) ^ cnt a i' := by
  unfold miss
  simp only [← Finset.prod_mul_distrib]
  rw [ex_pi (fun j (y : J) => (if a j = i then (1 - if y = x then (1 : ℝ) else 0) else 1) *
    (if a j = i' then (1 - if y = x' then (1 : ℝ) else 0) else 1))]
  split_ifs with h1 h2
  · subst h1 h2
    rw [add_sub_cancel, ← prod_cnt]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs
    · rw [← ex_one x']; refine Finset.expect_congr rfl fun y _ => ?_; split_ifs <;> simp
    · simp
  · subst h1
    rw [add_zero, ← prod_cnt]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs
    · have : ∀ y : J, (1 - if y = x then (1 : ℝ) else 0) * (1 - if y = x' then (1 : ℝ) else 0)
          = (1 - if y = x then (1 : ℝ) else 0) - if y = x' then (1 : ℝ) else 0 := by
        intro y; split_ifs with p q <;> simp
        exact h2 (q.symm.trans p)
      simp only [this]
      rw [Finset.expect_sub_distrib, ex_one, ex_ind]; ring
    · simp
  · rw [← prod_cnt, ← prod_cnt, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs with p q
    · exact absurd (p.symm.trans q) h1
    · simpa using ex_one x
    · simpa using ex_one x'
    · simp

theorem ex_opn (a : Fin Q → I) (i : I) : 𝔼 c : Fin Q → J, opn a i c = e1 (crd J) (cnt a i) := by
  unfold opn
  rw [Finset.expect_comm]
  simp only [Finset.expect_sub_distrib, ex_miss]; simp [e1]

theorem ex_opn2 (a : Fin Q → I) (i i' : I) : 𝔼 c : Fin Q → J, opn a i c * opn a i' c =
    if i = i' then e1 (crd J) (cnt a i) / crd J + (1 - 1 / crd J) * e2 (crd J) (cnt a i)
    else e1 (crd J) (cnt a i) * e1 (crd J) (cnt a i') := by
  unfold opn
  simp only [Finset.expect_mul_expect]
  rw [Finset.expect_comm]
  have : ∀ x : J, 𝔼 c : Fin Q → J, 𝔼 x', (1 - miss a i c x) * (1 - miss a i' c x') =
      𝔼 x', (1 - (1 - 1 / crd J) ^ cnt a i - (1 - 1 / crd J) ^ cnt a i' +
        𝔼 c, miss a i c x * miss a i' c x') := by
    intro x
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun x' _ => ?_
    rw [← ex_miss a i x, ← ex_miss a i' x']
    have : ∀ c, (1 - miss a i c x) * (1 - miss a i' c x') =
      1 - miss a i c x - miss a i' c x' + miss a i c x * miss a i' c x' := fun c => by ring
    simp only [this, Finset.expect_add_distrib, Finset.expect_sub_distrib]; simp
  simp only [this, ex_miss2]
  split_ifs with h
  · subst h
    simp only [← add_assoc, ex_step]
    rw [Fintype.expect_const, e1, e2]; ring
  · simp only [Fintype.expect_const, e1]; ring

noncomputable def Y (a : Fin Q → I) (b : Fin k → Fin Q → J) (i : I) : ℝ := ∏ r, opn a i (b r)

theorem share_eq (L : Fin Q → I × (Fin k → J)) :
    share L = 𝔼 i, Y (fun j => (L j).1) (fun r j => (L j).2 r) i := by
  unfold share pr
  rw [ex_prod]
  refine Finset.expect_congr rfl fun i _ => ?_
  unfold Y opn
  rw [← ex_pi (fun r (x : J) => 1 - miss (fun j => (L j).1) i (fun j => (L j).2 r) x)]
  refine Finset.expect_congr rfl fun d _ => ?_
  split_ifs with h
  · refine (Finset.prod_eq_one fun r _ => ?_).symm
    obtain ⟨j, h1, h2⟩ := h r
    rw [miss, Finset.prod_eq_zero (mem_univ j)] <;> simp_all
  · push Not at h
    obtain ⟨r, hr⟩ := h
    refine (Finset.prod_eq_zero (mem_univ r) ?_).symm
    rw [miss, Finset.prod_eq_one, sub_self]
    intro j _
    split_ifs with p q
    · exact absurd q (hr j p)
    · simp
    · rfl

theorem ex_split (F : (Fin Q → I) → (Fin k → Fin Q → J) → ℝ) :
    𝔼 L : Fin Q → I × (Fin k → J), F (fun j => (L j).1) (fun r j => (L j).2 r) = 𝔼 a, 𝔼 b, F a b := by
  rw [← ex_prod (fun x : (Fin Q → I) × (Fin k → Fin Q → J) => F x.1 x.2)]
  exact Fintype.expect_equiv
    ⟨fun L => (fun j => (L j).1, fun r j => (L j).2 r), fun x j => (x.1 j, fun r => x.2 r j),
      fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => rfl)

theorem q_mem : 0 ≤ 1 - 1 / crd J ∧ 1 - 1 / crd J ≤ 1 := by
  have : (1 : ℝ) ≤ crd J := by exact_mod_cast Fintype.card_pos
  constructor
  · rw [sub_nonneg, div_le_one] <;> linarith
  · have : 0 ≤ 1 / crd J := by positivity
    linarith

theorem e1_nonneg (g : ℕ) : 0 ≤ e1 (crd J) g := sub_nonneg.2 (pow_le_one₀ q_mem.1 q_mem.2)

theorem e1_mono : Monotone fun g => e1 (crd J) g ^ k := fun a b h =>
  pow_le_pow_left₀ (e1_nonneg a) (sub_le_sub_left (pow_le_pow_of_le_one q_mem.1 q_mem.2 h) 1) k

variable [Nonempty I]
theorem ex_share : 𝔼 L : Fin Q → I × (Fin k → J), share L = X1 Q (1 / crd I) (crd J) k := by
  simp only [share_eq]
  rw [Finset.expect_comm]
  have : ∀ i : I, 𝔼 L : Fin Q → I × (Fin k → J), Y (fun j => (L j).1) (fun r j => (L j).2 r) i
      = X1 Q (1 / crd I) (crd J) k := by
    intro i
    rw [ex_split (fun a b => Y a b i), X1, ← ex_cnt Q i]
    refine Finset.expect_congr rfl fun a _ => ?_
    unfold Y
    rw [ex_pi (fun _ c => opn a i c)]; simp [ex_opn]
  simp [this]

theorem X1_nonneg : 0 ≤ X1 Q (1 / crd I) (crd J) k := by
  rw [X1, ← ex_cnt Q (Classical.arbitrary I)]
  exact Finset.expect_nonneg fun _ _ => pow_nonneg (e1_nonneg _) _

theorem ex_share_sq : 𝔼 L : Fin Q → I × (Fin k → J), share L * share L ≤
    X1 Q (1 / crd I) (crd J) k ^ 2 + 1 / crd I * X2 Q (1 / crd I) (crd J) k := by
  simp only [share_eq, Finset.expect_mul_expect]
  rw [Finset.expect_comm]
  refine Finset.expect_le univ_nonempty fun i' _ => ?_
  rw [Finset.expect_comm, ← ex_step i']
  refine Finset.expect_le_expect fun i _ => ?_
  rw [ex_split (fun a b => Y a b i' * Y a b i)]
  have : ∀ a : Fin Q → I, 𝔼 b : Fin k → Fin Q → J, Y a b i' * Y a b i =
      (𝔼 c : Fin Q → J, opn a i' c * opn a i c) ^ k := by
    intro a
    simp only [Y, ← Finset.prod_mul_distrib]
    rw [ex_pi (fun _ c => opn a i' c * opn a i c)]; simp
  simp only [this, ex_opn2]
  by_cases h : i = i'
  · subst h
    simp only [if_true]
    rw [X2, ← ex_cnt Q i]; nlinarith [sq_nonneg (X1 Q (1 / crd I) (crd J) k)]
  · simp only [h, Ne.symm h, if_false, mul_pow, add_zero, sq]
    exact neg_corr Q (Ne.symm h) _ _ e1_mono e1_mono

/-- Variance of the covered share. -/
theorem var_share : 𝔼 L : Fin Q → I × (Fin k → J), (share L - X1 Q (1 / crd I) (crd J) k) ^ 2 ≤
    1 / crd I * X2 Q (1 / crd I) (crd J) k := by
  have h1 := ex_share (I := I) (J := J) (Q := Q) (k := k)
  have h2 := ex_share_sq (I := I) (J := J) (Q := Q) (k := k)
  generalize X1 Q (1 / crd I) (crd J) k = X at *
  have : ∀ s : ℝ, (s - X) ^ 2 = s * s - 2 * X * s + X ^ 2 := fun s => by ring
  simp only [this, Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect, h1,
    Fintype.expect_const]
  nlinarith

theorem cover_lemma (U : Type) [Fintype U] [DecidableEq U] (x : ℝ) (hx : X1 Q (1 / crd I) (crd J) k < x) :
    𝔼 L : U → Fin Q → I × (Fin k → J), max x (⨆ u, share (L u)) ≤
      x + crd U * (1 / crd I) * X2 Q (1 / crd I) (crd J) k / (4 * (x - X1 Q (1 / crd I) (crd J) k)) := by
  have h0 := X1_nonneg (I := I) (J := J) (Q := Q) (k := k)
  have hv := var_share (I := I) (J := J) (Q := Q) (k := k)
  generalize X1 Q (1 / crd I) (crd J) k = X at *
  have hp : 0 < 4 * (x - X) := by linarith
  calc _ ≤ 𝔼 L : U → Fin Q → I × (Fin k → J), (x + ∑ u, (share (L u) - X) ^ 2 / (4 * (x - X))) := by
        refine Finset.expect_le_expect fun L _ => ?_
        have hs : 0 ≤ ∑ u, (share (L u) - X) ^ 2 / (4 * (x - X)) := by positivity
        refine max_le (by linarith) (Real.iSup_le (fun u => ?_) (by linarith))
        have := Finset.single_le_sum (f := fun u => (share (L u) - X) ^ 2 / (4 * (x - X)))
          (fun _ _ => by positivity) (mem_univ u)
        have h2 : share (L u) - x ≤ (share (L u) - X) ^ 2 / (4 * (x - X)) := by
          rw [le_div_iff₀ hp]; nlinarith [sq_nonneg (share (L u) - X - 2 * (x - X))]
        linarith
    _ ≤ _ := by
        rw [Finset.expect_add_distrib, Fintype.expect_const, Finset.expect_sum_comm]
        have : ∀ u : U, 𝔼 L : U → Fin Q → I × (Fin k → J), (share (L u) - X) ^ 2 / (4 * (x - X)) ≤
            1 / crd I * X2 Q (1 / crd I) (crd J) k / (4 * (x - X)) := by
          intro u
          rw [ex_eval u (fun l => (share l - X) ^ 2 / (4 * (x - X))), ← Finset.expect_div]
          gcongr
        have := Finset.sum_le_sum (s := univ) fun u _ => this u
        rw [Finset.sum_const, nsmul_eq_mul, card_univ] at this
        rw [mul_assoc, mul_div_assoc]; exact add_le_add_right this x

/-- The cover lemma for outputs that carry a uniform digest π. -/
theorem cover_lemma_bal {Out : Type} [Fintype Out] (π : Out → I × (Fin k → J)) (hπ : Bal π)
    (U : Type) [Fintype U] [DecidableEq U] (x : ℝ) (hx : X1 Q (1 / crd I) (crd J) k < x) :
    𝔼 L : U → Fin Q → Out, max x
        (⨆ u, pr fun D => ∀ i, ∃ j, (π (L u j)).1 = (π D).1 ∧ (π (L u j)).2 i = (π D).2 i) ≤
      x + crd U * (1 / crd I) * X2 Q (1 / crd I) (crd J) k / (4 * (x - X1 Q (1 / crd I) (crd J) k)) := by
  classical
  refine le_trans (le_of_eq ?_) (cover_lemma U x hx)
  rw [← hπ.pi.pi (fun L : U → Fin Q → I × (Fin k → J) => max x (⨆ u, share (L u)))]
  refine Finset.expect_congr rfl fun L _ => ?_
  congr 2; funext u
  unfold share pr
  rw [← hπ]

/-- The cover lemma when an output is an index below 2^h, k leaf numbers below t, and a rest. -/
theorem cover_lemma_out {Out Rest : Type} [Fintype Out] [Fintype Rest] [Nonempty Rest] {h t : ℕ} [NeZero t]
    (e : Out ≃ (Fin (2 ^ h) × (Fin k → Fin t)) × Rest) (U : Type) [Fintype U] [DecidableEq U] (x : ℝ)
    (hx : X1 Q (1 / 2 ^ h) t k < x) :
    𝔼 L : U → Fin Q → Out, max x
        (⨆ u, pr fun D => ∀ i, ∃ j, (e (L u j)).1.1 = (e D).1.1 ∧ (e (L u j)).1.2 i = (e D).1.2 i) ≤
      x + crd U * (1 / 2 ^ h) * X2 Q (1 / 2 ^ h) t k / (4 * (x - X1 Q (1 / 2 ^ h) t k)) := by
  have := cover_lemma_bal (Q := Q) _ (Bal.of_equiv e) U x (by simpa [crd] using hx)
  simpa [crd] using this
end HashSigs.Cover
