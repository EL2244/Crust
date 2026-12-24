import LowerBounds.FewVectors.Proof.Vectors
/-! # Independent replicated pieces: the count by entropy is met, and fails without its conditions -/
noncomputable section
namespace LowerBounds.FewVectors.Witness
open Finset Module Matrix WithLp
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {N T m : ℕ}

/-- The functions that vanish outside `A`. -/
def vanish (A : Finset ι) : Submodule ℝ (ι → ℝ) where
  carrier := {f | ∀ i ∉ A, f i = 0}
  add_mem' hf hg i hi := by simp [hf i hi, hg i hi]
  zero_mem' _ _ := rfl
  smul_mem' c f hf i hi := by simp [hf i hi]

omit [Fintype ι] in
theorem finrank_vanish (A : Finset ι) : finrank ℝ (vanish A) ≤ #A := by
  have := LinearMap.finrank_le_finrank_of_injective (f := LinearMap.funLeft ℝ ℝ (Subtype.val : A → ι) ∘ₗ (vanish A).subtype)
    fun f g h => Subtype.ext <| funext fun i => by
      by_cases hi : i ∈ A
      · exact congrFun h ⟨i, hi⟩
      · rw [f.2 i hi, g.2 i hi]
  simpa using this

/-- The same functions, as vectors. -/
def coord (A : Finset ι) : Submodule ℝ (EuclideanSpace ℝ ι) := (vanish A).map (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap

omit [Fintype ι] [DecidableEq ι] in
theorem mem_coord {A : Finset ι} {v : EuclideanSpace ℝ ι} : v ∈ coord A ↔ ∀ i ∉ A, v i = 0 :=
  ⟨fun ⟨_, hf, e⟩ => e ▸ hf, fun h => ⟨v.ofLp, h, rfl⟩⟩

theorem finrank_coord (A : Finset ι) : finrank ℝ (coord A) ≤ #A := (Submodule.finrank_map_le _ _).trans (finrank_vanish A)

theorem proj_coord (A : Finset ι) (v : EuclideanSpace ℝ ι) : ‖(coord A).starProjection v‖ ^ 2 = ∑ i ∈ A, v i ^ 2 := by
  have e : (coord A).starProjection v = toLp 2 fun i => if i ∈ A then v i else 0 :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero (mem_coord.2 fun i hi => if_neg hi) fun w hw => by
      rw [PiLp.inner_apply]
      refine sum_eq_zero fun i _ => ?_
      by_cases hi : i ∈ A
      · simp [hi]
      · simp [mem_coord.1 hw i hi]
  simp [e, EuclideanSpace.real_norm_sq_eq]

/-- The even split: the members of `S` in `x` take equal shares. -/
def even (S : Sets N T) (h : Fin N) (x : Sets N m) : ℝ := if h ∈ x.1 then 1 / #(S.1 ∩ x.1) else 0

theorem meet_pos (hm : m = N - T + 1) (S : Sets N T) (x : Sets N m) : 0 < #(S.1 ∩ x.1) := by
  have a := card_union_add_card_inter S.1 x.1
  have b := card_le_univ (S.1 ∪ x.1)
  have c := card_le_univ S.1
  rw [S.2, Fintype.card_fin] at *
  rw [x.2] at a
  omega

theorem sum_even (hm : m = N - T + 1) (S : Sets N T) (x : Sets N m) : ∑ h ∈ S.1, even S h x = 1 := by
  have : (#(S.1 ∩ x.1) : ℝ) ≠ 0 := by exact_mod_cast (meet_pos hm S x).ne'
  simp only [even]
  rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_one_div_cancel this]

theorem card_holds (h : Fin N) : #{x : Sets N m | h ∈ x.1} + (N - 1).choose m = N.choose m := by
  have a := card_subsets (m := m) ({h}ᶜ : Finset (Fin N))
  rw [card_compl, card_singleton, Fintype.card_fin] at a
  rw [← a, ← card_sets N m, ← card_univ, ← card_filter_add_card_filter_not (s := univ) fun x : Sets N m => h ∈ x.1]
  congr 2
  ext x
  simp [subset_compl_singleton]

theorem choose_all : Nat.choose 25 9 = 2042975 := by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl

theorem choose_less : Nat.choose (25 - 1) 9 = 1307504 := by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl

/-- What party `h` holds: the pieces of the sets `x` that it lies in, and the last coordinate if `b` is set. -/
def own (b : Bool) (h : Fin N) : Finset (Option (Sets N m)) := {o | o.elim b (h ∈ ·.1)}

theorem card_own (b : Bool) (h : Fin N) : #(own (m := m) b h) ≤ #{x : Sets N m | h ∈ x.1} + b.toNat := by
  cases b
  · refine (card_le_card (t := map .some {x : Sets N m | h ∈ x.1}) fun o ho => ?_).trans (by simp)
    cases o <;> simp_all [own]
  · refine (card_le_card (t := insertNone {x : Sets N m | h ∈ x.1}) fun o ho => ?_).trans (by simp)
    cases o <;> simp_all [own]

/-- Replicated pieces: one independent piece for each `x`, held by the parties in `x` and split evenly among the signers. -/
def pieces (hm : m = N - T + 1) (b : Bool) : Sharing ℝ (EuclideanSpace ℝ (Option (Sets N m))) N T where
  key := toLp 2 fun o => o.elim 0 fun _ => 1
  held h := coord (own b h)
  part S h := toLp 2 fun o => o.elim 0 (even S h)
  part_held S h _ := mem_coord.2 fun o ho => by cases o <;> simp_all [own, even]
  sum_part S := by
    ext o
    cases o <;> simp [sum_even hm]

theorem single_orth (b : Bool) (x : Sets N m) (a : ℝ) {j : Fin N} (hj : j ∉ x.1) :
    EuclideanSpace.single (some x) a ∈ (coord (own b j))ᗮ := fun u hu => by
  simp [EuclideanSpace.inner_single_right, mem_coord.1 hu (some x) (by simpa [own] using hj)]

theorem pieces_hidden (hT : 1 ≤ T) (hN : T ≤ N) (hm : m = N - T + 1) (b : Bool) : 1 ≤ (pieces hm b).hidden :=
  Sharing.le_hidden _ hN fun J hJ u hu => by
    let x : Sets N m := ⟨Jᶜ, by rw [card_compl, Fintype.card_fin]; omega⟩
    have le : (⨆ j ∈ J, (pieces hm b).held j) ≤ coord {some x}ᶜ := iSup₂_le fun j hj v hv =>
      mem_coord.2 fun o ho => mem_coord.1 hv o (by simp_all [own, x])
    have := PiLp.norm_apply_le ((pieces hm b).key - u) (some x)
    simpa [pieces, mem_coord.1 (le hu) (some x) (by simp)] using this

theorem single_mem (hm : m = N - T + 1) (b : Bool) (x : Sets N m) (a : ℝ) :
    EuclideanSpace.single (some x) a ∈ ⨆ h, (pieces hm b).held h := by
  obtain ⟨h, hh⟩ := card_pos.1 (by rw [x.2]; omega : 0 < #x.1)
  refine le_iSup (pieces hm b).held h (mem_coord.2 fun o ho => ?_)
  have : o ≠ some x := by rintro rfl; simp_all [own]
  simp [this]

/-- At `q = m` the projection is the number 1. -/
theorem projects_single (y : Sets N m) : Projects y (Matrix.single y y (1 : ℝ)) :=
  ⟨by simp, by simp, fun x x' h => by
    have : y = x := by by_contra e; simp [e] at h
    exact this ▸ Subset.rfl⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem state_single (ψ : Sets N m → E) (y : Sets N m) :
    state m ψ (Matrix.single y y (1 : ℝ)) = InnerProductSpace.rankOne ℝ (ψ y) (ψ y) := by
  simp [state, Matrix.single, ite_and]

theorem means (hm : m ≤ N) (s : Sharing ℝ E N T) (ψ : Sets N m → E) {π g : ℝ} (h1 : ∀ y, ‖ψ y‖ ^ 2 = π)
    (h2 : ∀ y, ∑ h, ‖(s.held h).starProjection (ψ y)‖ ^ 2 = g) :
    π = meanTrace (fun y => state m ψ (Matrix.single y y (1 : ℝ))) ∧
      g = meanTrace fun y => s.tests * state m ψ (Matrix.single y y (1 : ℝ)) := by
  have hC : (N.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
  have e (y : Sets N m) : (s.tests * state m ψ (Matrix.single y y (1 : ℝ))).trace ℝ E = g := by
    have e : s.tests * state m ψ (Matrix.single y y (1 : ℝ)) = InnerProductSpace.rankOne ℝ (s.tests (ψ y)) (ψ y) := by
      rw [state_single]; ext u; simp
    rw [e, InnerProductSpace.trace_rankOne, ← h2 y]
    exact (form_sum univ (fun h => proj (s.held h)) (ψ y)).trans (sum_congr rfl fun h _ => form_proj _ _)
  constructor
  · simp [meanTrace, state_single, InnerProductSpace.trace_rankOne, h1, hC]
  · simp [meanTrace, e, hC]

/-- The piece of `y` at the weight `a`, and the last coordinate at the weight `a'`. -/
def tilt (a a' : ℝ) (y : Sets N m) : EuclideanSpace ℝ (Option (Sets N m)) :=
  EuclideanSpace.single (some y) a + EuclideanSpace.single none a'

theorem tilt_norm (a a' : ℝ) (y : Sets N m) : ‖tilt a a' y‖ ^ 2 = a ^ 2 + a' ^ 2 := by
  rw [tilt, norm_add_sq_real]
  simp [EuclideanSpace.inner_single_left]

theorem tilt_zero (a : ℝ) (y : Sets N m) : tilt a 0 y = EuclideanSpace.single (some y) a := by
  ext o; simp [tilt]

theorem seen_pieces (hm : m = N - T + 1) (b : Bool) (a a' : ℝ) (y : Sets N m) :
    ∑ h, ‖((pieces hm b).held h).starProjection (tilt a a' y)‖ ^ 2 = m * a ^ 2 + b.toNat * N * a' ^ 2 := by
  have e (h : Fin N) : ∑ o ∈ own b h, tilt a a' y o ^ 2 = (if h ∈ y.1 then a ^ 2 else 0) + b.toNat * a' ^ 2 := by
    rw [own, sum_filter, Fintype.sum_option, Fintype.sum_eq_single y fun x hx => by simp [tilt, hx]]
    cases b <;> simp [tilt, add_comm]
  simp only [pieces, proj_coord, e, sum_add_distrib]
  simp [y.2, mul_left_comm, mul_assoc]

/-- What holds of replicated pieces at all sizes. -/
theorem pieces_facts (hT : 1 ≤ T) (hN : T ≤ N) (hm : m = N - T + 1) (b : Bool) (a a' : ℝ) {d : ℕ}
    (hd : N.choose m + b.toNat ≤ d + (N - 1).choose m) :
    0 < (pieces hm b).hidden ∧ (∀ h, finrank ℝ ((pieces hm b).held h) ≤ d) ∧
      a ^ 2 + a' ^ 2 = meanTrace (fun y : Sets N m => state m (tilt a a') (Matrix.single y y (1 : ℝ))) ∧
      m * a ^ 2 + b.toNat * N * a' ^ 2 =
        meanTrace fun y : Sets N m => (pieces hm b).tests * state m (tilt a a') (Matrix.single y y (1 : ℝ)) :=
  ⟨one_pos.trans_le (pieces_hidden hT hN hm b), fun h => (finrank_coord _).trans ((card_own b h).trans (by
      have := card_holds (m := m) h
      omega)),
    means (by omega) (pieces hm b) (tilt a a') (tilt_norm a a') (seen_pieces hm b a a')⟩

theorem tilt_lacks (hm : m = N - T + 1) (a : ℝ) (x : Sets N m) : ‖tilt a 0 x‖ = |a| ∧
    (∀ j ∉ x.1, tilt a 0 x ∈ ((pieces hm false).held j)ᗮ) ∧ tilt a 0 x ∈ ⨆ h, (pieces hm false).held h := by
  rw [tilt_zero]
  exact ⟨by simp, fun j hj => single_orth _ x a hj, single_mem hm _ x a⟩

theorem tilt_mem (hm : m = N - T + 1) (a a' : ℝ) (x : Sets N m) : tilt a a' x ∈ ⨆ h, (pieces hm true).held h := by
  obtain ⟨h, -⟩ := card_pos.1 (by rw [x.2]; omega : 0 < #x.1)
  refine Submodule.add_mem _ (single_mem hm _ x a) (le_iSup (pieces hm true).held h (mem_coord.2 fun o ho => ?_))
  have : o ≠ none := by rintro rfl; simp [own] at ho
  simp [this]

/-- **Witness.** At 17 of 25, independent replicated pieces meet the premises of the count by entropy with `q = m = 9`,
`d = 735471`, `π = 1` and `c = 9`. Its lower side is `N d + 2042975 ε`, so the two sides meet as `ε` goes to 0. -/
theorem met : ∃ (s : Sharing ℝ (EuclideanSpace ℝ (Option (Sets 25 9))) 25 17) (e : _) (ψ : Sets 25 9 → _)
    (κ : Sets 25 9 → Matrix (Sets 25 9) (Sets 25 9) ℝ), 0 < s.hidden ∧ (∀ h, finrank ℝ (s.held h) ≤ 735471) ∧ s.Lacks e ψ ∧
    (∀ y, Projects y (κ y)) ∧ 1 = meanTrace (fun y => state 9 ψ (κ y)) ∧
    1 * 9 = meanTrace (fun y => s.tests * state 9 ψ (κ y)) ∧ ∀ ε, room 25 9 1 9 ε = 25 * 735471 + ε * 2042975 := by
  obtain ⟨h1, h2, h3, h4⟩ := pieces_facts (N := 25) (T := 17) (m := 9) (by norm_num) (by norm_num) rfl false 1 0
    (d := 735471) (by rw [choose_all, choose_less]; rfl)
  refine ⟨_, 0, _, _, h1, h2, fun x => ?_, projects_single, Eq.trans (by norm_num) h3, Eq.trans (by norm_num) h4, fun ε => ?_⟩
  · obtain ⟨a, b, c⟩ := tilt_lacks (N := 25) (T := 17) rfl 1 x
    exact ⟨a.trans_le (by norm_num), b, Submodule.mem_sup_left c⟩
  · simp only [room, prod_range_succ, prod_range_zero]
    norm_num
    ring

/-- **Control.** With vectors of length 2, all other premises hold and the count fails at `ε = 1`. -/
theorem control_long : ∃ (s : Sharing ℝ (EuclideanSpace ℝ (Option (Sets 25 9))) 25 17) (ψ : Sets 25 9 → _)
    (κ : Sets 25 9 → Matrix (Sets 25 9) (Sets 25 9) ℝ), 0 < s.hidden ∧ (∀ h, finrank ℝ (s.held h) ≤ 735471) ∧
    (∀ x, ‖ψ x‖ = 2 ∧ (∀ j ∉ x.1, ψ x ∈ (s.held j)ᗮ) ∧ ψ x ∈ ⨆ h, s.held h) ∧
    (∀ y, Projects y (κ y)) ∧ 4 = meanTrace (fun y => state 9 ψ (κ y)) ∧
    4 * 9 = meanTrace (fun y => s.tests * state 9 ψ (κ y)) ∧ 25 * 735471 + 1 * (25 * 735471 - 9 + 2) < room 25 9 4 9 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := pieces_facts (N := 25) (T := 17) (m := 9) (by norm_num) (by norm_num) rfl false 2 0
    (d := 735471) (by rw [choose_all, choose_less]; rfl)
  refine ⟨_, _, _, h1, h2, fun x => ?_, projects_single, Eq.trans (by norm_num) h3, Eq.trans (by norm_num) h4, ?_⟩
  · obtain ⟨a, b, c⟩ := tilt_lacks (N := 25) (T := 17) rfl 2 x
    exact ⟨a.trans (by norm_num), b, c⟩
  · simp only [room, prod_range_succ, prod_range_zero]
    norm_num

/-- **Control.** Let all parties also hold one common vector, and tilt the vectors `ψ_x` toward it, so that they are not
orthogonal to what the coalitions hold. All other premises hold, the factors of the product stay positive, and the count
fails at `ε = 1`. -/
theorem control_seen : ∃ (s : Sharing ℝ (EuclideanSpace ℝ (Option (Sets 25 9))) 25 17) (ψ : Sets 25 9 → _)
    (κ : Sets 25 9 → Matrix (Sets 25 9) (Sets 25 9) ℝ) (c : ℝ), 0 < s.hidden ∧ (∀ h, finrank ℝ (s.held h) ≤ 735472) ∧
    (∀ x, ‖ψ x‖ ≤ 1 ∧ ψ x ∈ ⨆ h, s.held h) ∧ (∀ y, Projects y (κ y)) ∧ 1 = meanTrace (fun y => state 9 ψ (κ y)) ∧
    1 * c = meanTrace (fun y => s.tests * state 9 ψ (κ y)) ∧ c < 10 ∧
    25 * 735472 + 1 * (25 * 735472 - 9 + 2) < room 25 9 1 c 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := pieces_facts (N := 25) (T := 17) (m := 9) (by norm_num) (by norm_num) rfl true (40 / 41) (9 / 41)
    (d := 735472) (by rw [choose_all, choose_less]; rfl)
  refine ⟨_, _, _, 16425 / 1681, h1, h2, fun x => ⟨?_, tilt_mem (N := 25) (T := 17) rfl _ _ x⟩, projects_single,
    Eq.trans (by norm_num) h3, Eq.trans (by norm_num) h4, by norm_num, ?_⟩
  · rw [← sq_le_one_iff₀ (norm_nonneg _), tilt_norm]; norm_num
  · have h : (10 : ℝ) ≤ (1 + (9 : ℕ)) ^ ((16425 / 1681 : ℝ) / (9 : ℕ)) := by
      have := Real.rpow_le_rpow_of_exponent_le (x := 10) (by norm_num) (show (1 : ℝ) ≤ (16425 / 1681) / 9 by norm_num)
      norm_num at this ⊢
      exact this
    rw [room, Real.one_rpow, one_mul (1 : ℝ), one_mul (_ ^ _ : ℝ)]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right h ?_) <;>
      simp only [prod_range_succ, prod_range_zero] <;> norm_num

end LowerBounds.FewVectors.Witness
