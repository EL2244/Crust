import ExactTest.PointMass

/-! Passing a set: the aimed clue passes, an unissued pair passes with probability at most p_M. -/
open Finset
open scoped Classical
namespace ExactLinearTest
variable {p q k m : ℕ}

/-- Euclidean norm. -/
noncomputable def nrm (b : Fin k → ℝ) : ℝ := √(∑ i, b i ^ 2)

theorem nrm_eq (b : Fin k → ℝ) : nrm b = ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin k))‖ := by
  simp [nrm, EuclideanSpace.norm_eq]

theorem nrm_sub (a b : Fin k → ℝ) : nrm (a - b) ≤ nrm a + nrm b := by
  simp only [nrm_eq, WithLp.toLp_sub]; exact norm_sub_le _ _

theorem abs_le_nrm (b : Fin k → ℝ) (i : Fin k) : |b i| ≤ nrm b :=
  Real.abs_le_sqrt (single_le_sum (f := fun i => b i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))

/-- A cube with centre c and side w, plus a ball of radius R. -/
def CubeBall (c : Fin k → ℝ) (w R : ℝ) : Set (Fin k → ℝ) :=
  {x | ∃ a b, x = a + b ∧ (∀ i, |a i - c i| ≤ w / 2) ∧ nrm b ≤ R}

/-- The integer points of S. -/
def pts (S : Set (Fin k → ℝ)) : Set (Fin k → ℤ) := {y | (fun i => (y i : ℝ)) ∈ S}

/-- x passes S if some integer lift of x lies in S. -/
def Passes (S : Set (Fin k → ℝ)) (x : Fin k → ZMod q) : Prop :=
  ∃ y ∈ pts S, (fun i => (y i : ZMod q)) = x

theorem pts_subset (c : Fin k → ℝ) (w R : ℝ) : pts (CubeBall c w R) ⊆
    (Fintype.piFinset fun i => Icc (⌊c i⌋ - ⌈w / 2 + R⌉) (⌊c i⌋ + ⌈w / 2 + R⌉) : Finset _) := by
  rintro y ⟨a, b, e, ha, hb⟩
  simp only [mem_coe, Fintype.mem_piFinset, mem_Icc]
  intro i
  have e' : (y i : ℝ) = a i + b i := congrFun e i
  have h1 := abs_le.mp (ha i)
  have h2 := abs_le.mp ((abs_le_nrm b i).trans hb)
  have h3 := Int.floor_le (c i)
  have h4 := Int.lt_floor_add_one (c i)
  have h5 := Int.le_ceil (w / 2 + R)
  constructor
  · have : ((⌊c i⌋ - ⌈w / 2 + R⌉ : ℤ) : ℝ) ≤ y i := by push_cast; linarith [h1.1, h2.1]
    exact_mod_cast this
  · have : (y i : ℝ) < ((⌊c i⌋ + ⌈w / 2 + R⌉ + 1 : ℤ) : ℝ) := by push_cast; linarith [h1.2, h2.2]
    have : y i < ⌊c i⌋ + ⌈w / 2 + R⌉ + 1 := by exact_mod_cast this
    omega

theorem pts_finite (c : Fin k → ℝ) (w R : ℝ) : (pts (CubeBall c w R)).Finite :=
  (Finset.finite_toSet _).subset (pts_subset c w R)

/-- The count is bounded over all translates, so the maximum I_M over translates exists. -/
theorem pts_le (c : Fin k → ℝ) (w R : ℝ) :
    (pts (CubeBall c w R)).ncard ≤ (2 * ⌈w / 2 + R⌉ + 1).toNat ^ k := by
  refine (Set.ncard_le_ncard (pts_subset c w R) (Finset.finite_toSet _)).trans (le_of_eq ?_)
  rw [Set.ncard_coe_finset, Fintype.card_piFinset]
  rw [prod_congr rfl (g := fun _ => (2 * ⌈w / 2 + R⌉ + 1).toNat) fun i _ => by
    rw [Int.card_Icc]; congr 1; ring]
  simp

theorem card_passes [NeZero q] (c : Fin k → ℝ) (w R : ℝ) :
    #{x : Fin k → ZMod q | Passes (CubeBall c w R) x} ≤ (pts (CubeBall c w R)).ncard := by
  rw [← Set.ncard_coe_finset]
  refine le_trans (le_of_eq ?_) (Set.ncard_image_le (f := fun y i => (y i : ZMod q)) (pts_finite c w R))
  congr 1; ext x; rw [mem_coe, mem_filter]; simp [Passes]

/-- If x = x0 + ξ passes C + ball(R1) and |ξ| ≤ R then x0 passes C + ball(R1 + R). -/
theorem passes_noise {c : Fin k → ℝ} {w R1 R : ℝ} {x0 : Fin k → ZMod q} {ν : Fin k → ℤ}
    (h : Passes (CubeBall c w R1) fun i => x0 i + (ν i : ZMod q)) (hν : nrm (fun i => (ν i : ℝ)) ≤ R) :
    Passes (CubeBall c w (R1 + R)) x0 := by
  obtain ⟨y, ⟨a, b, e, ha, hb⟩, hy⟩ := h
  refine ⟨y - ν, ⟨a, b - fun i => (ν i : ℝ), ?_, ha, (nrm_sub _ _).trans (add_le_add hb hν)⟩, ?_⟩
  · funext i; have := congrFun e i; simp at this ⊢; linarith
  · funext i; have := congrFun hy i; simp at this ⊢; rw [this]; ring

theorem passes_theta {c : Fin k → ℝ} {w R : ℝ} {θ : ℚ} {x : Fin k → ZMod q} {θ' : Fin k → ℤ}
    (h : Passes (CubeBall c w R) x) (hθ : ∀ i, |(θ' i : ℚ)| ≤ θ) :
    Passes (CubeBall c (w + 2 * θ) R) fun i => x i + (θ' i : ZMod q) := by
  obtain ⟨y, ⟨a, b, e, ha, hb⟩, hy⟩ := h
  refine ⟨y + θ', ⟨a + fun i => (θ' i : ℝ), b, ?_, fun i => ?_, hb⟩, ?_⟩
  · funext i; have := congrFun e i; simp at this ⊢; linarith
  · have h1 : |(θ' i : ℝ)| ≤ θ := by exact_mod_cast hθ i
    have h2 := abs_le.mp (ha i)
    rw [abs_le] at h1 ⊢
    simp only [Pi.add_apply]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · funext i; have := congrFun hy i; simp at this ⊢; rw [this]

theorem cond_union {Ω Y : Type*} [Fintype Ω] (A B : Ω → Prop) (f : Ω → Y) (T : Finset Y) (μ : ℚ)
    (hA : ∀ ω, A ω → B ω → f ω ∈ T) (hμ : ∀ y, cond (fun ω => f ω = y) B ≤ μ) :
    cond A B ≤ #T * μ := by
  have h1 : #{ω | A ω ∧ B ω} ≤ ∑ y ∈ T, #{ω | f ω = y ∧ B ω} := by
    refine le_trans (card_le_card fun ω hω => ?_) card_biUnion_le
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hω ⊢
    exact ⟨_, hA ω hω.1 hω.2, rfl, hω.2⟩
  have h2 : (#{ω | A ω ∧ B ω} : ℚ) ≤ ∑ y ∈ T, (#{ω | f ω = y ∧ B ω} : ℚ) := by exact_mod_cast h1
  rw [cond_eq]
  refine (div_le_div_of_nonneg_right h2 (by positivity)).trans ?_
  rw [sum_div, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun y _ => by rw [← cond_eq]; exact hμ y

theorem cond_total {Ω V : Type*} [Fintype Ω] (A B : Ω → Prop) (v : Ω → V) (μ : ℚ) (h0 : 0 ≤ μ)
    (hμ : ∀ ω0, B ω0 → cond A (fun ω => B ω ∧ v ω = v ω0) ≤ μ) : cond A B ≤ μ := by
  rw [cond_eq]
  refine div_le_of_le_mul₀ (by positivity) h0 ?_
  have m1 : Set.MapsTo v ({ω | A ω ∧ B ω} : Finset Ω) (image v {ω | B ω}) := fun ω hω => by
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, coe_image] at hω ⊢
    exact ⟨ω, hω.2, rfl⟩
  rw [card_eq_sum_card_fiberwise m1, card_eq_sum_card_image v {ω | B ω}]
  push_cast
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨ω0, hω0, rfl⟩ := mem_image.mp hx
  have hB : B ω0 := by simpa using hω0
  have h := hμ ω0 hB
  have hp : (0 : ℚ) < #{ω | B ω ∧ v ω = v ω0} := by
    exact_mod_cast card_pos.mpr ⟨ω0, by simp [hB]⟩
  rw [cond_eq, div_le_iff₀ hp] at h
  simpa only [filter_filter, and_assoc] using h

theorem mass_pos (P : Par p k m) (h5 : 5 * p < q) : 0 < mass p q k := by
  have h5' : (5 : ℚ) * p < q := by exact_mod_cast h5
  have hp5 : (5 : ℚ) ≤ p := by exact_mod_cast P.five_le
  exact mul_pos (one_div_pos.mpr (pow_pos (by linarith) k)) (div_pos (by linarith) (by linarith))

/-- x0 = c - w'' - [h' w'], where c = Lf(v) - [r·w] holds the other terms. -/
def xZero (c : Fin k → ZMod q) (h' : Pair ℤ m) (ω : Om q k) : Fin k → ZMod q :=
  c - ω.2 - Mv ω.1 (red (ZMod q) h')

variable [NeZero q]

/-- **Label not issued.** w'' uniform, all else fixed: x0 passes with probability at most p_M. -/
theorem unissued_label (P : Par p k m) (h5 : 5 * p < q) (c : Fin k → ZMod q) (h' : Pair ℤ m)
    (w' : Pair (ZMod q) k) (c0 : Fin k → ℝ) (w R : ℝ) :
    prob (fun w'' => Passes (CubeBall c0 w R) (xZero c h' (w', w'')))
      ≤ (pts (CubeBall c0 (w + 2 * theta p k) R)).ncard * mass p q k := by
  have h5' : (5 : ℚ) * p < q := by exact_mod_cast h5
  have hp5 : (5 : ℚ) ≤ p := by exact_mod_cast P.five_le
  have hθ : 0 ≤ theta p k := by
    have : (0 : ℚ) ≤ k * (p - 1) := mul_nonneg (by positivity) (by linarith)
    unfold theta; linarith
  have h1 : #{w'' | Passes (CubeBall c0 w R) (xZero c h' (w', w''))}
      ≤ (pts (CubeBall c0 (w + 2 * theta p k) R)).ncard := by
    refine le_trans (card_le_card_of_injOn (fun w'' => xZero c h' (w', w'')) ?_ ?_)
      (card_passes (q := q) _ _ _)
    · intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      simpa using passes_theta (θ' := 0) hx (by simpa using fun _ => hθ)
    · intro x _ y _ e
      simpa [xZero] using e
  have h2 : 1 / (q : ℚ) ^ k ≤ mass p q k := by
    refine (one_div_le_one_div_of_le (pow_pos (by linarith : (0 : ℚ) < q - 5 * p) k)
      (pow_le_pow_left₀ (by linarith) (by linarith) k)).trans (le_mul_of_one_le_right ?_ ?_)
    · exact (one_div_pos.mpr (pow_pos (by linarith) k)).le
    · rw [le_div_iff₀ (by linarith)]; linarith
  rw [prob_eq, div_eq_mul_one_div]
  refine mul_le_mul (by exact_mod_cast h1) (by simpa [ZMod.card] using h2) (by positivity)
    (by positivity)

variable [Fact p.Prime]

/-- **Label issued, h' ≠ h.** Given the view (β, h), x0 passes with probability at most p_M. -/
theorem issued_label (P : Par p k m) (h5 : 5 * p < q) (β : Pair ℤ k) (b1 : β.1 ∈ rngs p q k)
    (b2 : β.2 ∈ rngs p q k) (h : Pair (ZMod p) m) (h' : Pair ℤ m) (hH : InH p h')
    (hne : red (ZMod p) h' ≠ h) (c : Fin k → ZMod q) (c0 : Fin k → ℝ) (w R : ℝ) :
    cond (fun ω => Passes (CubeBall c0 w R) (xZero c h' ω)) (View β h)
      ≤ (pts (CubeBall c0 (w + 2 * theta p k) R)).ncard * mass p q k := by
  refine (cond_union _ _ _ (image (fun y i => c i - (Mv β h' i : ℤ) - y i)
    {y : Fin k → ZMod q | Passes (CubeBall c0 (w + 2 * theta p k) R) y}) _ ?_
    (point_mass P h5 β b1 b2 h _ hne)).trans (mul_le_mul_of_nonneg_right ?_ (mass_pos P h5).le)
  · rintro ω hx ⟨⟨-, hr⟩, rfl, rfl⟩
    obtain ⟨θ', hθ⟩ := aimed_vec P.two_mul ω h' hH
    refine mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, passes_theta hx fun i => (hθ i).1⟩, ?_⟩
    funext i
    rw [Mv_sub_hOf hr]
    simp only [xZero, Pi.sub_apply]
    linear_combination (hθ i).2
  · exact_mod_cast card_image_le.trans (card_passes _ _ _)

/-- The same against ANY function of the view that names h', the other terms and the cube. -/
theorem issued_label_adv (P : Par p k m) (h5 : 5 * p < q) (w R : ℝ) (N : ℕ)
    (hN : ∀ c0 : Fin k → ℝ, (pts (CubeBall c0 (w + 2 * theta p k) R)).ncard ≤ N)
    (adv : Pair ℤ k × Pair (ZMod p) m → Pair ℤ m × (Fin k → ZMod q) × (Fin k → ℝ)) :
    cond (fun ω : Om q k => ∃ h a, h = hOf m (gam p ω) (zed p ω) ∧ a = adv (bet p ω, h) ∧
        InH p a.1 ∧ red (ZMod p) a.1 ≠ h ∧ Passes (CubeBall a.2.2 w R) (xZero a.2.1 a.1 ω))
      (Ok p m) ≤ N * mass p q k := by
  have h0 : (0 : ℚ) ≤ N * mass p q k := mul_nonneg (by positivity) (mass_pos P h5).le
  refine cond_total _ _ (fun ω => (bet p ω, hOf m (gam p ω) (zed p ω))) _ h0 fun ω0 ok => ?_
  have v0 : View (bet p ω0) (hOf m (gam p ω0) (zed p ω0)) ω0 := ⟨ok, rfl, rfl⟩
  obtain ⟨-, -, b1, b2⟩ := view_mem v0
  generalize bet p ω0 = β at *
  generalize hOf m (gam p ω0) (zed p ω0) = h at *
  have e : (fun ω : Om q k => Ok p m ω ∧ (bet p ω, hOf m (gam p ω) (zed p ω)) = (β, h))
      = View β h := by funext ω; simp [View]
  rw [e]
  by_cases hc : InH p (adv (β, h)).1 ∧ red (ZMod p) (adv (β, h)).1 ≠ h
  · refine le_trans ?_ ((issued_label P h5 β b1 b2 h _ hc.1 hc.2 (adv (β, h)).2.1 (adv (β, h)).2.2
      w R).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hN _) (mass_pos P h5).le))
    rw [cond_eq, cond_eq]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun ω hω => ?_)) (by positivity)
    simp only [mem_filter, mem_univ, true_and] at hω ⊢
    obtain ⟨⟨_, _, rfl, rfl, -, -, hp⟩, v⟩ := hω
    rw [v.2.1, v.2.2] at hp
    exact ⟨hp, v⟩
  · rw [cond_eq, filter_eq_empty_iff.mpr]
    · simpa using h0
    · rintro ω - ⟨⟨_, _, rfl, rfl, a, b, -⟩, v⟩
      rw [v.2.1, v.2.2] at a b
      exact hc ⟨a, b⟩

omit [NeZero q] in
/-- **At h' = h the clue passes every admitted set.** E is the integer vector [r·f_b]. -/
theorem aimed_passes (hk : k = m + m) (ω : Om q k) (ok : Ok p m ω) (h' : Pair ℤ m) (hH : InH p h')
    (he : red (ZMod p) h' = hOf m (gam p ω) (zed p ω)) (E εv ν : Fin k → ℤ) (Bv R1 w : ℝ)
    (c0 : Fin k → ℝ) (hv : ∀ i, |(εv i : ℝ)| ≤ Bv) (hR : nrm (fun i => (E i : ℝ) + ν i) ≤ R1)
    (hC : ∀ y : Fin k → ℝ, (∀ i, |y i| ≤ q / (2 * p) + Bv + theta p k) → ∀ i, |y i - c0 i| ≤ w / 2) :
    Passes (CubeBall c0 w R1) fun i =>
      xZero (fun i => ((E i + Mv (bet p ω) h' i + εv i : ℤ) : ZMod q)) h' ω i + (ν i : ZMod q) := by
  obtain ⟨θ', hθ⟩ := aimed_vec hk ω h' hH
  have hm : zed p ω + Mv (gam p ω) (red (ZMod p) h') = 0 := by
    rw [(hOf_iff ok.2 _ _).mp he.symm, neg_add_cancel]
  refine ⟨fun i => εv i - rho p ω i - θ' i + (E i + ν i),
    ⟨fun i => εv i - rho p ω i - θ' i, _, ?_, hC _ fun i => ?_, hR⟩, ?_⟩
  · funext i; simp
  · have h1 : |(θ' i : ℝ)| ≤ theta p k := by exact_mod_cast (hθ i).1
    have h2 : |(rho p ω i : ℝ)| ≤ q / (2 * p) - 2 := by
      have : |(rho p ω i : ℚ)| ≤ q / (2 * p) - 2 := (ok.1 i).2.2
      have := (Rat.cast_le (K := ℝ)).mpr this
      push_cast at this; exact this
    have h3 := hv i
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · funext i
    have := (hθ i).2
    rw [hm, join, Pi.zero_apply, up_zero] at this
    simp only [xZero, Pi.sub_apply]
    push_cast at this ⊢
    linear_combination this

end ExactLinearTest
