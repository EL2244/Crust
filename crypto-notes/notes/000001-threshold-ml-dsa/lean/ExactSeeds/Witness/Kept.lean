import ExactSeeds.Proof.Kept
/-! # A witness and two controls for kept polynomials

A view of a uniform `w` has mass at most `2^-6144`. So the distance is near 1 whenever the real run can give only far fewer than
`2^6144` views beside the polynomials that are kept. -/
noncomputable section
set_option exponentiation.threshold 7000
namespace ExactSeeds.Witness
open Classical Finset Common Common.Regularity ExactSeeds.Proof.Kept
open scoped BigOperators ENNReal

/-- Some matrix meets the bound: its distance for three kept polynomials is at most `2^-198`. -/
theorem kept_small : ∃ A, kept A ≤ 1 / 2 ^ 198 :=
  let ⟨A, _, h⟩ := exists_le_of_expect_le univ_nonempty Proof.meanKeptSharp
  ⟨A, h⟩

/-- If at most `N` values of `r` occur beside each value of `k`, and an independent value has masses of at most `ε`, the two
views lie at least `1 - N ε` apart. -/
theorem le_statDist {Z W T V : Type} [Fintype Z] [Nonempty Z] [Fintype W] [Nonempty W] (k : Z → T) (r : Z → V) (g : W → V)
    {N : ℕ} {ε : ℝ} (ε0 : 0 ≤ ε) (hN : ∀ z, (r '' {z' | k z' = k z}).encard ≤ N)
    (hε : ∀ v, ((unif W).map g v).toReal ≤ ε) :
    1 - N * ε ≤ statDist ((unif Z).map fun z => (k z, r z)) ((unif Z).bind fun z => (unif W).map fun w => (k z, g w)) := by
  have h := event_le_add_statDist ((unif Z).map fun z => (k z, r z))
    ((unif Z).bind fun z => (unif W).map fun w => (k z, g w)) {x | ∃ z, k z = x.1 ∧ r z = x.2}
  rw [← mean_ind_set, ← mean_ind_set, mean_map, mean_bind] at h
  have a : (mean (unif Z) fun z => ind ((k z, r z) ∈ {x : T × V | ∃ z, k z = x.1 ∧ r z = x.2})) = 1 :=
    (mean_congr _ fun z _ => ind_pos ⟨z, rfl, rfl⟩).trans (mean_const _ 1)
  have b : (mean (unif Z) fun z => mean ((unif W).map fun w => (k z, g w))
      fun x => ind (x ∈ {x : T × V | ∃ z, k z = x.1 ∧ r z = x.2})) ≤ N * .ofReal ε := mean_le _ fun z _ => by
    refine le_trans (le_of_eq ?_) (mean_ind_mem_le ((unif W).map g)
      (fun v => (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ v) ε0).2 (hε v)) _ N (hN z))
    rw [mean_map, mean_map]
    rfl
  have c := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) ENNReal.ofReal_ne_top) b
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal ε0] at c
  rw [a, ENNReal.toReal_one] at h
  linarith

/-- Each view of a uniform `w` has mass at most `2^-6144`. -/
theorem view_le (v : Vec 6 Look) : ((unif (Vec 6 Fq)).map lowView v).toReal ≤ 1 / 2 ^ 6144 := by
  rw [toReal_map_unif, ← flat_eq, flat]
  refine (prod_le_prod₀ (g := fun _ => 1 / 16) (fun _ _ => by positivity) fun k _ => ?_).trans_eq ?_
  · have h : (#(piece (v k)) : ℝ) ≤ 522752 := by exact_mod_cast card_piece_le (v k)
    rw [div_le_iff₀ (by norm_num [q])]
    exact h.trans (by norm_num [q])
  · rw [prod_const, card_univ, Fintype.card_fin]
    norm_num

/-- The first four polynomials. -/
def firstFour {α : Type} (y : Vec 5 α) : Vec 4 α := fun i => y ⟨i, by have := i.2; omega⟩
/-- The distance of `kept`, with four polynomials kept and one fresh. -/
def keptFour (A : Mat) : ℝ :=
  statDist ((fun x => (firstFour x.1, lowView x.2)) <$> realDraw A) ((fun x => (firstFour x.1, lowView x.2)) <$> middleDraw)

/-- The last polynomial fixes a vector whose first four polynomials are given. -/
theorem encard_last {D : Type} [Fintype D] {n N : ℕ} (hn : Fintype.card D = n) (hN : n ^ 256 = N) (z : Vec 5 D) :
    {z' : Vec 5 D | firstFour z' = firstFour z}.encard ≤ N := by
  have e : (Set.univ : Set (Fin 256 → D)).encard = N := by
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fun, Fintype.card_fin, hn, hN]
  rw [← e]
  refine Set.encard_le_encard_of_injOn (f := fun z' e => z' ⟨1024 + e.val, by have := e.2; omega⟩) (Set.mapsTo_univ _ _)
    fun x hx y hy h => funext fun i => ?_
  by_cases hi : i.val < 1024
  · exact congrFun (hx.trans hy.symm) ⟨i, hi⟩
  · have := congrFun h ⟨i - 1024, by have := i.2; omega⟩
    simp only [Nat.add_sub_cancel' (not_lt.1 hi)] at this
    exact this

/-- At most `2^5120` nonces share their first four polynomials. -/
theorem encard_four (z : Vec 5 Digit) :
    {z' : Vec 5 Digit | firstFour (lift z') = firstFour (lift z)}.encard ≤ (2 ^ 5120 : ℕ) := by
  refine le_trans (Set.encard_le_encard fun x hx => funext fun i => ?_)
    (encard_last (Fintype.card_fin _) (by norm_num) z)
  have := congrFun hx i
  simp only [firstFour, lift, add_right_inj, Nat.cast_inj] at this
  exact Fin.ext this

/-- Control: one fresh polynomial hides nothing. With four polynomials kept, the real and the middle run lie more than
`1 - 2^-1000` apart for every matrix, since the fresh polynomial takes `2^5120` values and a view has mass at most
`2^-6144` in the middle run. -/
theorem four_kept (A : Mat) : 1 - 1 / 2 ^ 1000 < keptFour A := by
  rw [keptFour, real_eq A firstFour, middle_eq firstFour]
  refine lt_of_lt_of_le ?_ (le_statDist _ _ lowView (N := 2 ^ 5120) (by positivity)
    (fun z => (Set.encard_image_le _ _).trans (encard_four z)) view_le)
  norm_num

/-- Control: the bound is on the mean over matrices and fails for some matrix. At the zero matrix the distance is above
one half, since the real run shows one view only. -/
theorem kept_zero : 1 / 2 < kept 0 := by
  rw [kept, real_eq 0 keptOf, middle_eq keptOf]
  refine lt_of_lt_of_le ?_ (le_statDist _ _ lowView (N := 1) (by positivity) (fun z => ?_) view_le)
  · norm_num
  · refine (Set.encard_le_encard (t := {lowView 0}) ?_).trans (by simp)
    rintro _ ⟨z', -, rfl⟩
    simp only [zero_app, Set.mem_singleton_iff]

end ExactSeeds.Witness
