import ExactSeeds.Proof.OnePlan
/-! # Functions of the finer view

A function of the finer view has means in the real and in the middle run that differ by at most `ε_w`. Two draws with one
finer view have the same high bits, the same leaks for all shifts, the same values `κ + m` and the same masks wherever the
view names them. The sets that name masks are intervals at the threshold of the hint. -/
noncomputable section
namespace ExactSeeds.Proof.One
open Classical Finset Common Online
open scoped BigOperators ENNReal

/-! ## The distance -/

theorem statDist_le_wide {B : ℕ} (A : Mat) {D : Tops → Vec 6 (Finset ℤ)} (hD : ∀ a k, #(D a k) ≤ B) :
    statDist (finerLaw D (realDraw A)) (finerLaw D middleDraw) ≤ wide B A := by
  refine le_ciSup_of_le (f := fun D : {D : Tops → Vec 6 (Finset ℤ) // ∀ a k, #(D a k) ≤ B} =>
    max (statDist (finerLaw D (realDraw A)) (finerLaw D middleDraw))
      ((finerLaw D (realDraw A)).toOuterMeasure {v | 200 < #{k | v.2.2.2 k ≠ none}}).toReal) ⟨1, ?_⟩ ⟨D, hD⟩ (le_max_left _ _)
  rintro _ ⟨D, rfl⟩
  exact max_le (statDist_le_one _ _) (ENNReal.toReal_le_of_le_ofReal zero_le_one (by
    rw [ENNReal.ofReal_one]; exact event_le_one _ _))

theorem mean_finerLaw (D : Tops → Vec 6 (Finset ℤ)) (draw : PMF Draw) (φ : Finer → ℝ≥0∞) :
    mean (finerLaw D draw) φ = mean draw fun x => mean (unif Gate) fun m => φ (finer D x m) := by
  simp only [finerLaw, mean_bind', mean_pure']

/-- A function that is constant on draws with one finer view is a function of the view. -/
theorem exists_of_finer (D : Tops → Vec 6 (Finset ℤ)) (F : Draw → Gate → ℝ≥0∞) (h1 : ∀ x m, F x m ≤ 1)
    (hF : ∀ x m x' m', finer D x m = finer D x' m' → F x m = F x' m') :
    ∃ φ : Finer → ℝ≥0∞, (∀ v, φ v ≤ 1) ∧ ∀ x m, φ (finer D x m) = F x m := by
  refine ⟨fun v => if h : ∃ p : Draw × Gate, finer D p.1 p.2 = v then F h.choose.1 h.choose.2 else 0, fun v => ?_,
    fun x m => ?_⟩
  · dsimp only
    split_ifs
    · exact h1 _ _
    · exact zero_le_one
  · have h : ∃ p : Draw × Gate, finer D p.1 p.2 = finer D x m := ⟨(x, m), rfl⟩
    dsimp only
    rw [dif_pos h]
    exact hF _ _ _ _ h.choose_spec

/-- Such a function has nearly the same mean in the real and in the middle run. -/
theorem mean_wide {B : ℕ} (A : Mat) {D : Tops → Vec 6 (Finset ℤ)} (hD : ∀ a k, #(D a k) ≤ B) (F : Draw → Gate → ℝ≥0∞)
    (h1 : ∀ x m, F x m ≤ 1) (hF : ∀ x m x' m', finer D x m = finer D x' m' → F x m = F x' m') :
    (mean (realDraw A) fun x => mean (unif Gate) (F x)) ≤
        (mean middleDraw fun x => mean (unif Gate) (F x)) + .ofReal (wide B A) ∧
      (mean middleDraw fun x => mean (unif Gate) (F x)) ≤
        (mean (realDraw A) fun x => mean (unif Gate) (F x)) + .ofReal (wide B A) := by
  obtain ⟨φ, φ1, hφ⟩ := exists_of_finer D F h1 hF
  have e (draw : PMF Draw) : (mean draw fun x => mean (unif Gate) (F x)) = mean (finerLaw D draw) φ := by
    rw [mean_finerLaw]; simp only [hφ]
  have x1 := excess_le_ofReal (statDist_le_wide A hD)
  rw [e, e]
  exact ⟨(mean_le_add_excess _ _ φ1).trans (add_le_add le_rfl x1),
    (mean_le_add_excess _ _ φ1).trans (add_le_add le_rfl (excess_comm _ _ ▸ x1))⟩

/-! ## One coefficient -/

theorem both_ge (w : Fq) : -1 ≤ both w := by
  unfold both
  dsimp only
  split_ifs
  · exact le_rfl
  · exact (by norm_num : (-1 : ℤ) ≤ 0).trans (Int.natCast_nonneg _)

theorem both_eq_iff (w : Fq) : both w = -1 ↔ kappa w = -1 := by
  have := both_ge w
  unfold kappa
  omega

/-- The leak of a place of the low part is a function of `κ`. -/
theorem leak_of_kappa {w w' : Fq} (h : kappa w = kappa w') (e : ℤ) :
    leakAt (kindW w) (distW w) e = leakAt (kindW w') (distW w') e := by
  have d : distW w = distW w' := by unfold distW; rw [h]
  have k : kindW w = kindW w' := by unfold kindW; simp only [both_eq_iff, h, d]
  rw [d, k]

theorem far_of_kappa {w : Fq} (h1 : 512 ≤ kappa w) (h2 : kappa w ≤ G - 513) : kindW w = .far := by
  have d : 512 ≤ distW w ∨ distW w ≤ -513 := by unfold distW; simp only [G] at h2 ⊢; split_ifs <;> omega
  unfold kindW
  rw [if_neg (by rw [both_eq_iff]; omega), if_neg (by omega), if_neg (by omega)]

theorem leakAt_far (a a' e : ℤ) : leakAt .far a e = leakAt .far a' e := by simp [leakAt]

/-- The value at which the hint changes among passing values. -/
def cutAt (w1 : ZMod 16) (e' : ℤ) : ℤ := if 0 ≤ e' then e' else G + e' + (if w1 = 0 then 1 else 0)

/-- A place in doubt has its opened value in an interval of `R` values. -/
theorem cut_of_doubt {w1 : ZMod 16} {e' R V : ℤ} (h0 : 0 ≤ R) (h1 : 197 ≤ V) (h2 : V ≤ G - 197 + R)
    (h : Xor (Hints w1 e' (lowEnd R V)) (Hints w1 e' (highEnd V))) : cutAt w1 e' ≤ V ∧ V < cutAt w1 e' + R := by
  simp only [Xor, Hints, lowEnd, highEnd, cutAt, G] at h h2 ⊢
  split_ifs at h ⊢ <;> omega

/-- Outside this interval all passing values under one opened value hint alike. -/
theorem hints_of_not_cut {w1 : ZMod 16} {e' R V u u' : ℤ} (a1 : 197 ≤ u) (a2 : u ≤ G - 197) (b1 : 197 ≤ u')
    (b2 : u' ≤ G - 197) (c1 : V - R ≤ u) (c2 : u ≤ V) (d1 : V - R ≤ u') (d2 : u' ≤ V)
    (h : ¬ (cutAt w1 e' ≤ V ∧ V < cutAt w1 e' + R)) : Hints w1 e' u ↔ Hints w1 e' u' := by
  simp only [Hints, cutAt, G] at h a2 b2 ⊢
  split_ifs at h ⊢ <;> omega

/-! ## Two draws with one finer view -/

section Same
variable {D : Tops → Vec 6 (Finset ℤ)} {x x' : Draw} {m m' : Gate}

theorem tops_of_finer (h : finer D x m = finer D x' m') : tops x.2 = tops x'.2 := congrArg (·.2.1) h

theorem sum_of_finer (h : finer D x m = finer D x' m') (k : Fin (6 * 256)) :
    kappa (x.2 k) + (m k).val = kappa (x'.2 k) + (m' k).val := congrFun (congrArg (·.2.2.1) h) k

theorem leakY_of_finer (h : finer D x m = finer D x' m') (e : Vec 5 ℤ) : leakY x.1 e = leakY x'.1 e := by
  funext i
  have hi : (if kindY (x.1 i) = .far then none else some (x.1 i)) =
      if kindY (x'.1 i) = .far then none else some (x'.1 i) := congrFun (congrArg (·.1) h) i
  simp only [leakY]
  split_ifs at hi with h1 h2 h2
  · rw [h1, h2]; exact leakAt_far _ _ _
  · rw [Option.some.inj hi]

/-- At each place the masks agree, or the window is far and the value lies outside the named set. -/
theorem mask_of_finer (h : finer D x m = finer D x' m') (k : Fin (6 * 256)) :
    m k = m' k ∨ ((512 ≤ kappa (x.2 k) + (m k).val - 1023 ∧ kappa (x.2 k) + (m k).val ≤ G - 513) ∧
      kappa (x.2 k) + (m k).val ∉ D (tops x.2) k) := by
  have hk : (finer D x m).2.2.2 k = (finer D x' m').2.2.2 k := by rw [h]
  dsimp only [finer] at hk
  simp only [← sum_of_finer h k, ← tops_of_finer h] at hk
  by_cases c : ¬ (512 ≤ kappa (x.2 k) + (m k).val - 1023 ∧ kappa (x.2 k) + (m k).val ≤ G - 513) ∨
      kappa (x.2 k) + (m k).val ∈ D (tops x.2) k
  · rw [if_pos c, if_pos c] at hk
    exact .inl (Option.some.inj hk)
  · rw [not_or, not_not] at c
    exact .inr c

theorem leakW_of_finer (h : finer D x m = finer D x' m') (e : Vec 6 ℤ) : leakW x.2 e = leakW x'.2 e := by
  funext k
  have s := sum_of_finer h k
  simp only [leakW]
  rcases mask_of_finer h k with c | ⟨⟨c1, c2⟩, -⟩
  · rw [c] at s
    exact leak_of_kappa (add_right_cancel s) _
  · have b := (m k).2
    have b' := (m' k).2
    rw [far_of_kappa (w := x.2 k) (by omega) (by omega), far_of_kappa (w := x'.2 k) (by omega) (by omega)]
    exact leakAt_far _ _ _
end Same

/-- The values of `κ + m` at which a place may be in doubt, for the challenge `c`, the shift `e` and the named summands. -/
def cuts (B : ℕ) (t : Vec 6 Fq) (c : Tops → Chal) (e named : Tops → Vec 6 ℤ) : Tops → Vec 6 (Finset ℤ) := fun a k =>
  Ico (cutAt (a k) (scale (c a) (low t) k) - e a k - named a k) (cutAt (a k) (scale (c a) (low t) k) - e a k - named a k + B)

theorem card_cuts (B : ℕ) (t : Vec 6 Fq) (c : Tops → Chal) (e named : Tops → Vec 6 ℤ) (a : Tops) (k : Fin (6 * 256)) :
    #(cuts B t c e named a k) ≤ B := by
  rw [cuts, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]

theorem mem_cuts {B : ℕ} {t : Vec 6 Fq} {c : Tops → Chal} {e named : Tops → Vec 6 ℤ} {a : Tops} {k : Fin (6 * 256)} {O : ℤ} :
    O ∈ cuts B t c e named a k ↔ cutAt (a k) (scale (c a) (low t) k) ≤ O + e a k + named a k ∧
      O + e a k + named a k < cutAt (a k) (scale (c a) (low t) k) + B := by
  rw [cuts, mem_Ico]; omega
end ExactSeeds.Proof.One
