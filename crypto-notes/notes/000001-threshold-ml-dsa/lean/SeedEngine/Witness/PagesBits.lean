import SeedEngine.Keyed.Witness.Reads
import SeedEngine.Statement.Figures
import SeedEngine.Witness.Pages
/-! # Pages that are strings of bits

Some pages stand in the stream of the answer as they are. Each entry of the tuple reads one spare page as a number, modulo its
modulus. -/
noncomputable section
namespace SeedEngine.Witness.Pages
open Common Finset Function Classical Setting

section Near
variable {W W' A A' : Type} [Fintype W] [Nonempty W] [Fintype W'] [Nonempty W'] [Fintype A] [Nonempty A] [Fintype A'] [Nonempty A']

theorem near_congr (f : W → A) (g : W' → A') (d : W' ≃ W) (e : A ≃ A') (h : ∀ w, g w = e (f (d w))) :
    statDist ((unif W').map g) (unif A') ≤ statDist ((unif W).map f) (unif A) := by
  have : (unif W').map g = ((unif W).map f).map e := by
    rw [← unif_map_equiv d, PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext h)
  rw [this, ← unif_map_equiv e]
  exact statDist_map ..

theorem prod_near (f : W → A) (g : W' → A') : statDist ((unif (W × W')).map (Prod.map f g)) (unif (A × A')) ≤
    statDist ((unif W).map f) (unif A) + statDist ((unif W').map g) (unif A') := by
  have : (unif (W × W')).map (Prod.map f g) = ((unif W).map f).bind fun a => ((unif W').map g).map (a, ·) :=
    ext_mean fun φ => by simp only [mean_map, mean_unif_prod, mean_bind, Prod.map]
  rw [this, unif_prod]
  exact statDist_pair ..

theorem list_near (f : W → A) : ∀ n : ℕ,
    statDist ((unif (Fin n → W)).map (f ∘ ·)) (unif (Fin n → A)) ≤ n * statDist ((unif W).map f) (unif A)
  | 0 => by
    refine (near_congr id _ (.refl _) (Equiv.ofUnique _ _) fun _ => Subsingleton.elim _ _).trans ?_
    simp [PMF.map_id]
  | n + 1 => by
    refine (near_congr (Prod.map f (f ∘ ·)) _ (Fin.consEquiv fun _ => W).symm (Fin.consEquiv fun _ => A) fun w => ?_).trans
      ((prod_near ..).trans ?_)
    · exact funext (Fin.cases rfl fun _ => rfl)
    · have := list_near f n
      push_cast
      linarith

theorem pi_near (I : Type) [Fintype I] [DecidableEq I] (f : W → A) :
    statDist ((unif (I → W)).map (f ∘ ·)) (unif (I → A)) ≤ Fintype.card I * statDist ((unif W).map f) (unif A) :=
  (near_congr (f ∘ ·) _ ((Fintype.equivFin I).arrowCongr (.refl W)) ((Fintype.equivFin I).symm.arrowCongr (.refl A))
    fun w => funext fun i => by simp).trans (list_near f _)
end Near

/-- Strings of `L` bits. -/
abbrev Bits (L : ℕ) := Fin L → Fin 2

/-- The number that the bits write, modulo `m`. -/
def value {L : ℕ} (m : ℕ) (w : Bits L) : ZMod m := (finFunctionFinEquiv w).val

theorem value_near (L m : ℕ) [NeZero m] : statDist ((unif (Bits L)).map (value m)) (unif (ZMod m)) ≤ m / 2 ^ L := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  refine (near_congr _ _ finFunctionFinEquiv (ZMod.finEquiv m).toEquiv fun w => ?_).trans
    ((Keyed.Witness.mod_near (2 ^ L) m).trans_eq (by push_cast; rfl))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  rfl

theorem split_near {I S T U : Type} [Fintype I] [Fintype S] [Fintype T] [Fintype U] [Nonempty U] {L c : ℕ} (m m' : ℕ) [NeZero m]
    [NeZero m'] (pos : I ⊕ (S × T) ⊕ S ≃ Fin c) (d : (I → Bits L) ≃ U) :
    statDist ((unif (Fin c → Bits L)).map fun w => ((fun t ι => value m (w (pos (.inr (.inl (t, ι))))),
      fun t => value m' (w (pos (.inr (.inr t))))), d fun p => w (pos (.inl p)))) (unif (((S → T → ZMod m) × (S → ZMod m')) × U)) ≤
      Fintype.card S * Fintype.card T * (m / 2 ^ L) + Fintype.card S * (m' / 2 ^ L) := by
  refine (near_congr (Prod.map d (Prod.map (value m ∘ ·) (value m' ∘ ·))) _
    ((pos.symm.arrowCongr (.refl _)).trans ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      ((Equiv.refl _).prodCongr (Equiv.sumArrowEquivProdArrow _ _ _))))
    ((Equiv.prodComm _ _).trans (((Equiv.curry _ _ _).prodCongr (.refl _)).prodCongr (.refl _))) fun w => rfl).trans ?_
  refine (prod_near ..).trans ?_
  rw [unif_map_equiv, statDist_self, zero_add]
  refine (prod_near ..).trans ((add_le_add (pi_near (S × T) (value m)) (pi_near S (value m'))).trans ?_)
  rw [Fintype.card_prod, Nat.cast_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (value_near L m) (by positivity))
    (mul_le_mul_of_nonneg_left (value_near L m') (by positivity))

section Spare
variable (Z : Sizes) (n : Names) {L a c : ℕ} (pos : Fin a ⊕ ((Z.setting n).Sums × n.Tie) ⊕ (Z.setting n).Sums ≃ Fin c)
  (d : (Fin a → Bits L) ≃ n.Tail)

/-- Pages of `L` bits in the order `pos`: those of the stream, one for each weight, and one for each exponent. -/
def spare : (Z.setting n).Paging where
  Page := Bits L
  count := c
  read w := ((fun t ι => value q (w (pos (.inr (.inl (t, ι))))), fun t => value (Z.setting n).star (w (pos (.inr (.inr t))))),
    d fun p => w (pos (.inl p)))

theorem spare_near : (spare Z n pos d).Near ((9 * Fintype.card n.Tie + 9) * (2 ^ 256 / 2 ^ L)) := by
  have card : Fintype.card (Z.setting n).Sums = 9 := by simp
  have := @split_near _ _ _ _ _ _ _ _ _ L c q (Z.setting n).star _ (Z.setting n).starPos pos d
  rw [card] at this
  unfold Paging.Near
  refine (le_trans ?_ this).trans ?_
  · exact @near_congr _ _ _ _ (_) (_) (_) (_) (_) (_) (_) (_) _ _ (.refl _) (.refl _) fun _ => rfl
  rw [add_mul]
  push_cast
  gcongr <;> norm_num
end Spare

/-- A string of 23 bits is a residue, or it is refused from `q` on. -/
def string : Bits 23 ≃ ZMod q ⊕ Fin (2 ^ 23 - q) :=
  (finFunctionFinEquiv.trans (finCongr (by norm_num : 2 ^ 23 = q + (2 ^ 23 - q)))).trans
    (finSumFinEquiv.symm.trans ((ZMod.finEquiv q).toEquiv.sumCongr (.refl _)))

/-- Two pages of 92 bytes hold 64 strings of 23 bits. -/
def strings : (Fin 2 → Bits 736) ≃ names.Tail :=
  ((Equiv.curry _ _ _).symm.trans (((finProdFinEquiv.trans (finCongr (by norm_num : 2 * 736 = 64 * 23))).trans
    finProdFinEquiv.symm).arrowCongr (.refl _))).trans ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => string))

/-- **Pages of bits meet the premise at the sizes in use.** Take 47 pages of 92 bytes in any order: two for the stream, 36 for weights and
nine for exponents. The answer lies within `2⁻²⁶⁰` of uniform, and at `2¹²⁹` calls pages add less than `2⁻¹²⁹` in both worlds together. -/
theorem bits_met (Z : Sizes) : Nonempty (Fin 2 ⊕ ((Z.setting names).Sums × Fin 4) ⊕ (Z.setting names).Sums ≃ Fin 47) ∧
    (∀ pos : _ ≃ Fin 47, (spare Z names pos strings).Near (1 / 2 ^ 260)) ∧
    ∀ (N : Counts) (m : ℕ), N.hashes + N.steps + m ≤ 2 ^ 129 → 2 * (Z.setting names).pageCost N m (1 / 2 ^ 260) < 1 / 2 ^ 129 := by
  refine ⟨⟨Fintype.equivFinOfCardEq (by simp)⟩, fun pos => (spare_near Z names pos strings).trans ?_,
    fun N m h => cost_at_size _ (Z.setting_sizes _).2.2.2.1 N m h (by positivity) le_rfl⟩
  rw [Fintype.card_fin]
  set_option exponentiation.threshold 800 in norm_num

/-! ## The distance is not zero -/

open scoped ENNReal in
theorem card_dvd {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (f : α → β) (h : (unif α).map f = unif β) :
    Fintype.card β ∣ Fintype.card α := by
  obtain ⟨b⟩ := (inferInstance : Nonempty β)
  have e : ((unif α).map f) b = unif β b := by rw [h]
  rw [← mean_ind_eq, mean_map, mean_unif, unif_apply] at e
  have s : (∑ a, ind (f a = b) : ℝ≥0∞) = (#{a | f a = b} : ℕ) := by
    simp [ind]
  rw [s] at e
  have a0 : (Fintype.card α : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have b0 : (Fintype.card β : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e2 : ((#{a | f a = b} : ℕ) : ℝ≥0∞) * Fintype.card β = Fintype.card α := by
    rw [ENNReal.div_eq_inv_mul] at e
    calc _ = (Fintype.card α : ℝ≥0∞) * ((Fintype.card α : ℝ≥0∞)⁻¹ * (#{a | f a = b} : ℕ)) * Fintype.card β := by
          rw [← mul_assoc (Fintype.card α : ℝ≥0∞), ENNReal.mul_inv_cancel a0 (ENNReal.natCast_ne_top _), one_mul]
      _ = _ := by rw [e, mul_assoc, ENNReal.inv_mul_cancel b0 (ENNReal.natCast_ne_top _), mul_one]
  exact ⟨#{a | f a = b}, by rw [mul_comm]; exact_mod_cast e2.symm⟩

theorem three_dvd (G : Setting) (hs : G.Sized 256) : 3 ∣ Fintype.card G.Expansion := by
  obtain ⟨m, ⟨hm, -⟩, -⟩ := hs.odd
  have hsum : (G.modulus m).sums = 9 := by rw [hm]
  have ne : Nonempty G.Sums := ⟨⟨m, ⟨0, by omega⟩⟩⟩
  rw [Fintype.card_prod]
  refine Dvd.dvd.mul_left ?_ _
  rw [Fintype.card_fun, ZMod.card, hs.star]
  refine Dvd.dvd.pow ?_ Fintype.card_ne_zero
  set_option exponentiation.threshold 300 in norm_num

theorem not_three (k : ℕ) : ¬ 3 ∣ 2 ^ k := fun h => by
  have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h); omega

/-- **Pages of bits never give an exactly uniform answer** at the sizes of `AtSize`, since 3 divides the number of tuples. -/
theorem bits_not_exact (G : Setting) (hs : G.Sized 256) (Y : G.Paging) (k : ℕ) (hk : Fintype.card Y.Page = 2 ^ k) : ¬ Y.Near 0 := by
  intro h
  have e := statDist_eq_zero.1 (le_antisymm h (statDist_nonneg _ _))
  have d := card_dvd _ e
  rw [Fintype.card_prod, Fintype.card_fun, hk, ← pow_mul] at d
  exact not_three _ ((three_dvd G hs).trans ((Dvd.intro _ rfl).trans d))

/-- **A program that reads a stream of bits alone, and never the tuple, has no shape** at these sizes. -/
theorem bits_unfair (G : Setting) [G.Chosen] (hs : G.Sized 256) (k : ℕ) (hk : Fintype.card G.Tail = 2 ^ k) (P : G.Program)
    (g : G.Tail → G.Expansion) (hg : P.expand true = fun x => g x.2) (X : G.Profile) : ¬ P.Shape X := by
  intro h
  have e : (unif G.Tail).map g = unif G.Expansion := by
    rw [← h.fair.2 true, hg]
    exact ext_mean fun φ => by simp [mean_map, mean_unif_prod]
  have d := card_dvd _ e
  rw [hk] at d
  exact not_three _ ((three_dvd G hs).trans d)

end SeedEngine.Witness.Pages
