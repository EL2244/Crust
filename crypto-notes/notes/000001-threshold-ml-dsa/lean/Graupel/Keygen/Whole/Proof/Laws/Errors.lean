import Graupel.Keygen.Whole.Proof.Laws.ErrorsTools
import Graupel.Keygen.Whole.Proof.Groups
/-! # Key generation: the projections drawn first, the errors split and the two limbs merged -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common Common.Lattice Common.Gauss Matrix
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk places group indep

namespace PerGroup
variable (P : Public)
/-! ## The places of a group's errors -/
def place : Fin 4 × Fin 15360 ≃ Fin 61440 where
  toFun x := ⟨15360 * x.1 + x.2, by omega⟩
  invFun j := (⟨j / 15360, by omega⟩, ⟨j % 15360, by omega⟩)
  left_inv x := Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega))
  right_inv j := Fin.ext (by simp only; omega)

theorem onParts_mulVec (x : Fin 4 × Fin 15360 → ℝ) (r : Fin 512) :
    (P.onParts *ᵥ x) r = ∑ j : Fin 61440, entry P.bits r j * x (place.symm j) := by
  rw [mulVec, dotProduct]
  exact Fintype.sum_equiv place _ _ fun j => by rw [place.symm_apply_apply]; rfl

theorem stretch (h : Stretch P.bits 61440 208) (x : Fin 4 × Fin 15360 → ℝ) :
    ∑ r, (P.onParts *ᵥ x) r ^ 2 ≤ 208 ^ 2 * ∑ i, x i ^ 2 := by
  rw [← place.symm.sum_comp fun i => x i ^ 2, funext (onParts_mulVec P x)]
  exact h fun j => x (place.symm j)

theorem image_flat (z : Fin 4 × Fin 15360 → ℤ) (r : Fin 512) :
    (Projection.image P.bits (flat fun a k => z (a, k)) 0 r : ℝ) = (P.onParts *ᵥ fun i => (z i : ℝ)) r := by
  rw [onParts_mulVec, Projection.image, Pi.zero_apply, add_zero, Int.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Int.cast_mul, entry, show Fin.ofNat 61440 j.val = j from Fin.ext (Nat.mod_eq_of_lt j.isLt)]
  rfl

/-! ## One group -/
/-- The width of the masks of a group's projection. -/
abbrev hard (g : Group) : ℝ := maskHard (.ofNat _ (512 * g.number))
theorem maskHard_eq {i : Fin 28672} {b : ℕ} (h : i.val / 512 = b) :
    maskHard i = if b < 51 then 965 else if b < 54 then 60700 else if b = 54 then 180000 else 90600 := h ▸ rfl
theorem hard_block (g : Group) : (Fin.ofNat 28672 (512 * g.number)).val / 512 = g.number := by
  have := Groups.number_lt g
  rw [Fin.val_ofNat]; omega
theorem hard_long {g : Group} (h : ¬ g.Seed) : hard g = 965 := by
  rw [hard, maskHard_eq (hard_block g), if_pos (not_le.1 h)]
theorem hard_seed {g : Group} (h : g.Seed) : hard g = 60700 := by
  rw [hard, maskHard_eq (hard_block g), if_neg (not_lt.2 h), if_pos (Groups.number_lt g)]

/-- The errors of a group and their projection under its mask, in the order of the protocol and with the projection first. -/
def old (g : Group) : PMF (Parts × (Fin 512 → ℤ)) :=
  (partsOf (gauss (errorWidth g))).bind fun e => (indep fun _ : Fin 512 => gauss (hard g)).map fun m =>
    (e, Projection.image P.bits (flat e) m)
def new (g : Group) : PMF (Parts × (Fin 512 → ℤ)) :=
  (hinted (fun _ => errorWidth g) (fun _ => hard g) P.onParts 0).bind fun y => (splitErrors P g y.2).map (·, y.1)

/-- The hint is drawn first, and then any law near the Gaussian given the hint may follow. -/
theorem old_le (hints : Hints) (narrow : Stretch P.bits 61440 208) (g : Group) {d : ℝ} {k : ℝ≥0∞}
    (hσ : 2 ≤ errorWidth g) (hτ : 2 ≤ hard g) (hd : 2 ≤ d) (room : 1 / errorWidth g ^ 2 + 208 ^ 2 / hard g ^ 2 ≤ 1 / d ^ 2)
    (split : Good (groupPrecision P g) (fun _ => d) → ∀ c,
      RatioLe k ((gaussMat (groupPrecision P g) c).map fun u a k => u (a, k)) (splitErrors P g c)) :
    RatioLe (.ofReal (Real.exp (unit / 1000)) * k) (old P g) (new P g) := by
  have below := below_precision (stretch P narrow) room
  obtain ⟨pd, first⟩ := hints _ _ (fun _ => errorWidth g) (fun _ => d) 0 (fun _ => hard g) 0 P.onParts
    (fun _ => by linarith) (fun _ => by linarith) (fun _ => by linarith) below
  have good : Good (groupPrecision P g) fun _ => d := ⟨pd, below, fun _ => by linarith⟩
  have second := first.map fun y => ((fun a k => y.1 (a, k), y.2) : Parts × (Fin 512 → ℤ))
  have third : RatioLe k ((hinted (fun _ => errorWidth g) (fun _ => hard g) P.onParts 0).bind fun y =>
      ((gaussMat (groupPrecision P g) y.2).map fun u a k => u (a, k)).map (·, y.1)) (new P g) :=
    RatioLe.bind_right _ fun y _ => (split good y.2).map _
  refine RatioLe.trans (RatioLe.mono (k := .ofReal (loss (fun _ : Fin 4 × Fin 15360 => errorWidth g) *
    loss (fun _ : Fin 512 => hard g) * loss fun _ : Fin 4 × Fin 15360 => d)) ?_ ?_) third
  · convert second using 1
    · refine ext_mean fun G => ?_
      simp only [old, partsOf_eq, mean_bind, mean_bind', mean_map, mean_pure', Pi.zero_apply, sub_zero, add_zero]
      refine congrArg _ (funext fun z => ?_)
      rw [← funext (image_flat P z), mean_indep_centre (by linarith)]
      refine congrArg _ (funext fun m => congrArg G (Prod.ext rfl (funext fun r => ?_)))
      simp only [Projection.image, Pi.zero_apply, add_zero]
      exact add_comm _ _
    · refine ext_mean fun G => ?_
      simp only [groupPrecision, mean_bind, mean_bind', mean_map, mean_pure', zero_add]
  · have l1 := loss_le_unit (ι := Fin 4 × Fin 15360) (by norm_num) (delta_wide hσ)
    have l2 := loss_le_unit (ι := Fin 512) (by norm_num) (delta_wide hτ)
    have l3 := loss_le_unit (ι := Fin 4 × Fin 15360) (by norm_num) (delta_wide hd)
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul (mul_le_mul l1 l2 (loss_pos fun _ => by linarith).le (Real.exp_pos _).le) l3
      (loss_pos fun _ => by linarith).le (by positivity)).trans ?_)
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    have := unit_pos
    push_cast
    linarith

theorem long_le (hints : Hints) (splits : Splits) (narrow : Stretch P.bits 61440 208) {g : Group} (h : ¬ g.Seed) :
    RatioLe (.ofReal (Real.exp (unit / 60))) (old P g) (new P g) := by
  have e : errorWidth g = √25.92 := if_neg h
  have all := old_le P hints narrow g (d := 3.4291) (k := .ofReal (loss (fun _ : Fin 4 × Fin 15360 => 1.15) *
      loss fun _ : Fin 4 × Fin 15360 => 1.23)) (e ▸ Real.le_sqrt_of_sq_le (by norm_num)) (by rw [hard_long h]; norm_num)
    (by norm_num) (by rw [e, hard_long h, Real.sq_sqrt (by norm_num)]; norm_num) fun good c => by
      have one := (splits _ _ _ (fun _ => 3.2) (fun _ => 1.15) (fun _ => 1.23) 0 c good fun _ => by norm_num).map
        fun u a k => u (a, k)
      rw [zero_add] at one
      convert one using 1
      refine ext_mean fun G => ?_
      simp only [splitErrors, if_neg h, conv, partsOf_eq, mean_bind', mean_map, mean_pure', Pi.zero_apply]
      rw [mean_comm]
      refine congrArg _ (funext fun a => congrArg _ (funext fun u => congrArg G (funext₂ fun i k => ?_)))
      exact add_comm (u (i, k)) (a (i, k))
  refine all.mono ?_
  have l1 := loss_le_unit (ι := Fin 4 × Fin 15360) (w := 1.15) (by norm_num) (delta_le_unit 23 (by norm_num) (by norm_num))
  have l2 := loss_le_unit (ι := Fin 4 × Fin 15360) (w := 1.23) (by norm_num) (delta_le_unit 28 (by norm_num) (by norm_num))
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (mul_le_mul l1 l2 (loss_pos fun _ => by norm_num).le
    (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have := unit_pos
  push_cast
  linarith

theorem seed_le (hints : Hints) (seeds : SplitsSeeds) (narrow : Stretch P.bits 61440 208) {g : Group} (h : g.Seed) :
    RatioLe (.ofReal (Real.exp (unit / 60))) (old P g) (new P g) := by
  have e : errorWidth g = 13.2 * √585 := by
    rw [errorWidth, if_pos h, width, chainDeviation]
    norm_num [List.range', chainWeight]
  have all := old_le P hints narrow g (d := 215.39) (k := .ofReal (Real.exp (2 ^ (-19.5 : ℝ))))
    (by rw [e]; linarith [Real.le_sqrt_of_sq_le (show (1 : ℝ) ^ 2 ≤ 585 by norm_num)]) (by rw [hard_seed h]; norm_num)
    (by norm_num) (by rw [e, hard_seed h, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num) fun good c => by
      rw [splitErrors, if_pos h]
      exact seeds _ c good.pd good.below
  refine all.mono ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, show (-19.5 : ℝ) = -(13.5 + (6 : ℕ)) by norm_num, unit_div]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have := unit_pos
  linarith

/-! ## The masks by groups and limbs -/
def slot : (Group × Fin 512) ⊕ Fin 512 ⊕ Fin 512 → Fin 28672
  | .inl (g, r) => ⟨512 * g.number + r, by have := Groups.number_lt g; omega⟩
  | .inr (.inl r) => ⟨512 * 54 + r, by omega⟩
  | .inr (.inr r) => ⟨512 * 55 + r, by omega⟩
theorem slot_bijective : Bijective slot := by
  refine ⟨fun x y h => ?_, fun i => ?_⟩
  · have e := congrArg Fin.val h
    rcases x with ⟨g, r⟩ | r | r <;> rcases y with ⟨g', r'⟩ | r' | r' <;> simp only [slot] at e
    · rw [Groups.number_injective (show g.number = g'.number by omega), Fin.ext (show r.val = r'.val by omega)]
    all_goals
      (try have := Groups.number_lt g); (try have := Groups.number_lt g')
      first | (exfalso; omega) | rw [Fin.ext (show r.val = r'.val by omega)]
  · by_cases h : i.val / 512 < 54
    · obtain ⟨g, e⟩ := Groups.number_surjective h
      exact ⟨.inl (g, ⟨i % 512, by omega⟩), Fin.ext (by simp only [slot]; omega)⟩
    by_cases h' : i.val / 512 = 54
    · exact ⟨.inr (.inl ⟨i % 512, by omega⟩), Fin.ext (by simp only [slot]; omega)⟩
    · exact ⟨.inr (.inr ⟨i % 512, by omega⟩), Fin.ext (by simp only [slot]; omega)⟩

theorem sum_pick (m : Fin 28672 → ℤ) (b : Fin 55) (r : Fin 512) : ∑ i, layout.pick b r i * m i =
    (group b).elim (m (slot (.inr (.inl r))) + 2 ^ 16 * m (slot (.inr (.inr r)))) fun g => m (slot (.inl (g, r))) := by
  rw [sum_two (i₀ := ⟨512 * b + r, by omega⟩) (i₁ := ⟨512 * 55 + r, by omega⟩) (fun h => by have := congrArg Fin.val h; simp only at this; omega)
    (b.val = 54) (2 ^ 16) m (layout.pick b r) (if_pos rfl) ((if_neg (by simp only; omega)).trans (by simp only [and_true]))
    fun i h₀ h₁ => (if_neg fun e => h₀ (Fin.ext e)).trans (if_neg fun e => h₁ (Fin.ext e.2))]
  cases h : group b with
  | none =>
    obtain rfl := Groups.group_fin_eq_none.1 h
    rfl
  | some g =>
    have e := Groups.group_eq_some.1 h
    have := Groups.number_lt g
    rw [if_neg (by omega), add_zero]
    exact congrArg m (Fin.ext (by simp only [slot, e]))

/-! ## The whole -/
/-- The errors and projections of all groups, and the tie's mask. -/
abbrev Core := (Group → Parts × (Fin 512 → ℤ)) × (Fin 512 → ℤ)
def both (p : Group → PMF (Parts × (Fin 512 → ℤ))) (q : PMF (Fin 512 → ℤ)) : PMF Core := (indep p).bind fun x => q.map (x, ·)
def around (core : PMF Core) : PMF Masked :=
  (hinted maskWidth maskNoise P.onMasks 0).bind fun y => (rest (precision maskWidth maskNoise P.onMasks) maskHard y.2).bind fun m' =>
    (gaussVec fun _ : Digit => √(wide ^ 2 - 2 ^ 68)).bind fun n => core.map fun x : Core =>
      ⟨fun b r => (group b).elim x.2 (fun g => (x.1 g).2) r + ∑ i, layout.pick b r i * m' i, fun r => y.1 (.inl r),
        fun d => y.1 (.inr d) + n d, fun g => (x.1 g).1⟩

theorem mean_old (G : (Group → Parts × (Fin 512 → ℤ)) → ℝ≥0∞) : mean (indep (old P)) G = mean errorsExact fun e =>
    mean (indep fun g => indep fun _ : Fin 512 => gauss (hard g)) fun m => G fun g => (e g, Projection.image P.bits (flat (e g)) (m g)) :=
  (mean_indep_bind _ _ G).trans (congrArg _ (funext fun _ => mean_indep_map _ _ G))
theorem mean_new (G : (Group → Parts × (Fin 512 → ℤ)) → ℝ≥0∞) : mean (indep (new P)) G =
    mean (indep fun g : Group => hinted (fun _ => errorWidth g) (fun _ => hard g) P.onParts 0) fun y =>
      mean (indep fun g => splitErrors P g (y g).2) fun e => G fun g => (e g, (y g).1) :=
  (mean_indep_bind _ _ G).trans (congrArg _ (funext fun _ => mean_indep_map _ _ G))

/-- The masks are 512 values for each group and two limbs, all independent. -/
theorem mean_masks (G : (Group → Fin 512 → ℤ) → (Fin 512 → ℤ) → (Fin 512 → ℤ) → ℝ≥0∞) :
    mean (gaussVec maskHard) (fun m => G (fun g r => m (slot (.inl (g, r)))) (fun r => m (slot (.inr (.inl r))))
      fun r => m (slot (.inr (.inr r)))) =
    mean (indep fun g => indep fun _ : Fin 512 => gauss (hard g)) fun a => mean (indep fun _ : Fin 512 => gauss 180000) fun lo =>
      mean (indep fun _ : Fin 512 => gauss 90600) (G a lo) := by
  have h₁ (g : Group) (r : Fin 512) : maskHard (slot (.inl (g, r))) = hard g :=
    (maskHard_eq (b := g.number) (by simp only [slot]; omega)).trans (maskHard_eq (hard_block g)).symm
  have h₂ (r : Fin 512) : maskHard (slot (.inr (.inl r))) = 180000 := maskHard_eq (b := 54) (by simp only [slot]; omega)
  have h₃ (r : Fin 512) : maskHard (slot (.inr (.inr r))) = 90600 := maskHard_eq (b := 55) (by simp only [slot]; omega)
  refine (mean_indep_blocks (Equiv.ofBijective slot slot_bijective) (fun i => gauss (maskHard i)) G).trans ?_
  simp only [Equiv.ofBijective_apply, h₁, h₂, h₃]

theorem shown_eq (m m' : Fin 28672 → ℤ) (e : Errors) (b : Fin 55) (r : Fin 512) :
    Projection.image P.bits ((group b).elim 0 fun g => flat (e g)) (fun r => ∑ i, layout.pick b r i * (m + m') i) r =
      (group b).elim (fun r => m (slot (.inr (.inl r))) + 2 ^ 16 * m (slot (.inr (.inr r))))
        (fun g => Projection.image P.bits (flat (e g)) fun r => m (slot (.inl (g, r)))) r + ∑ i, layout.pick b r i * m' i := by
  rw [Projection.image, sum_congr rfl fun i _ => (congrArg _ (Pi.add_apply m m' i)).trans (mul_add _ _ _), sum_add_distrib, sum_pick m,
    ← add_assoc]
  cases group b with
  | none => rw [Option.elim_none, Option.elim_none, Option.elim_none, sum_eq_zero fun i _ => mul_zero _, zero_add]
  | some g => rw [Option.elim_some, Option.elim_some, Option.elim_some, Projection.image]

theorem second_eq : maskedSecond P = around P (both (old P) ((indep fun _ : Fin 512 => gauss 180000).bind fun lo =>
    (indep fun _ : Fin 512 => gauss 90600).map fun hi r => lo r + 2 ^ 16 * hi r)) := ext_mean fun G => by
  simp only [maskedSecond, around, both, mean_old, mean_bind', mean_bind, mean_pure', mean_map]
  refine congrArg _ (funext fun y => congrArg _ (funext fun m' => ?_))
  rw [mean_comm]
  refine congrArg _ (funext fun n => ?_)
  rw [mean_comm]
  refine congrArg _ (funext fun e => ?_)
  rw [← mean_masks]
  exact congrArg _ (funext fun m => congrArg (fun s => G ⟨s, fun r => y.1 (.inl r), fun d => y.1 (.inr d) + n d, e⟩)
    (funext₂ (shown_eq P m m' e)))

theorem third_eq : maskedThird P 0 0 = around P (both (new P) (indep fun _ => gauss tieWidth)) := ext_mean fun G => by
  simp only [maskedThird, around, both, mean_new, gaussVec, mean_bind', mean_bind, mean_pure', mean_map, Pi.zero_apply]
  refine congrArg _ (funext fun y => congrArg _ (funext fun m' => ?_))
  symm
  rw [mean_comm]
  refine congrArg _ (funext fun e => ?_)
  rw [mean_comm]
  refine congrArg _ (funext fun e' => ?_)
  rw [mean_comm]
end PerGroup
open PerGroup

theorem onErrors : Hints → Splits → SplitsSeeds → OnErrors := by
  intro hints splits seeds P narrow
  have each (g : Group) : RatioLe (.ofReal (Real.exp (unit / 60))) (old P g) (new P g) := by
    by_cases h : g.Seed
    exacts [seed_le P hints seeds narrow.1 h, long_le P hints splits narrow.1 h]
  rw [second_eq, third_eq]
  refine RatioLe.bind_right _ fun y _ => RatioLe.bind_right _ fun m' _ => RatioLe.bind_right _ fun n _ => RatioLe.map ?_ _
  refine ((ratioLe_indep each).bind fun x _ => limbs.map _).mono ?_
  rw [Groups.card_group, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_nat_mul,
    ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by push_cast; rw [← unit]; linarith))
end Graupel.Keygen.Whole
