import Glaze.Families.Proof.Run
import Glaze.Lasting.Proof.ColumnsChoice
import Common.Tools.Prog
import Common.OracleGames.Proof.RuleTop
import Common.OracleGames.Proof.SearchTop
import Quantum.Proof.SearchTop

/-! # The union over parties, stores and families -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Glaze.Families

open Common Finset Glaze.Lasting MeasureTheory
open scoped Classical ENNReal

/-- A bound by a finite sum of means that holds at each fixed oracle holds for drawn oracles. -/
theorem averaged_sum {Z α β ι : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (p : Prog Z V α)
    (φ : α → ℝ≥0∞) (T : Finset ι) (c : ι → ℝ≥0∞) (p' : ι → Prog Z V β) (φ' : β → ℝ≥0∞)
    (h : ∀ g, mean (fixed g p) φ ≤ ∑ i ∈ T, c i * mean (fixed g (p' i)) φ') :
    mean (lazy ν p fun _ => none) φ ≤ ∑ i ∈ T, c i * mean (lazy ν (p' i) fun _ => none) φ' := by
  let : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  have m (i) := (measurable_fixed (p' i) φ').comp (measurable_cover fun _ => none)
  simp only [← avg_eq_mean, lazy_eq_integral]
  refine (lintegral_mono fun g => h _).trans_eq ?_
  exact (lintegral_finsetSum _ fun i _ => (m i).const_mul _).trans (sum_congr rfl fun i _ => lintegral_const_mul _ (m i))

theorem mean_true (p : PMF Bool) : mean p (fun b => Common.ind (b = true)) = p true := mean_ind_eq p true

theorem mean_seq {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) (φ : β → ℝ≥0∞) :
    mean (fixed g (p >>= f)) φ = mean (fixed g p) fun a => mean (fixed g (f a)) φ := by
  rw [bind_eq, fixed_bind', mean_bind]

theorem mean_draw {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z) (p : PMF α) (f : α → Prog Z V β) (φ : β → ℝ≥0∞) :
    mean (fixed g (sample p >>= f)) φ = mean p fun a => mean (fixed g (f a)) φ := mean_bind _ _ _

/-- The set that a program with no draw returns on fixed oracles. -/
def valueAt {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) : Prog Z V (Set α) → Set α
  | .ret a => a
  | .draw .. => ∅
  | .ask z k => valueAt g (k (g z))

theorem fixed_value {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) {p : Prog Z V (Set α)} (h : NoDraw p) :
    fixed g p = .pure (valueAt g p) := by
  induction p with
  | ret a => rfl
  | draw p f ih => exact h.elim
  | ask z f ih => exact ih _ (h _)

theorem fixed_anyM {Z β : Type} {V : Z → Type} (g : (z : Z) → V z) (f : β → Prog Z V Bool) (P : β → Prop)
    (h : ∀ b, fixed g (f b) = .pure (decide (P b))) (l : List β) :
    mean (fixed g (l.anyM f)) (fun b => Common.ind (b = true)) = Common.ind (∃ b ∈ l, P b) := by
  induction l with
  | nil => simp [List.anyM, show fixed g (pure false : Prog Z V Bool) = .pure false from rfl]
  | cons a l ih =>
    rw [List.anyM, bind_eq, fixed_bind', h, PMF.pure_bind]
    by_cases e : P a
    · rw [decide_eq_true e, Common.ind_pos ⟨a, List.mem_cons_self, e⟩]
      exact (mean_pure _ _).trans (Common.ind_pos rfl)
    · rw [decide_eq_false e]
      exact ih.trans (ind_congr (by simp [e]))

variable {N : Size} {W X Z : Type} {V : Z → Type} {Y : X → Type} (Γ : Table N W V Y)

/-- A party, a store or all stores, and a family. -/
abbrev Index (N : Size) := Fin N.m × Option (Fin N.R) × N.Family

def Index.cols (i : Index N) : N.Pair → Finset (Fin N.n) := fun p => if p.1.1 = i.1 ∧ some p.1.2 = i.2.1 then i.2.2 p.2 else ∅
def Index.sel (i : Index N) (h : Fin N.m) (_ : X) : Prop := h = i.1
def Index.good (i : Index N) (e : (Fin N.R × N.Family) × Record N Y) : Prop :=
  e.1.2 = i.2.2 ∧ e.2.1 = i.1 ∧ ∀ r ∈ i.2.1, e.1.1 = r
def Index.rare : Index N → W → (x : X) → Prog Z V (Set (Y x))
  | (h, some r, J) => Γ.rare h r J
  | (h, none, J) => if e : Nonempty (Fin N.R) then Γ.rare h e.some J else fun _ _ => .ret ∅

theorem rare_ok {ε : ℝ} (hΓ : Γ.Rare ε) : ∀ i : Index N, Search.Game.Ok ⟨Γ.ω, Γ.ν, Γ.μ, i.rare Γ⟩ fun _ => .ofReal ε
  | (h, some r, J) => hΓ h r J
  | (h, none, J) => by
    unfold Index.rare
    split_ifs
    exacts [hΓ _ _ _, fun _ _ => ⟨trivial, (measure_empty (μ := PMF.toOuterMeasure _)).trans_le zero_le⟩]

theorem serves (i : Index N) : Serves (Y := Y) i.cols i.sel i.good := by
  rintro s h r S e c rfl ⟨e1, e2, e3⟩
  dsimp only at e1 e2 e3
  have key (p : N.Pair) (hp : p.1.1 = i.1 ∧ some p.1.2 = i.2.1) : p = ((e.1, r), p.2) :=
    Prod.ext (Prod.ext (hp.1.trans e2.symm) (e3 _ hp.2.symm).symm) rfl
  refine ⟨e2, fun p => ?_, fun p hp => ?_⟩
  · unfold Index.cols
    split_ifs with hp
    · rw [← e1, key p hp]
      dsimp only [family]
      split_ifs
      exacts [subset_rfl, empty_subset _]
    · exact empty_subset _
  · unfold Index.cols at hp
    split_ifs at hp with h'
    · rw [← e1] at hp
      dsimp only [family] at hp
      split_ifs at hp with hj
      · rw [key p h']; exact c _ hj
      · exact absurd hp not_nonempty_empty
    · exact absurd hp not_nonempty_empty

/-- The empty family serves all stores at once, and each other family serves one. -/
def indices (N : Size) : Finset (Index N) :=
  univ ×ˢ (insert (none, fun _ => ∅) (univ.map ⟨some, Option.some_injective _⟩ ×ˢ univ.erase fun _ => ∅))

theorem exists_index (one : Γ.OneSet) (e : (Fin N.R × N.Family) × Record N Y) :
    ∃ i ∈ indices N, i.good e ∧ i.rare Γ = Γ.rare e.2.1 e.1.1 e.1.2 := by
  by_cases h : e.1.2 = fun _ => ∅
  · exact ⟨(e.2.1, none, fun _ => ∅), by simp [indices], ⟨h, rfl, by simp⟩, (dif_pos ⟨e.1.1⟩).trans (by rw [h]; exact one _ _ _)⟩
  · exact ⟨(e.2.1, some e.1.1, e.1.2), by simp [indices, h], ⟨rfl, rfl, by simp⟩, rfl⟩

/-- The share of a cell in which all columns are known. -/
theorem least_le (J : N.Pair → Finset (Fin N.n)) : (least J : ℝ≥0∞) =
    Fintype.card (N.Pair → N.Row) * ∏ p, ((2 ^ N.b : ℝ≥0∞)⁻¹) ^ #(J p) := by
  rw [← card_univ, ← cell_univ J, card_cell, least]
  push_cast
  rw [← prod_mul_distrib]
  refine prod_congr (by congr) fun p _ => ?_
  rw [← prod_const, ← prod_ite_mem_eq (s := J p), ← prod_mul_distrib]
  refine prod_congr rfl fun c _ => ?_
  split_ifs
  · rw [card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ENNReal.mul_inv_cancel (by simp) (by simp)]
  · simp

/-- The weight of an index. -/
def Index.weight (i : Index N) : ℝ≥0∞ := ∏ p, ((2 ^ N.b : ℝ≥0∞)⁻¹) ^ #(i.cols p)

theorem weight_none (h : Fin N.m) (J : N.Family) : Index.weight (h, none, J) = 1 := by simp [Index.weight, Index.cols]

theorem weight_some (h : Fin N.m) (r : Fin N.R) (J : N.Family) :
    Index.weight (h, some r, J) = ∏ j, ((2 ^ N.b : ℝ≥0∞)⁻¹) ^ #(J j) := by
  rw [Index.weight, Fintype.prod_prod_type, prod_eq_single (h, r) (fun a _ ha => prod_eq_one fun j _ => ?_) (by simp)]
  · simp [Index.cols]
  · rw [Index.cols, if_neg fun c => ha (Prod.ext c.1 (Option.some.inj c.2))]; simp

theorem sum_weight (N : Size) : ∑ i ∈ indices N, i.weight = .ofReal N.phi := by
  have θ : ∑ J : N.Family, ∏ j, ((2 ^ N.b : ℝ≥0∞)⁻¹) ^ #(J j) = .ofReal (theta N.n N.b ^ N.f) := by
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun _ (A : Finset (Fin N.n)) => ((2 ^ N.b : ℝ≥0∞)⁻¹) ^ #A,
      prod_const, card_univ, Fintype.card_fin, ENNReal.ofReal_pow (zero_le_one.trans (one_le_theta _ _))]
    congr 1
    have := Fintype.sum_pow_mul_eq_add_pow (Fin N.n) ((2 ^ N.b : ℝ≥0∞)⁻¹) 1
    simp only [one_pow, mul_one, Fintype.card_fin] at this
    rw [this, theta, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one (by positivity), add_comm,
      ENNReal.ofReal_one, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat]
  have h1 : 1 ≤ theta N.n N.b ^ N.f := one_le_pow₀ (one_le_theta _ _)
  have θ' : ∑ J ∈ (univ : Finset N.Family).erase fun _ => ∅, ∏ j, ((2 ^ N.b : ℝ≥0∞)⁻¹) ^ #(J j) =
      .ofReal (theta N.n N.b ^ N.f - 1) := by
    rw [← add_sum_erase _ _ (mem_univ fun _ => ∅)] at θ
    rw [ENNReal.ofReal_sub _ zero_le_one, ← θ, ENNReal.ofReal_one]
    simp only [card_empty, pow_zero, prod_const_one]
    exact (ENNReal.add_sub_cancel_left ENNReal.one_ne_top).symm
  rw [indices, sum_product]
  simp only [sum_insert (show ((none, fun _ => ∅) : Option (Fin N.R) × N.Family) ∉
    univ.map ⟨some, Option.some_injective _⟩ ×ˢ univ.erase fun _ => ∅ by simp), sum_product, sum_map,
    Function.Embedding.coeFn_mk, weight_none, weight_some, θ', sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Size.phi, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_add zero_le_one (by have := sub_nonneg.2 h1; positivity),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_one]

/-- The run of the game Search for one index and one value of the digits off the family. -/
def searched (A : Player N W V Y) (i : Index N × (N.Pair → N.Row)) : Prog (Z ⊕ X) (Search.Both V Y) Bool := do
  let w ← sample Γ.ω; let r ← ((fun _ => ()) <$> (relay i.1.cols i.1.sel w i.2).run A).serve Search.answer []
  r.2.anyM fun y => (fun B => decide (y.2 ∈ B)) <$> Search.others (i.1.rare Γ w y.1)

theorem at_fixed {ε : ℝ} (hΓ : Γ.Rare ε) (one : Γ.OneSet) (A : Player N W V Y) (g : (c : Z ⊕ X) → Search.Both V Y c) :
    mean (fixed g (do
      let w ← sample Γ.ω; let Δ ← sample (unif _); let r ← A.serve (host w Δ) ⟨start, [], []⟩
      r.2.joined.anyM fun e => (fun B => decide (e.2.2.2 ∈ B)) <$> Search.others (Γ.rare e.2.1 e.1.1 e.1.2 w e.2.2.1)))
      (fun b => Common.ind (b = true)) ≤
    ∑ i ∈ indices N ×ˢ univ, i.1.weight / Fintype.card (N.Pair → N.Row) *
      mean (fixed g (searched Γ A i)) fun b => Common.ind (b = true) := by
  let B (ρ : W → (x : X) → Prog Z V (Set (Y x))) (w x) := valueAt g (Search.others (Y := Y) (ρ w x))
  have test {ρ : W → (x : X) → Prog Z V (Set (Y x))} (hρ : Search.Game.Ok ⟨Γ.ω, Γ.ν, Γ.μ, ρ⟩ fun _ => .ofReal ε) (w x) (y : Y x) :
      fixed g ((fun B => decide (y ∈ B)) <$> Search.others (ρ w x)) = .pure (decide (y ∈ B ρ w x)) := by
    refine (fixed_bind' g _ _).trans ?_
    rw [fixed_value g (Search.noDraw_others (Y := Y) (hρ w x).1), PMF.pure_bind]; rfl
  have right (i : Index N × (N.Pair → N.Row)) : mean (fixed g (searched Γ A i)) (fun b => Common.ind (b = true)) =
      mean Γ.ω fun w => side i.1.cols i.1.sel w g (fun l => Common.ind (Found (B (i.1.rare Γ) w) l)) i.2 A start [] := by
    rw [searched, mean_draw]
    refine congrArg _ (funext fun w => ?_)
    rw [mean_seq]
    refine (congrArg _ (funext fun r => fixed_anyM g _ _ (fun y : (x : X) × Y x => test (rare_ok Γ hΓ i.1) w y.1 y.2) _)).trans ?_
    rw [Relay.run_eq, serve_map]
    exact (mean_seq g _ _ _).trans (congrArg _ (funext fun r => mean_pure _ _))
  simp only [right, ← mean_mul]
  rw [← mean_sum]
  rw [mean_draw]
  refine mean_mono _ fun w _ => ?_
  rw [mean_draw]
  have left (Δ : N.Pair → N.Row) : mean (fixed g (do
      let r ← A.serve (host w Δ) ⟨start, [], []⟩
      r.2.joined.anyM fun e => (fun B => decide (e.2.2.2 ∈ B)) <$> Search.others (Γ.rare e.2.1 e.1.1 e.1.2 w e.2.2.1)))
      (fun b => Common.ind (b = true)) ≤
      ∑ i ∈ indices N, real w g (fun s => Common.ind (Won (B (i.rare Γ) w) i.good s)) Δ A ⟨start, [], []⟩ := by
    rw [mean_seq]
    simp only [fixed_anyM g _ _ fun e : (Fin N.R × N.Family) × Record N Y => test (hΓ e.2.1 e.1.1 e.1.2) w e.2.2.1 e.2.2.2, real]
    rw [← mean_sum]
    refine mean_mono _ fun r _ => le_trans (Common.ind_mono fun ⟨e, he, b⟩ => ?_) (ind_exists_mem_le _ _)
    obtain ⟨i, hi, a, e1⟩ := exists_index Γ one e
    exact ⟨i, hi, e, he, a, by rwa [e1]⟩
  refine (mean_mono _ fun Δ _ => left Δ).trans ?_
  rw [mean_sum, sum_product]
  refine sum_le_sum fun i _ => ?_
  have C0 : (Fintype.card (N.Pair → N.Row) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have C1 : (Fintype.card (N.Pair → N.Row) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h := sum_le_sum fun Δ (_ : Δ ∈ univ) => core w g (B (i.rare Γ) w) (serves i) Δ A ⟨start, [], []⟩ []
    (fun _ h => nomatch h) fun ⟨_, h, _⟩ => nomatch h
  have e : cell i.cols (start : Tests N).fits = univ := cell_univ _
  simp only [e] at h
  rw [sum_mix i.cols fun Δ => real w g _ Δ A _, nsmul_eq_mul, ← mul_sum, least_le, mul_assoc,
    ENNReal.mul_le_mul_iff_right C0 C1] at h
  dsimp only
  rw [mean_unif, ← mul_sum, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_assoc]
  exact mul_le_mul_right h _

theorem familyClaim : FamilyClaim := by
  intro N W X Z V Y _ _ Γ A l ε e hΓ one hl rule
  have : ∀ c, Countable (Search.Both V Y c) := fun c => by cases c <;> infer_instance
  rw [Table.chance, Table.chanceWith, ← mean_true]
  refine (averaged_sum _ _ _ _ _ (searched Γ A) _ (at_fixed Γ hΓ one A)).trans ?_
  have each (i : Index N × (N.Pair → N.Row)) := rule W X Z Y V ⟨Γ.ω, Γ.ν, Γ.μ, i.1.rare Γ⟩ (fun _ => .ofReal ε)
    (fun w => relay i.1.cols i.1.sel w i.2) (rare_ok Γ hΓ _) (mean_const _ _).le fun w => relay_fits _ _ w _ A hl
  refine (sum_le_sum fun i _ => mul_le_mul_right ((mean_true _).trans_le (each i)) _).trans_eq ?_
  have C0 : (Fintype.card (N.Pair → N.Row) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h0 : 0 ≤ N.phi := by
    have := sub_nonneg.2 (one_le_pow₀ (n := N.f) (one_le_theta N.n N.b))
    unfold Size.phi; positivity
  rw [← sum_mul, sum_product, ENNReal.ofReal_mul h0, ← sum_weight]
  simp only [sum_const, card_univ, nsmul_eq_mul, ENNReal.mul_div_cancel C0 (ENNReal.natCast_ne_top _)]

theorem quantumClaim : QuantumClaim := fun N W X Z V Y _ _ Γ => ⟨fun w Δ c s hc => by
    cases c <;> cases hc
    exacts [⟨.ask (.inl _) .ret, ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩,
      ⟨.ask (.inr _) .ret, ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩], fun l ε hΓ one =>
  ⟨fun A j q d h hA hl => familyClaim N W X Z V Y Γ _ l ε _ hΓ one hl (by
      have := Quantum.searchRule Unit _ _ A _ j q d h hA 1 l ε
      simpa only [sr, Nat.cast_one, one_mul, mul_one, mul_assoc, mul_left_comm] using this),
    fun A q hq hl => familyClaim N W X Z V Y Γ A l ε _ hΓ one hl (by
      simpa only [Nat.cast_one, one_mul] using (counted.2.1 _ _ _ _ A q 1 l ε hq).2.2.1)⟩⟩

end Glaze.Families

end
