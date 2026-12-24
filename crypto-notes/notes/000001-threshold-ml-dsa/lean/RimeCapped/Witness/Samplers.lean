import RimeCapped.Witness.Claims
import RimeCapped.Proof.Basics
import Common.Tools.Product
import Common.Tools.Given
import Common.Tools.Renyi
/-! # Samplers that meet the premise on draws

A nonce is drawn from a finite window of its exact law. The coins hold one nonce for each matrix, one refinement for each matrix, nonce of the window and
set, and one number for the test. -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function Real Common Row Subgaussian
open scoped ENNReal
variable {α β ι : Type}

/-- Two independent draws. -/
def both (p : PMF α) (p' : PMF β) : PMF (α × β) := p.bind fun a => p'.map (a, ·)
theorem both_fst {γ : Type} (p : PMF α) (p' : PMF β) (f : α → γ) : (both p p').map (fun v => f v.1) = p.map f :=
  ext_mean fun g => by simp only [both, mean_map, mean_bind, mean_const]
theorem both_snd {γ : Type} (p : PMF α) (p' : PMF β) (f : β → γ) : (both p p').map (fun v => f v.2) = p'.map f :=
  ext_mean fun g => by simp only [both, mean_map, mean_bind, mean_const]
theorem mem_both {p : PMF α} {p' : PMF β} {a b} (h : a ∈ p.support) (h' : b ∈ p'.support) : (a, b) ∈ (both p p').support :=
  (PMF.mem_support_bind_iff _ _ _).2 ⟨a, h, (PMF.mem_support_map_iff _ _ _).2 ⟨b, h', rfl⟩⟩
theorem pi_coord [Fintype ι] (P : ι → PMF β) (j : ι) : (pi P).map (· j) = P j := ext_mean fun g => by
  simpa [mean_map] using mean_pi_apart P j g (fun _ => 1) fun _ _ => rfl
/-- Values at some places can be completed to a value in the support of the product. -/
theorem exists_pi [Fintype ι] (P : ι → PMF β) (E : ι → β → Prop) (h : ∀ j, ∃ b ∈ (P j).support, E j b) :
    ∃ v ∈ (pi P).support, ∀ j, E j (v j) := by
  choose v hv hE using h
  exact ⟨v, by rw [PMF.mem_support_iff, pi_apply]; exact prod_ne_zero_iff.2 fun j _ => hv j, hE⟩
theorem sure_some [Inhabited β] (p : PMF β) : sure (some <$> p) = p := by
  have e (b : β) : (some <$> p) (some b) = p b := by
    rw [map_apply', ← mean_ind_eq]; exact mean_congr _ fun a _ => ind_congr Option.some_inj
  have t : (Option.isSome <$> (some <$> p)) true = 1 := by rw [isSome_true, tsum_congr e, p.tsum_coe]
  ext b
  rw [sure_apply (t.trans_ne one_ne_zero), t, e, div_one]
/-- One finite set holds nearly all the mass of each of finitely many laws. -/
theorem window [Fintype ι] (P : ι → PMF β) {r : ℝ≥0∞} (hr : r < 1) (W : Finset β) :
    ∃ X : Finset β, W ⊆ X ∧ ∀ j, r ≤ (P j).toOuterMeasure {x | x ∈ X} := by
  have (j : ι) : ∃ s : Finset β, r < ∑ x ∈ s, P j x := by
    rw [← lt_iSup_iff, ← ENNReal.tsum_eq_iSup_sum, (P j).tsum_coe]; exact hr
  choose s hs using this
  refine ⟨W ∪ univ.biUnion s, subset_union_left, fun j => (hs j).le.trans ?_⟩
  rw [← PMF.toOuterMeasure_apply_finset]
  exact (P j).toOuterMeasure.mono fun x hx => mem_union_right _ (mem_biUnion.2 ⟨j, mem_univ _, hx⟩)
theorem close_self {l : ℝ} (hl : 0 ≤ l) (p : PMF β) : Close l p p :=
  ⟨hl, by rw [renyi_self (by norm_num)]; exact ENNReal.one_le_ofReal.2 (one_le_exp (by positivity))⟩
theorem close_given {l : ℝ} (hl : 0 ≤ l) {p : PMF β} {E : β → Prop} (h : .ofReal (exp (-l)) ≤ p.toOuterMeasure {x | E x}) :
    Close l (given p E) p := by
  refine ⟨hl, ((ratioLe_given_of_le h).renyi_le (by norm_num)).trans_eq ?_⟩
  rw [← ENNReal.ofReal_inv_of_pos (exp_pos _), ← exp_neg, neg_neg, ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul, mul_comm]
/-- The test on a number below n + 1. -/
def below (n : ℕ) (θ : ℝ) (u : Fin (n + 1)) : Bool := u.val < ⌊(n + 1 : ℝ) * min 1 (exp θ)⌋₊
theorem accepts_below {n : ℕ} {d : ℝ} (h : 1 ≤ (n + 1) * d) : Accepts d fun θ => (unif (Fin (n + 1))).map (below n θ) := by
  intro θ
  set μ := min 1 (exp θ) with hμ
  have μ0 : 0 ≤ μ := le_min zero_le_one (exp_pos _).le
  have n0 : (0 : ℝ) < n + 1 := by positivity
  have k : ⌊(n + 1 : ℝ) * μ⌋₊ ≤ n + 1 := Nat.floor_le_of_le (by push_cast; nlinarith [min_le_left 1 (exp θ)])
  have e : (((unif (Fin (n + 1))).map (below n θ)) true).toReal = ⌊(n + 1 : ℝ) * μ⌋₊ / (n + 1) := by
    rw [← mean_ind_eq, mean_map, mean_unif]
    simp only [ind, below, decide_eq_true_eq, sum_boole, ← hμ, Fin.card_filter_val_lt, Fintype.card_fin, min_eq_right k]
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]; push_cast; rfl
  have lo := Nat.lt_floor_add_one ((n + 1 : ℝ) * μ)
  have hi := Nat.floor_le (mul_nonneg n0.le μ0)
  simp only [e]
  refine ⟨by rw [le_div_iff₀ n0]; nlinarith, by rw [div_le_iff₀ n0]; linarith, fun t => ?_⟩
  rw [hμ, min_eq_left (one_le_exp t), mul_one, ← Nat.cast_add_one, Nat.floor_natCast, div_self (by positivity)]

/-- A uniform value of the set S, or none if S is empty. -/
def onSet (S : Finset α) : PMF (Option α) := if h : S.Nonempty then some <$> PMF.uniformOfFinset _ h else pure none
theorem share_le_onSet (S : Finset α) (E : α → Prop) :
    (#{y ∈ S | E y} / #S : ℝ) ≤ ((onSet S).toOuterMeasure {s | ∀ y ∈ s, E y}).toReal := by
  unfold onSet
  split_ifs with h
  · rw [show some <$> PMF.uniformOfFinset _ h = (PMF.uniformOfFinset _ h).map some from rfl, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    exact le_of_eq (by congr 3; ext y; simp)
  · rw [not_nonempty_iff_eq_empty.1 h]; simp
theorem mem_onSet {S : Finset α} {y} (m : y ∈ S) : some y ∈ (onSet S).support := by
  rw [onSet, dif_pos ⟨y, m⟩]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨y, (PMF.mem_support_uniformOfFinset_iff _ _).2 m, rfl⟩
theorem share_le_product [Fintype α] (S : Finset β) (E : α × β → Prop) :
    (#{y ∈ univ ×ˢ S | E y} / (Fintype.card α * #S) : ℝ) ≤ ((onSet (univ ×ˢ S)).toOuterMeasure {s | ∀ y ∈ s, E y}).toReal := by
  have := share_le_onSet (univ ×ˢ S) E
  rwa [card_product, card_univ, Nat.cast_mul] at this
theorem mem_product_onSet [Fintype α] {S : Finset β} {o : Option (α × β)} (h : ∃ y ∈ o, y.2 ∈ S) : o ∈ (onSet (univ ×ˢ S)).support := by
  obtain ⟨y, rfl, hy⟩ := h
  exact mem_onSet (mem_product.2 ⟨mem_univ _, hy⟩)

variable (ρ : Row)
/-- A uniform pair of a set and a challenge of weight 49 meets the premise on samples. -/
theorem exists_pairs : ∃ p : PMF (Option (Places ρ.m × Challenge)), (∀ E, share ρ E ≤ (p.toOuterMeasure {s | ∀ y ∈ s, E y}).toReal) ∧
    ∀ o, (∃ y ∈ o, y.2 ∈ Ball) → o ∈ p.support := by
  have e (E) : share ρ E = (#{y ∈ univ ×ˢ Ball | E y} / (Fintype.card (Places ρ.m) * #Ball) : ℝ) := by rw [share]
  simp only [e]
  generalize Ball = S
  exact ⟨_, share_le_product S, fun _ => mem_product_onSet⟩
theorem passRate_pos {ρ : Row} {D : Draws ρ} {x s} (hx : some x ∈ D.piece.support) (hs : ∀ i, s i ∈ D.pair.support) (c : ρ.check x s) :
    0 < D.passRate := by
  refine ENNReal.toReal_pos (event_ne_zero_iff.2 ⟨some (x, [s]), rfl, ?_⟩) (event_ne_top _ _)
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨s, ?_, (PMF.mem_support_bind_iff _ _ _).2 ⟨some x, hx, ?_⟩⟩
  · rw [PMF.mem_support_iff, Draws.samples, each_apply]; exact prod_ne_zero_iff.2 fun i _ => hs i
  · simp [c, pure]

/-- The exact law of a nonce. -/
abbrev exactNonce (A : Mat) : PMF Pair := sure (ρ.coarse 0 ρ.NA A 0 0)
/-- The samplers for the window X and the grain n of the test. -/
def windowed (pair : PMF (Option (Places ρ.m × Challenge))) (X : Finset Pair) (n : ℕ) : Draws ρ where
  piece := some <$> ρ.piece
  pair := pair
  Coins := (Mat → Pair) × (Mat × X × Places ρ.m → Option (Vec 6 ℤ)) × Fin (n + 1)
  coins := both (pi fun A => given (exactNonce ρ A) (· ∈ X)) (both (pi fun j => Row.finer 0 j.1 0 0 j.2.1 j.2.2) (unif _))
  nonce A v := some (v.1 A)
  finer A y I v := if h : y ∈ X then v.2.1 (A, ⟨y, h⟩, I) else none
  accept θ v := below n θ v.2.2
  short := pure false
  short' := pure false
variable {ρ} {pr : PMF (Option (Places ρ.m × Challenge))} {X : Finset Pair} {n : ℕ}
theorem windowed_nonce (A : Mat) : (windowed ρ pr X n).laws.nonce A = given (exactNonce ρ A) (· ∈ X) := by
  refine (congrArg sure ?_).trans (sure_some _)
  refine (both_fst _ _ fun v : Mat → Pair => some (v A)).trans ?_
  rw [← pi_coord (fun A => given (exactNonce ρ A) (· ∈ X)) A]
  exact (PMF.map_comp _ _ _).symm
theorem windowed_finer (A : Mat) {y} (h : y ∈ X) (I) : (windowed ρ pr X n).laws.finer A y I = Row.finer 0 A 0 0 y I := by
  have e : (windowed ρ pr X n).finer A y I = fun v => v.2.1 (A, ⟨y, h⟩, I) := funext fun v => dif_pos h
  refine (congrArg (· <$> _) e).trans ?_
  refine (both_snd _ _ fun v : (Mat × X × Places ρ.m → Option (Vec 6 ℤ)) × Fin (n + 1) => v.1 (A, ⟨y, h⟩, I)).trans ?_
  exact (both_fst _ _ fun v : Mat × X × Places ρ.m → Option (Vec 6 ℤ) => v (A, ⟨y, h⟩, I)).trans (pi_coord _ _)
theorem windowed_accept (θ : ℝ) : (windowed ρ pr X n).laws.accept θ = (unif (Fin (n + 1))).map (below n θ) :=
  (both_snd _ _ fun v : (Mat × X × Places ρ.m → Option (Vec 6 ℤ)) × Fin (n + 1) => below n θ v.2).trans (both_snd _ _ _)

theorem samplers_total (ρ : Row) (κ : Choice) (h1 : 0 ≤ κ.piece) (h2 : 0 < κ.nonce) (h3 : 0 ≤ κ.finer) (h4 : 0 < κ.d0) (W : Finset Pair) :
    ∃ D : Draws ρ, (∀ A v, (D.nonce A v).isSome) ∧ D.Near κ ∧ D.piece = some <$> ρ.piece ∧ D.short = pure false ∧ D.short' = pure false ∧
      (∀ x ∈ ρ.piece.support, ∀ s, (∀ i, ∃ y ∈ s i, y.2 ∈ Ball) → ρ.check x s → 0 < D.passRate) ∧
      (∀ A, ∀ y ∈ W, y ∈ (sure (ρ.coarse 0 ρ.NA A 0 0)).support → ∃ v ∈ D.coins.support, D.nonce A v = some y) ∧
      (∀ y ∈ W, ∀ A (r : Places ρ.m → Option (Vec 6 ℤ)), (∀ I, r I ∈ (Row.finer 0 A 0 0 y I).support) →
        ∃ v ∈ D.coins.support, ∀ I, D.finer A y I v = r I) ∧
      ∃ v ∈ D.coins.support, ∀ θ, κ.d0 ≤ min 1 (exp θ) → D.accept θ v := by
  obtain ⟨X, hW, hX⟩ := window (exactNonce ρ) (r := .ofReal (exp (-κ.nonce)))
    (ENNReal.ofReal_lt_one.2 (exp_lt_one_iff.2 (neg_lt_zero.2 h2))) W
  have ne (A) : (exactNonce ρ A).toOuterMeasure {x | x ∈ X} ≠ 0 := ((ENNReal.ofReal_pos.2 (exp_pos _)).trans_le (hX A)).ne'
  obtain ⟨pr, hE, hp⟩ := exists_pairs ρ
  obtain ⟨n, hn⟩ := exists_nat_ge (1 / κ.d0)
  have hn : 1 ≤ (n + 1) * κ.d0 := by rw [div_le_iff₀ h4] at hn; nlinarith
  obtain ⟨v1, m1⟩ := (pi fun A => given (exactNonce ρ A) (· ∈ X)).support_nonempty
  obtain ⟨v2, m2⟩ := (pi fun j : Mat × X × Places ρ.m => Row.finer 0 j.1 0 0 j.2.1 j.2.2).support_nonempty
  have m3 : (0 : Fin (n + 1)) ∈ (unif (Fin (n + 1))).support := PMF.mem_support_uniformOfFintype _
  refine ⟨windowed ρ pr X n, fun _ _ => rfl, ⟨?_, fun A _ => ?_, fun A _ y hy I => ?_, ?_, hE⟩, rfl, rfl, rfl, fun x hx s hs c => ?_,
    fun A y hy hs => ?_, fun y hy A r hr => ?_, (v1, v2, 0), mem_both m1 (mem_both m2 m3), fun θ h => ?_⟩
  · exact (sure_some ρ.piece).symm ▸ close_self h1 _
  · rw [windowed_nonce]; exact close_given h2.le (hX A)
  · rw [windowed_nonce] at hy
    rw [windowed_finer A (given_passes (ne A) hy)]; exact close_self h3 _
  · exact funext (windowed_accept (pr := pr) (X := X) (n := n)) ▸ accepts_below hn
  · exact passRate_pos ((PMF.mem_support_map_iff _ _ _).2 ⟨x, hx, rfl⟩) (fun i => hp _ (hs i)) c
  · obtain ⟨v, hv, e⟩ := exists_pi (fun A => given (exactNonce ρ A) (· ∈ X)) (fun A' b => A' = A → b = y) fun A' => by
      by_cases c : A' = A
      · refine ⟨y, ?_, fun _ => rfl⟩
        rw [c, PMF.mem_support_iff, given_apply (ne A), if_pos (hW hy)]
        exact mul_ne_zero hs (ENNReal.inv_ne_zero.2 (event_ne_top _ _))
      · exact (PMF.support_nonempty _).imp fun b hb => ⟨hb, fun e => absurd e c⟩
    exact ⟨(v, v2, 0), mem_both hv (mem_both m2 m3), congrArg some (e A rfl)⟩
  · obtain ⟨v, hv, e⟩ := exists_pi (fun j : Mat × X × Places ρ.m => Row.finer 0 j.1 0 0 j.2.1 j.2.2)
      (fun j b => j.1 = A → j.2.1 = y → b = r j.2.2) fun j => by
      by_cases c : j.1 = A ∧ j.2.1 = y
      · exact ⟨r j.2.2, by rw [c.1, c.2]; exact hr _, fun _ _ => rfl⟩
      · exact (PMF.support_nonempty _).imp fun b hb => ⟨hb, fun e e' => absurd ⟨e, e'⟩ c⟩
    exact ⟨(v1, v, 0), mem_both m1 (mem_both hv m3), fun I => (dif_pos (hW hy)).trans (e (A, ⟨y, hW hy⟩, I) rfl rfl)⟩
  · exact decide_eq_true (Nat.floor_pos.2 (hn.trans (mul_le_mul_of_nonneg_left h (by positivity))))
theorem samplers_strong (ρ : Row) (κ : Choice) (h1 : 0 ≤ κ.piece) (h2 : 0 < κ.nonce) (h3 : 0 ≤ κ.finer) (h4 : 0 < κ.d0) (W : Finset Pair) :
    ∃ D : Draws ρ, D.Near κ ∧ D.piece = some <$> ρ.piece ∧ D.short = pure false ∧ D.short' = pure false ∧
      (∀ x ∈ ρ.piece.support, ∀ s, (∀ i, ∃ y ∈ s i, y.2 ∈ Ball) → ρ.check x s → 0 < D.passRate) ∧
      (∀ A, ∀ y ∈ W, y ∈ (sure (ρ.coarse 0 ρ.NA A 0 0)).support → ∃ v ∈ D.coins.support, D.nonce A v = some y) ∧
      (∀ y ∈ W, ∀ A (r : Places ρ.m → Option (Vec 6 ℤ)), (∀ I, r I ∈ (Row.finer 0 A 0 0 y I).support) →
        ∃ v ∈ D.coins.support, ∀ I, D.finer A y I v = r I) ∧
      ∃ v ∈ D.coins.support, ∀ θ, κ.d0 ≤ min 1 (exp θ) → D.accept θ v :=
  (samplers_total ρ κ h1 h2 h3 h4 W).imp fun _ h => h.2
theorem samplers : Samplers := fun ρ κ h1 h2 h3 h4 =>
  (samplers_strong ρ κ h1 h2 h3 h4 ∅).imp fun _ h => ⟨h.1, h.2.2.2.2.1⟩
end RimeCapped.Wit
