import RimeCapped.Witness.Samplers
import RimeCapped.Levers.Witness.Claims
/-! # Samplers that meet the premise on draws

A nonce is drawn from a finite window of its exact law. The coins hold one nonce for each matrix, one refinement for each matrix, nonce of the window and
set, and one number for the test. -/
noncomputable section
namespace RimeCapped.Levers.Wit
open Classical Finset Function Real Common Levers.Row RimeCapped.Wit Subgaussian
open scoped ENNReal
variable {α β ι : Type}

variable (ρ : Row)
theorem exists_mapped {α β : Type} [Fintype α] [AddGroup β] (S : Finset β) (b : β) : ∃ p : PMF (Option (α × β)),
    (∀ E : α × β → Prop, (#{y ∈ univ ×ˢ S | E (y.1, y.2 - b)} / (Fintype.card α * #S) : ℝ) ≤ (p.toOuterMeasure {s | ∀ y ∈ s, E y}).toReal) ∧
    ∀ o, (∃ y ∈ o, y.2 + b ∈ S) → o ∈ p.support := by
  refine ⟨(onSet (univ ×ˢ S)).map (Option.map fun y => (y.1, y.2 - b)), fun E => ?_, ?_⟩
  · rw [PMF.toOuterMeasure_map_apply]
    refine (share_le_product S fun y => E (y.1, y.2 - b)).trans_eq (congrArg (fun s => (PMF.toOuterMeasure _ s).toReal) (Set.ext fun o => ?_))
    cases o <;> simp
  · rintro _ ⟨y, rfl, hy⟩
    exact (PMF.mem_support_map_iff ..).2 ⟨some (y.1, y.2 + b), mem_product_onSet ⟨_, rfl, hy⟩, by simp⟩
/-- A uniform set with c' of a uniform fit challenge meets the premise on samples. -/
theorem exists_pairs : ∃ p : PMF (Option (ρ.Places × Challenge)), (∀ E, share ρ E ≤ (p.toOuterMeasure {s | ∀ y ∈ s, E y}).toReal) ∧
    ∀ o, (∃ y ∈ o, y.2 + ρ.fixed ∈ fits ρ) → o ∈ p.support := by
  have e (E) : share ρ E = (#{y ∈ univ ×ˢ fits ρ | E (y.1, y.2 - ρ.fixed)} / (Fintype.card ρ.Places * #(fits ρ)) : ℝ) := by rw [share]
  simp only [e]
  generalize fits ρ = S
  exact exists_mapped S ρ.fixed
theorem passRate_pos {ρ : Row} {D : Draws ρ} {x s} (hx : some x ∈ D.piece.support) (hs : ∀ i, s i ∈ D.pair.support) (c : ρ.check x s) :
    0 < D.passRate := by
  refine ENNReal.toReal_pos (event_ne_zero_iff.2 ⟨some (x, [s]), rfl, ?_⟩) (event_ne_top _ _)
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨s, ?_, (PMF.mem_support_bind_iff _ _ _).2 ⟨some x, hx, ?_⟩⟩
  · rw [PMF.mem_support_iff, Draws.samples, each_apply]; exact prod_ne_zero_iff.2 fun i _ => hs i
  · simp [c, pure]

/-- The exact law of a nonce. -/
abbrev exactNonce (A : Mat) : PMF Pair := sure (ρ.coarse 0 ρ.Ns A 0 0)
/-- The samplers for the window X and the grain n of the test. -/
def windowed (pair : PMF (Option (ρ.Places × Challenge))) (X : Finset Pair) (n : ℕ) : Draws ρ where
  piece := some <$> ρ.piece
  pair := pair
  Coins := (Mat → Pair) × (Mat × X × ρ.Places → Option (Vec 6 ℤ)) × Fin (n + 1)
  coins := both (pi fun A => given (exactNonce ρ A) (· ∈ X)) (both (pi fun j => Row.finer 0 j.1 0 0 j.2.1 j.2.2) (unif _))
  nonce A v := some (v.1 A)
  finer A y I v := if h : y ∈ X then v.2.1 (A, ⟨y, h⟩, I) else none
  accept θ v := below n θ v.2.2
  short := pure false
  short' := pure false
variable {ρ} {pr : PMF (Option (ρ.Places × Challenge))} {X : Finset Pair} {n : ℕ}
theorem windowed_nonce (A : Mat) : (windowed ρ pr X n).laws.nonce A = given (exactNonce ρ A) (· ∈ X) := by
  refine (congrArg sure ?_).trans (sure_some _)
  refine (both_fst _ _ fun v : Mat → Pair => some (v A)).trans ?_
  rw [← pi_coord (fun A => given (exactNonce ρ A) (· ∈ X)) A]
  exact (PMF.map_comp _ _ _).symm
theorem windowed_finer (A : Mat) {y} (h : y ∈ X) (I) : (windowed ρ pr X n).laws.finer A y I = Row.finer 0 A 0 0 y I := by
  have e : (windowed ρ pr X n).finer A y I = fun v => v.2.1 (A, ⟨y, h⟩, I) := funext fun v => dif_pos h
  refine (congrArg (· <$> _) e).trans ?_
  refine (both_snd _ _ fun v : (Mat × X × ρ.Places → Option (Vec 6 ℤ)) × Fin (n + 1) => v.1 (A, ⟨y, h⟩, I)).trans ?_
  exact (both_fst _ _ fun v : Mat × X × ρ.Places → Option (Vec 6 ℤ) => v (A, ⟨y, h⟩, I)).trans (pi_coord _ _)
theorem windowed_accept (θ : ℝ) : (windowed ρ pr X n).laws.accept θ = (unif (Fin (n + 1))).map (below n θ) :=
  (both_snd _ _ fun v : (Mat × X × ρ.Places → Option (Vec 6 ℤ)) × Fin (n + 1) => below n θ v.2).trans (both_snd _ _ _)

theorem samplers_strong (ρ : Row) (κ : Choice) (h1 : 0 ≤ κ.piece) (h2 : 0 < κ.nonce) (h3 : 0 ≤ κ.finer) (h4 : 0 < κ.d0) (W : Finset Pair) :
    ∃ D : Draws ρ, D.Near κ ∧ D.piece = some <$> ρ.piece ∧ D.short = pure false ∧ D.short' = pure false ∧
      (∀ x ∈ ρ.piece.support, ∀ s, (∀ i, ∃ y ∈ s i, y.2 + ρ.fixed ∈ fits ρ) → ρ.check x s → 0 < D.passRate) ∧
      (∀ A, ∀ y ∈ W, y ∈ (sure (ρ.coarse 0 ρ.Ns A 0 0)).support → ∃ v ∈ D.coins.support, D.nonce A v = some y) ∧
      (∀ y ∈ W, ∀ A (r : ρ.Places → Option (Vec 6 ℤ)), (∀ I, r I ∈ (Row.finer 0 A 0 0 y I).support) →
        ∃ v ∈ D.coins.support, ∀ I, D.finer A y I v = r I) ∧
      ∃ v ∈ D.coins.support, ∀ θ, κ.d0 ≤ min 1 (exp θ) → D.accept θ v := by
  obtain ⟨X, hW, hX⟩ := window (exactNonce ρ) (r := .ofReal (exp (-κ.nonce)))
    (ENNReal.ofReal_lt_one.2 (exp_lt_one_iff.2 (neg_lt_zero.2 h2))) W
  have ne (A) : (exactNonce ρ A).toOuterMeasure {x | x ∈ X} ≠ 0 := ((ENNReal.ofReal_pos.2 (exp_pos _)).trans_le (hX A)).ne'
  obtain ⟨pr, hE, hp⟩ := exists_pairs ρ
  obtain ⟨n, hn⟩ := exists_nat_ge (1 / κ.d0)
  have hn : 1 ≤ (n + 1) * κ.d0 := by rw [div_le_iff₀ h4] at hn; nlinarith
  obtain ⟨v1, m1⟩ := (pi fun A => given (exactNonce ρ A) (· ∈ X)).support_nonempty
  obtain ⟨v2, m2⟩ := (pi fun j : Mat × X × ρ.Places => Row.finer 0 j.1 0 0 j.2.1 j.2.2).support_nonempty
  have m3 : (0 : Fin (n + 1)) ∈ (unif (Fin (n + 1))).support := PMF.mem_support_uniformOfFintype _
  refine ⟨windowed ρ pr X n, ⟨?_, fun A _ => ?_, fun A _ y hy I => ?_, ?_, hE⟩, rfl, rfl, rfl, fun x hx s hs c => ?_,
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
  · obtain ⟨v, hv, e⟩ := exists_pi (fun j : Mat × X × ρ.Places => Row.finer 0 j.1 0 0 j.2.1 j.2.2)
      (fun j b => j.1 = A → j.2.1 = y → b = r j.2.2) fun j => by
      by_cases c : j.1 = A ∧ j.2.1 = y
      · exact ⟨r j.2.2, by rw [c.1, c.2]; exact hr _, fun _ _ => rfl⟩
      · exact (PMF.support_nonempty _).imp fun b hb => ⟨hb, fun e e' => absurd ⟨e, e'⟩ c⟩
    exact ⟨(v1, v, 0), mem_both m1 (mem_both hv m3), fun I => (dif_pos (hW hy)).trans (e (A, ⟨y, hW hy⟩, I) rfl rfl)⟩
  · exact decide_eq_true (Nat.floor_pos.2 (hn.trans (mul_le_mul_of_nonneg_left h (by positivity))))
theorem samplers : Samplers := fun ρ κ h1 h2 h3 h4 =>
  (samplers_strong ρ κ h1 h2 h3 h4 ∅).imp fun _ h => ⟨h.1, h.2.2.2.2.1⟩
end RimeCapped.Levers.Wit
