import LowerBounds.Reductions.Witness.GuessTable
/-! # Witnesses and controls for the loss on one token

If the host with a table answers `ν` offers, the bound is met: the adversary gets the key with chance `ν/Q`, and `M` never
does. If it answers all offers, `M` gets the key. Two controls show that `M` can fail when the offers share one point, or when
the answers open many nonces. -/
noncomputable section
namespace LowerBounds.Reductions.Guess
open Common Classical Finset Function
open scoped ENNReal
variable {m n Q : ℕ} {α β : Type}
attribute [local irreducible] Common.image diagonal

/-- A solver that sets `k` to zero where the equations allow it, as elimination does with free unknowns. -/
def plainSolver (E : Finset (Offer m × Pair)) : Unknowns m ℚ :=
  if h : ∃ z, Solves z E ∧ z.k = 0 then h.choose else if h : ∃ z, Solves z E then h.choose else ⟨0, 0, 0⟩
theorem plainSolver_isSolver : IsSolver (plainSolver (m := m)) := fun E h => by
  unfold plainSolver
  split_ifs with h0
  exacts [h0.choose_spec.1, h.choose_spec]

theorem plain_zero {E : Finset (Offer m × Pair)} (h : ∃ z, Solves z E ∧ z.k = 0) : (plainSolver E).k = 0 := by
  rw [plainSolver, dif_pos h]; exact h.choose_spec.2
theorem plain_first {E : Finset (Offer m × Pair)} (h : Solves (plainSolver E) E → (plainSolver E).k.1 = 0) :
    (plainSolver E).k.1 = 0 := by
  by_cases hz : ∃ z, Solves z E
  · exact h (plainSolver_isSolver E hz)
  · rw [plainSolver, dif_neg fun ⟨z, h, _⟩ => hz ⟨z, h⟩, dif_neg hz]; rfl

variable [NeZero Q]
/-- **The bound is met.** A host that answers `ν` offers has no other error, and the two runs differ by `ν/Q`. -/
theorem tight {ν : ℕ} (hν : ν ≤ Q) (solve : Finset (Offer m × Pair) → Unknowns m ℚ) :
    let B := table (uniformTable m Q) (truly ((50 + 256 * m) * 4) fun _ i => i < ν)
    B.nearUniform Q = 0 ∧ B.twoNonces Q ((50 + 256 * m) * 4) 1100 = 0 ∧ (ν / Q : ℝ) ≤
      statDist (B.law (guesser Q ((50 + 256 * m) * 4) 1100 tell)) (B.standIn Q ((50 + 256 * m) * 4) 1100 solve ν tell) := by
  intro B
  have card : ∀ s ∈ (uniformTable m Q).support, #(B.answered ((50 + 256 * m) * 4) (s.view 0) s) = ν := fun s hs => by
    rw [show B.answered _ (s.view 0) s = ({i | i.val < ν} : Finset (Fin Q)) from
      Finset.ext fun i => (mem_truly _ (uniformTable_fits s hs)).trans (by simp), Fin.card_filter_val_lt, min_eq_right hν]
  refine ⟨uniform_near _, truly_twoNonces _ uniformTable_fits _, ?_⟩
  have := gap_le _ _ (fun out : Option Pair × B.σ => out.1 ≠ none) (a := ν / Q) (b := 0) (by simp)
    ((guesser_learns _ _ uniformTable_fits _).trans ((mean_congr _ fun s hs => by rw [card s hs]).trans (mean_const _ _))).ge
    ((standIn_learns _ _ solve ν).trans (le_of_eq ((chance_eq _ _).trans
      ((mean_ind_eq_zero _ _).2 fun s hs h => (card s hs ▸ h.1).false))))
  simpa using this

/-- **An honest host, from which `M` reads the key.** A host that answers all offers meets the premises on the honest side
with no refusal, and `M` finds its key but for a chance `(5m + 10)/Q + 2^-200`. -/
theorem honest_met (hm : 1 ≤ m) (hQ : Q ≤ 2 ^ 198) {solve : Finset (Offer m × Pair) → Unknowns m ℚ} (hs : IsSolver solve) :
    let B := table (uniformTable m Q) (truly ((50 + 256 * m) * 4) fun _ _ => True)
    B.Honest Q ((50 + 256 * m) * 4) 1100 tell (fun out => out.1 = some out.2.1.k) 0 ∧ 1 - ((5 * m + 10) / Q + 1 / 2 ^ 200) ≤
      (chance (B.standIn Q ((50 + 256 * m) * 4) 1100 solve (5 * m + 10) tell) fun out => out.1 = some out.2.1.k).toReal := by
  intro B
  have h : B.Honest Q ((50 + 256 * m) * 4) 1100 tell (fun out => out.1 = some out.2.1.k) 0 := by
    rw [Host.Honest, law_opening]
    refine ⟨fun r hr => ?_, fun j => ?_⟩
    · obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      refine ⟨⟨_, _, (uniformTable_fits s hs).opens 0⟩, fun j R k ho out hout => ?_⟩
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hout
      exact congrArg some ((uniformTable_fits s hs).unique ho).2
    · rw [chance_eq, mean_map]
      exact ((mean_ind_eq_zero _ _).2 fun s hs => not_not.2 ((mem_truly _ (uniformTable_fits s hs)).2 trivial)).le
  have := lossFactor m Q _ 1100 _ _ Unit _ B (fun _ => B) tell solve _ (fun _ out => out.1 = some out.2.1.k) (fun _ => 0)
    (fun _ => 1) 0 0 hs hm hQ le_rfl (fun _ => zero_le_one) (ENNReal.ofReal_zero ▸ h) (by simp)
  rw [Fintype.sum_unique, uniform_near, truly_twoNonces _ uniformTable_fits, sub_zero (ENNReal.toReal _),
    abs_of_nonneg ENNReal.toReal_nonneg] at this
  exact ⟨h, by linarith⟩

/-- Secrets with `k₁ = (1, .., 1)` and all else zero. -/
def ones (m : ℕ) : Unknowns m ℤ := ⟨0, 0, (fun _ => 1, 0)⟩
theorem ones_short : Short 1100 (ones m).k := ⟨size_le_iff.2 fun _ => by simp [ones], by simp [ones, size_zero]⟩
theorem zero_short (b : ℕ) : Short b 0 := ⟨by simp [size_zero], by simp [size_zero]⟩
omit [NeZero Q] in
theorem not_opens {bx : ℕ} {o : Fin Q → Offer m} (h : Table.Fits bx (ones m, o)) {R : Fin m → Pair} {k : Vec 5 ℚ × Vec 6 ℚ}
    (hk : k.1 = 0) : ¬ Opens 1100 (Table.view (ones m, o) 0).key (Table.view (ones m, o) 0).tok R (toInt k) := fun ho => by
  have := congrFun (congrArg Prod.fst (h.unique ho).2) 0
  simp [toInt, hk, ones] at this

/-- **Control: the points must be spread.** If all offers have the point `u = 0`, `c = 0`, *one nonce* holds and all answers
are valid, yet `M` never gets the key and the adversary always does. -/
theorem spread_needed (ν : ℕ) :
    let B := table (PMF.pure (ones m, fun _ : Fin Q => ⟨0, 0⟩)) (truly 0 fun _ _ => True)
    B.twoNonces Q 0 1100 = 0 ∧ 1 ≤ statDist (B.law (guesser Q 0 1100 tell)) (B.standIn Q 0 1100 plainSolver ν tell) := by
  intro B
  have zero : (ones m).at ⟨0, 0⟩ = 0 := by simp [Unknowns.at, combine, ones, zero_scale]
  have fit : Table.Fits 0 (ones m, fun _ : Fin Q => ⟨0, 0⟩) := ⟨fun _ => zero_short _, ones_short, fun _ => zero ▸ zero_short _⟩
  have fits : ∀ s ∈ (PMF.pure (ones m, fun _ : Fin Q => (⟨0, 0⟩ : Offer m))).support, Table.Fits 0 s := fun s hs =>
    (PMF.mem_support_pure_iff _ _).1 hs ▸ fit
  refine ⟨truly_twoNonces _ fits _, ?_⟩
  refine le_trans (by simp) (gap_le _ _ (fun out => out.1 ≠ none) (a := 1) (b := 0) (by simp)
    ((guesser_learns _ _ fits 0).trans ?_).ge ((standIn_learns _ _ _ ν).trans (le_of_eq ?_)))
  · rw [mean_pure, eq_univ_of_forall fun i => (mem_truly _ fit).2 trivial, card_univ, Fintype.card_fin,
      ENNReal.div_self (by simp [NeZero.ne Q]) (by simp)]
  · rw [chance_eq, mean_pure]
    refine ind_neg fun h => h.2 (if_neg (not_opens fit (congrArg Prod.fst (plain_zero ⟨⟨0, 0, 0⟩, fun e he => ?_, rfl⟩))))
    obtain ⟨i, -, rfl⟩ := mem_image.1 he
    rw [answer_table, truly, if_pos trivial, zero]
    exact Eq.trans (b := 0) (by simp [Unknowns.at, combine, scale_zero])
      (Prod.ext (funext fun _ => Int.cast_zero.symm) (funext fun _ => Int.cast_zero.symm))

theorem image_centred (A : Mat) (t : Vec 6 Fq) : image A (0, centred t) = t := by
  simp [Common.image, modq_centred, modq_zero, app_zero]

theorem first_zero {z : Unknowns m ℚ} {E : Finset (Offer m × Pair)} (hz : Solves z E) {o : Offer m} {x : Pair}
    (he : (o, x) ∈ E) (hx : x.1 = 0) : combine o z.r.1 (fun j => (z.R j).1) z.k.1 = 0 :=
  (congrArg Prod.fst (hz _ he)).trans (funext fun i => by simp [hx])

/-- **Control: one nonce is needed.** With no real bound on size, a host answers each offer by a vector with first part zero.
The offers are uniform and all answers are valid, yet `M` gets the key with chance at most `2^-200`. -/
theorem one_nonce_needed (hm : 1 ≤ m) (hQ : Q ≤ 2 ^ 198) :
    let B := table ((ideal m Q).map (ones m, ·)) fun s _ i => (0, centred (image diagonal (s.1.at (s.2 i))))
    B.nearUniform Q = 0 ∧ 1 - 1 / 2 ^ 200 ≤
      statDist (B.law (guesser Q (q / 2) 1100 tell)) (B.standIn Q (q / 2) 1100 plainSolver (5 * m + 10) tell) := by
  intro B
  have fits : ∀ s ∈ ((ideal m Q).map (ones m, ·)).support, Table.Fits ((50 + 256 * m) * 1100) s := fun s hs => by
    obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs
    exact ⟨fun _ => zero_short _, ones_short, fun i =>
      ⟨size_combine (ideal_small ho i) (zero_short _).1 (fun _ => (zero_short _).1) ones_short.1,
        size_combine (ideal_small ho i) (zero_short _).2 (fun _ => (zero_short _).2) ones_short.2⟩⟩
  have all : ∀ s, B.answered (q / 2) (Table.view s 0) s = univ := fun s => eq_univ_of_forall fun i => by
    rw [Host.answered, mem_filter, answer_table]
    exact ⟨mem_univ _, ⟨size_zero.trans_le (Nat.zero_le _), size_centred_le _⟩, (image_centred _ _).trans (image_at ..)⟩
  refine ⟨?_, ?_⟩
  · rw [Host.nearUniform, law_opening, PMF.map_comp, PMF.map_comp]
    exact statDist_eq_zero.2 (PMF.map_id _)
  refine le_trans (by simp) (gap_le _ _ (fun out => out.1 ≠ none) (a := 1) (b := 1 / 2 ^ 200) (by simp)
    ((guesser_learns _ _ fits _).trans ?_).ge ((standIn_learns _ _ _ _).trans (le_trans ?_ (fewOnPlane65 m Q hm hQ))))
  · simp only [show ∀ s, #((table _ _).answered (q / 2) (Table.view s 0) s) = Q from fun s => by
      rw [all s, card_univ, Fintype.card_fin]]
    rw [mean_const, ENNReal.div_self (by simp [NeZero.ne Q]) (by simp)]
  · rw [chance_eq, chance_eq, mean_map]
    exact mean_mono _ fun o ho => ind_mono fun h => by_contra fun hc => h.2 (if_neg (not_opens
      (fits _ ((PMF.mem_support_map_iff _ _ _).2 ⟨o, ho, rfl⟩)) (plain_first fun hz =>
        (zero_of_not_crowded hc h.1 fun i hi =>
          first_zero hz (mem_image_of_mem _ hi) (by rw [answer_table])).2)))

omit [NeZero Q] in
/-- **Control: equal challenges.** If all challenges are equal, the hyperplane `c = x` holds all points. -/
theorem share_needed {F : Type} [Field F] {ν : ℕ} (hν : ν < Q) (entry : PMF F) (x : F) :
    chance (each Q fun _ => each m fun _ => entry) (fun u => ∃ a ≠ 0, ν < #{i | OnPlane a (u i) x}) = 1 := by
  rw [chance_eq, ← mean_const (each Q fun _ => each m fun _ => entry) 1]
  exact mean_congr _ fun u _ => ind_pos ⟨(-x, 0, 1), by simp, by simpa [OnPlane] using hν⟩
end LowerBounds.Reductions.Guess
