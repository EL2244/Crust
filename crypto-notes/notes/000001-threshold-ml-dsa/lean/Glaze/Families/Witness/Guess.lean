import Glaze.Families.Proof.Mass
import Glaze.Families.Proof.Top
import Glaze.Lasting.Witness.Columns

/-! # Plays that meet the bounds on families, and controls

The table has one point, whose value is a uniform set of columns. It is rare for a family that names this set at one
prover. The player records the value, guesses the digits on these columns and passes. -/

noncomputable section

namespace Glaze.Families.Witness

open Common Finset Glaze.Lasting
open scoped Classical ENNReal

/-! ## The mass of a history -/

/-- With 31 columns of 11 bits, a guess on nine columns reaches one state for sure in the game with no digit on them, and with
chance `2^-99` in the real game. -/
theorem mass_met : ∃ (σ : Strategy 1 1 31 11) (J : Fin 1 × Fin 1 → Finset (Fin 31)) (s : State _ _ _),
    (∀ p, p ∉ s.marked) ∧ (∀ p, J p ⊆ s.known p) ∧ chance (fun Δ : Digits 1 1 31 11 => (stepOff J σ Δ)^[1] start = s) = 1 ∧
    chance (fun Δ : Digits 1 1 31 11 => play σ Δ start 1 = s) = 1 / 2 ^ 99 := by
  obtain ⟨J, -, hJ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 31))) (n := 9) (by simp)
  have hC : (0 : ℝ) < Fintype.card (Digits 1 1 31 11) := by exact_mod_cast Fintype.card_pos
  have known : ∀ p, J ⊆ (onPass start (Lasting.Witness.guess (b := 11) J [])).known p := fun p c hc => by
    obtain rfl : p = (0, 0) := Subsingleton.elim _ _
    simp [State.known, onPass, Lasting.Witness.guess, start, hc]
  have off : chance (fun Δ : Digits 1 1 31 11 => (stepOff (fun _ => J) (Lasting.Witness.guess J) Δ)^[1] start =
      onPass start (Lasting.Witness.guess J [])) = 1 := by
    rw [chance, filter_true_of_mem fun Δ _ => ?_, card_univ, div_self hC.ne']
    exact off_pass (fun _ => J) (Lasting.Witness.guess J) (s := start) (Set.notMem_empty _) fun c => by
      by_cases hc : c ∈ J <;> simp [Lasting.Witness.guess, start, hc]
  refine ⟨Lasting.Witness.guess J, fun _ => J, _, fun _ => Set.notMem_empty _, known, off, ?_⟩
  rw [((massClaim 1 1 31 11 1 _ fun _ => J).2 _ fun _ _ => Set.notMem_empty _).2 known, off]
  simp [hJ]

/-- Control: a history that marks a pair which the family meets. With one column of one bit, a failed guess has a positive
chance in the real game and none in the game with no digit on this column. -/
theorem mass_marked : ∃ (σ : Strategy 1 1 1 1) (s : State _ _ _),
    chance (fun Δ : Digits 1 1 1 1 => (stepOff (fun _ => univ) σ Δ)^[1] start = s) = 0 ∧
    0 < chance (fun Δ : Digits 1 1 1 1 => play σ Δ start 1 = s) := by
  have hC : (0 : ℝ) < Fintype.card (Digits 1 1 1 1) := by exact_mod_cast Fintype.card_pos
  refine ⟨Lasting.Witness.guess univ, onFail start (Lasting.Witness.guess univ []), ?_, div_pos ?_ hC⟩
  · rw [chance, filter_false_of_mem fun Δ _ h => ?_, card_empty, Nat.cast_zero, zero_div]
    have e := off_pass (fun _ => univ) (Lasting.Witness.guess (n := 1) (b := 1) univ) (Δ := Δ) (s := start)
      (Set.notMem_empty _) fun c => by simp [Lasting.Witness.guess, start, Subsingleton.elim c 0]
    have := congrArg State.verdicts (e.symm.trans h)
    simp [onPass, onFail] at this
  · refine Nat.cast_pos.2 (card_pos.2 ⟨fun _ _ => 1, mem_filter.2 ⟨mem_univ _, ?_⟩⟩)
    exact step_fail (Lasting.Witness.guess (n := 1) (b := 1) univ) (Δ := fun _ _ => 1) (s := start)
      (Set.notMem_empty _) fun h => absurd (h 0) (by simp [Lasting.Witness.guess])

/-! ## A guess on the columns that the table names -/

variable {N : Size} (h : Fin N.m) (r : Fin N.R) (j : Fin N.f)

/-- One point. Its value is a uniform set of columns, rare for the families that name it at the prover `j`. -/
def sets : Table N Unit (fun _ : Empty => Unit) fun _ : Unit => Finset (Fin N.n) :=
  ⟨.pure (), fun _ => .pure (), fun _ => unif _, fun _ _ J _ _ => .ret {J j}⟩

/-- The player records the value, names the digits `d` on its columns, and passes. -/
def guesser (d : N.Row) : Player N Unit (fun _ : Empty => Unit) fun _ : Unit => Finset (Fin N.n) :=
  .ask (.look h ()) fun y => .ask (.test ⟨((h, r), j), fun c => if c ∈ y then {d c} else univ⟩) fun _ =>
    .ask (.pass h r {j}) .ret

theorem sets_one : (sets j).OneSet := fun _ _ _ => rfl

theorem sets_rare : (sets j).Rare (1 / 2 ^ N.n) := fun _ _ J _ _ => ⟨trivial, by
  show (unif (Finset (Fin N.n))).toOuterMeasure {J j} ≤ _
  rw [PMF.toOuterMeasure_apply_singleton, unif_apply, Fintype.card_finset, Fintype.card_fin, one_div,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two]
  simp⟩

theorem guesser_calls (d : N.Row) :
    Law.Calls (Move.oracle N) (guesser h r j d) 0 ∧ Law.Calls (Move.looks N) (guesser h r j d) 1 :=
  ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩

theorem guesser_wins (hb : 1 ≤ N.b) (d : (N.Pair → N.Row) → N.Row) :
    (mean (unif (N.Pair → N.Row)) fun Δ => mean (unif (Finset (Fin N.n))) fun y =>
      Common.ind (∀ c ∈ y, Δ ((h, r), j) c = d Δ c)) ≤ (sets j).chanceWith fun Δ => guesser h r j (d Δ) := by
  rw [Table.chanceWith, ← mean_true]
  refine le_of_le_of_eq ?_ (mean_bind (.pure ()) _ _).symm
  rw [mean_pure]
  refine le_of_le_of_eq ?_ (mean_bind (unif (N.Pair → N.Row)) _ _).symm
  refine mean_mono _ fun Δ _ => le_of_le_of_eq (mean_mono _ fun y _ => ?_) (mean_bind _ _ _).symm
  by_cases e : ∀ c ∈ y, Δ ((h, r), j) c = d Δ c
  swap
  · exact (Common.ind_neg e).trans_le zero_le
  let t : Test N.Pair (Fin N.n) (Fin (2 ^ N.b)) := ⟨((h, r), j), fun c => if c ∈ y then {d Δ c} else univ⟩
  have hs : step (fun _ => t) Δ start = onPass start t :=
    step_pass _ (Set.notMem_empty _) fun c => by by_cases hc : c ∈ y <;> simp [t, hc, e]
  have hJ : family (onPass start t) h r {j} j = y := by
    ext c
    have : N.b ≠ 0 := by omega
    by_cases hc : c ∈ y <;> simp [family, State.known, onPass, t, start, hc, this]
  show _ ≤ mean (lazy _ ((passed (Y := fun _ : Unit => Finset (Fin N.n))
    ⟨step (fun _ => t) Δ start, [(h, ⟨(), y⟩)], []⟩ h r {j}).joined.anyM _) _) _
  rw [hs, passed, if_pos (by exact fun _ _ => Set.notMem_empty _)]
  simp [sets, hJ, Search.others, Prog.serve, Functor.map, bind, pure, Prog.bind, lazy, Common.ind_le_one]

theorem guess_le (hb : 1 ≤ N.b) : .ofReal (theta N.n N.b * (1 / 2 ^ N.n)) ≤ (sets j).chance (guesser h r j 0) := by
  refine le_trans (le_of_eq ?_) (guesser_wins h r j hb fun _ => 0)
  have C0 : (Fintype.card (N.Pair → N.Row) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have one (y : Finset (Fin N.n)) : mean (unif (N.Pair → N.Row)) (fun Δ => Common.ind (∀ c ∈ y, Δ ((h, r), j) c = (0 : N.Row) c)) =
      ((2 ^ N.b : ℝ≥0∞)⁻¹) ^ #y := by
    let i : Index N := (h, some r, fun k => if k = j then y else ∅)
    have e : #(cell i.cols fun _ _ => ({0} : Finset (Fin (2 ^ N.b)))) = least i.cols := by
      rw [card_cell]
      exact prod_congr (by congr) fun p _ => prod_congr rfl fun c _ => by split_ifs; exacts [rfl, Fintype.card_fin _]
    have w : ∏ p, ((2 ^ N.b : ℝ≥0∞)⁻¹) ^ #(i.cols p) = ((2 ^ N.b : ℝ≥0∞)⁻¹) ^ #y := by
      refine (weight_some h r _).trans ((prod_eq_single j (fun k _ hk => ?_) (by simp)).trans ?_) <;> simp [*]
    rw [mean_unif, ← w, eq_comm, ENNReal.eq_div_iff C0 (ENNReal.natCast_ne_top _), ← least_le, ← e, cell, card_filter]
    push_cast
    refine sum_congr rfl fun Δ _ => Eq.trans (by congr) (ind_congr (p := ∀ p, ∀ c ∈ i.cols p, Δ p c ∈ ({0} : Finset _))
      ⟨fun a c hc => ?_, fun a p c hc => ?_⟩)
    · simpa using a ((h, r), j) c (by simpa [i, Index.cols] using hc)
    · obtain ⟨⟨h', r'⟩, j'⟩ := p
      simp only [i, Index.cols, Option.some.injEq] at hc
      split_ifs at hc with h1 h2
      · obtain ⟨rfl, rfl⟩ := h1
        subst h2
        simpa using a c hc
      all_goals simp at hc
  rw [mean_comm]
  simp only [one]
  have := Fintype.sum_pow_mul_eq_add_pow (Fin N.n) ((2 ^ N.b : ℝ≥0∞)⁻¹) 1
  simp only [one_pow, mul_one, Fintype.card_fin] at this
  rw [mean_unif, this, Fintype.card_finset, Fintype.card_fin, theta, mul_one_div,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_add zero_le_one (by positivity), add_comm, ENNReal.ofReal_one, one_div,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  simp

/-- For one party, store and prover the bound is met: a player with one record and no other call has just the chance
`φ_q ε`. -/
theorem tight (n b : ℕ) (hb : 1 ≤ b) : let N : Size := ⟨1, 1, 1, n, b⟩
    ∃ (Γ : Table N Unit (fun _ : Empty => Unit) fun _ : Unit => Finset (Fin n)) (A : _), Γ.Rare (1 / 2 ^ n) ∧ Γ.OneSet ∧
      Law.Calls (Move.oracle N) A 0 ∧ Law.Calls (Move.looks N) A 1 ∧ Γ.chance A = .ofReal (N.phi * (1 / 2 ^ n)) := by
  intro N
  let o : Fin 1 := 0
  have c := guesser_calls (N := N) o o o 0
  refine ⟨sets (N := N) o, _, sets_rare _, sets_one _, c.1, c.2, le_antisymm ?_ ?_⟩
  · simpa using ((quantumClaim N _ _ _ _ _ _).2 1 _ (sets_rare (N := N) o) (sets_one _)).2 _ 0 c.1 c.2
  · refine le_trans (le_of_eq ?_) (guess_le (N := N) o o o hb)
    simp [Size.phi, N]

/-- Control: the factor is needed. At 17 of 25, `2^10` stores and 31 columns of 11 bits, a player with one record and no
other call has a chance over `1.015 ε`, where Search alone gives `ε`. -/
theorem factor_needed : let N : Size := ⟨9, 2 ^ 10, 16, 31, 11⟩
    ∃ (Γ : Table N Unit (fun _ : Empty => Unit) fun _ : Unit => Finset (Fin 31)) (A : _), Γ.Rare (1 / 2 ^ 31) ∧ Γ.OneSet ∧
      Law.Calls (Move.oracle N) A 0 ∧ Law.Calls (Move.looks N) A 1 ∧ .ofReal (1.015 * (1 / 2 ^ 31)) < Γ.chance A := by
  intro N
  have c := guesser_calls (N := N) (0 : Fin 9) (0 : Fin (2 ^ 10)) (0 : Fin 16) 0
  refine ⟨sets (N := N) _, _, sets_rare _, sets_one _, c.1, c.2, lt_of_lt_of_le ?_ (guess_le _ _ _ (by norm_num))⟩
  rw [ENNReal.ofReal_lt_ofReal_iff (by unfold theta; positivity)]
  norm_num [theta, N]

/-- Control: a player that reads the digits. At 17 of 25, `2^10` stores and 31 columns of 11 bits it wins for sure with one
record and no other call, where the bound for a player that is fixed before the digits is under `2^-19`. -/
theorem digits_read : let N : Size := ⟨9, 2 ^ 10, 16, 31, 11⟩
    ∃ (Γ : Table N Unit (fun _ : Empty => Unit) fun _ : Unit => Finset (Fin 31)) (A : _ → _), Γ.Rare (1 / 2 ^ 31) ∧ Γ.OneSet ∧
      (∀ Δ, Law.Calls (Move.oracle N) (A Δ) 0 ∧ Law.Calls (Move.looks N) (A Δ) 1) ∧ Γ.chanceWith A = 1 ∧
      N.phi * (1 / 2 ^ 31) < 1 / 2 ^ 19 := by
  intro N
  let p : N.Pair := (((0 : Fin 9), (0 : Fin (2 ^ 10))), (0 : Fin 16))
  refine ⟨sets (N := N) p.2, fun Δ => guesser p.1.1 p.1.2 p.2 (Δ p), sets_rare _, sets_one _, fun Δ => guesser_calls _ _ _ _,
    le_antisymm (PMF.coe_le_one _ _) (le_trans (le_of_eq ?_) (guesser_wins p.1.1 p.1.2 p.2 (by norm_num) fun Δ => Δ p)), ?_⟩
  · simp [p]
  · norm_num [Size.phi, theta, N]

end Glaze.Families.Witness

end
