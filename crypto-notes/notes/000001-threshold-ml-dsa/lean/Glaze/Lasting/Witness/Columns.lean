import Glaze.Lasting.Proof.ColumnsChoice

/-! # Plays that meet the bounds on known columns, and controls

One pair is enough. A guess of `g` digits at once meets the bound on known columns, and a guess on the columns that the
fresh value names meets the factor `φ`. Both bounds fail if a condition is dropped. -/

noncomputable section

namespace Glaze.Lasting.Witness

open Finset
open scoped Classical

/-- The event of `KnownClaim`. -/
def Reaches {V f n b : ℕ} (g : ℕ) (σ : Strategy V f n b) (Δ : Digits V f n b) : Prop :=
  ∃ t p, p ∉ (play σ Δ start t).marked ∧ g ≤ ((play σ Δ start t).known p).card

/-- The event of `ChoiceClaim`, for events `B` that may also read the digits. -/
def Chooses {V f n b : ℕ} {Fresh : Type} (σ : Strategy V f n b) (t₀ : ℕ) (v : List Bool → Fin V)
    (S : List Bool → Finset (Fin f)) (B : Digits V f n b → List Bool → (Fin f → Finset (Fin n)) → Fresh → Prop)
    (τ : Fresh → Strategy V f n b) (ω : Digits V f n b × Fresh) : Prop :=
  let s₀ := play σ ω.1 start t₀
  let h := s₀.verdicts
  ∃ t, let s := play (τ ω.2) ω.1 s₀ t
    (∀ j ∈ S h, (v h, j) ∉ s.marked) ∧ B ω.1 h (fun j => if j ∈ S h then s.known (v h, j) else ∅) ω.2

/-- The strategy that guesses the digit 0 on the columns of `J` and leaves the others honest. -/
def guess {n b : ℕ} (J : Finset (Fin n)) : Strategy 1 1 n b := fun _ => ⟨(0, 0), fun c => if c ∈ J then {0} else univ⟩

theorem sum_ind {α : Type} [Fintype α] (E : α → Prop) [DecidablePred E] : ∑ x, ind (E x) = (univ.filter E).card := by
  rw [card_filter, Nat.cast_sum]
  exact sum_congr rfl fun x _ => by by_cases h : E x <;> simp [ind, h]

theorem mem_onPass {Pair Col Digit : Type} (s : State Pair Col Digit) (t : Test Pair Col Digit) (c : Col) (x : Digit) :
    x ∈ (onPass s t).fits t.pair c ↔ x ∈ s.fits t.pair c ∧ x ∈ t.pass c := by
  simp [onPass]

theorem sum_guess {n b : ℕ} (J : Finset (Fin n)) :
    ∑ Δ : Digits 1 1 n b, ind (∀ c ∈ J, Δ (0, 0) c = 0) = Fintype.card (Digits 1 1 n b) / (2 ^ b) ^ J.card := by
  have e : (univ.filter fun Δ : Digits 1 1 n b => ∀ c ∈ J, Δ (0, 0) c = 0) =
      Fintype.piFinset fun _ => Fintype.piFinset fun c => if c ∈ J then {0} else univ := by
    ext Δ
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine ⟨fun h p c => ?_, fun h c hc => by simpa [hc] using h (0, 0) c⟩
    obtain rfl : p = (0, 0) := Subsingleton.elim _ _
    by_cases hc : c ∈ J <;> simp [hc, h]
  have c := card_add_card_compl J
  rw [Fintype.card_fin] at c
  have c' : (Fintype.piFinset fun c => if c ∈ J then {0} else (univ : Finset (Fin (2 ^ b)))).card = (2 ^ b) ^ Jᶜ.card := by
    rw [Fintype.card_piFinset, ← prod_mul_prod_compl J, prod_eq_one fun c hc => by simp [hc], one_mul,
      prod_congr rfl (g := fun _ => 2 ^ b) fun c hc => by simp [mem_compl.1 hc], prod_const]
  have c'' : Fintype.card (Digits 1 1 n b) = (2 ^ b) ^ Jᶜ.card * (2 ^ b) ^ J.card := by
    rw [← pow_add, add_comm, c]; simp
  rw [sum_ind, e, Fintype.card_piFinset, c', c'', eq_div_iff (by positivity)]
  simp

theorem guess_passes {n b : ℕ} (J : Finset (Fin n)) (Δ : Digits 1 1 n b) (h : ∀ c ∈ J, Δ (0, 0) c = 0) :
    (0, 0) ∉ (play (guess J) Δ start 1).marked ∧ J ⊆ (play (guess J) Δ start 1).known (0, 0) ∧
      (1 ≤ b → (play (guess J) Δ start 1).known (0, 0) = J) := by
  have e : play (guess J) Δ start 1 = onPass start (guess J []) :=
    step_pass (guess J) (Set.notMem_empty _) fun c => by by_cases hc : c ∈ J <;> simp [guess, hc, h]
  rw [e]
  refine ⟨Set.notMem_empty _, fun c hc => by simp [State.known, onPass, guess, start, hc], fun hb => ?_⟩
  ext c
  have : b ≠ 0 := by omega
  by_cases hc : c ∈ J <;> simp [State.known, onPass, guess, start, hc, this]

/-- For one pair the bound on known columns is met: a guess of `g` digits at once makes them known with chance `2^(-g b)`. -/
theorem known_met {n b g : ℕ} (hg : g ≤ n) : ∃ σ : Strategy 1 1 n b, chance (Reaches g σ) = 1 / 2 ^ (g * b) := by
  obtain ⟨J, -, hJ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := g) (by simpa using hg)
  refine ⟨guess J, le_antisymm ((knownClaim 1 1 n b g (guess J)).trans (by simp)) ?_⟩
  have hC : (0 : ℝ) < Fintype.card (Digits 1 1 n b) := by exact_mod_cast Fintype.card_pos
  rw [chance_eq, le_div_iff₀ hC, mul_comm g, pow_mul, ← hJ, one_div_mul_eq_div, ← sum_guess]
  exact sum_le_sum fun Δ _ => ind_mono fun h =>
    ⟨1, (0, 0), (guess_passes J Δ h).1, card_le_card (guess_passes J Δ h).2.1⟩

/-- With 31 columns of 11 bits a prover makes nine columns known with chance `2^-99`. -/
theorem nine_known : ∃ σ : Strategy 1 1 31 11, chance (Reaches 9 σ) = 1 / 2 ^ 99 := known_met (by norm_num)

/-- The factor `φ` is met for one pair. The fresh value is a uniform set of columns, the event of a family is that it
equals this set, with chance `ε = 2^-n`, and the prover guesses the digits of the set that shows. Its chance is `ϑ ε = φ ε`. -/
theorem choice_met {n b : ℕ} (hb : 1 ≤ b) :
    let B := fun (_ : List Bool) (J : Fin 1 → Finset (Fin n)) (x : Finset (Fin n)) => J 0 = x
    let E := Chooses (b := b) (guess ∅) 0 (fun _ => 0) (fun _ => univ) (fun _ => B) guess
    (∀ h J, chance (B h J) ≤ 1 / 2 ^ n) ∧ chance E = phi 1 1 n b * (1 / 2 ^ n) ∧ chance E = theta n b * (1 / 2 ^ n) := by
  intro B E
  have hB : ∀ h J, chance (B h J) ≤ 1 / 2 ^ n := fun h J => by
    rw [chance_eq, sum_ind, show univ.filter (B h J) = {J 0} from by ext; simp [B, eq_comm]]
    simp
  have up : chance E ≤ phi 1 1 n b * (1 / 2 ^ n) :=
    choiceClaim 1 1 n b _ _ (guess ∅) 0 (fun _ => 0) (fun _ => univ) B guess hb hB
  have le : phi 1 1 n b * (1 / 2 ^ n) ≤ theta n b * (1 / 2 ^ n) :=
    mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (by simp)) (by positivity)
  have low : theta n b * (1 / 2 ^ n) ≤ chance E := by
    have hC : (0 : ℝ) < Fintype.card (Digits 1 1 n b) := by exact_mod_cast Fintype.card_pos
    have : ∑ x : Finset (Fin n), ∑ Δ : Digits 1 1 n b, ind (∀ c ∈ x, Δ (0, 0) c = 0) ≤ ∑ x, ∑ Δ, ind (E (Δ, x)) :=
      sum_le_sum fun x _ => sum_le_sum fun Δ _ => ind_mono fun h => ⟨1, fun j _ => by
        obtain rfl : j = 0 := Subsingleton.elim _ _
        exact (guess_passes x Δ h).1, (if_pos (mem_univ _)).trans ((guess_passes x Δ h).2.2 hb)⟩
    have sum : ∑ x : Finset (Fin n), (1 / 2 ^ b : ℝ) ^ x.card = theta n b := by
      rw [theta, ← Fin.prod_const n, prod_one_add, powerset_univ]
      simp only [prod_const]
    rw [sum_congr rfl fun x _ => by rw [sum_guess, div_eq_mul_one_div, ← one_div_pow], ← mul_sum, sum] at this
    rw [chance_eq, Fintype.sum_prod_type_right, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin,
      le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) this
    push_cast
    field_simp
  exact ⟨hB, le_antisymm up (le.trans low), le_antisymm (up.trans le) low⟩

/-- The factor is needed: with 31 columns of 11 bits the play of `choice_met` has chance over `1.015 ε`. -/
theorem factor_needed :
    let B := fun (_ : List Bool) (J : Fin 1 → Finset (Fin 31)) (x : Finset (Fin 31)) => J 0 = x
    1.015 * (1 / 2 ^ 31) < chance (Chooses (b := 11) (guess ∅) 0 (fun _ => 0) (fun _ => univ) (fun _ => B) guess) := by
  intro B
  rw [(choice_met (n := 31) (b := 11) (by norm_num)).2.2]
  norm_num [theta]

/-- With one column of one bit the play of `choice_met` has chance `3/4`, against `ε = 1/2`. -/
theorem three_quarters :
    let B := fun (_ : List Bool) (J : Fin 1 → Finset (Fin 1)) (x : Finset (Fin 1)) => J 0 = x
    chance (Chooses (b := 1) (guess ∅) 0 (fun _ => 0) (fun _ => univ) (fun _ => B) guess) = 3 / 4 := by
  intro B
  rw [(choice_met (n := 1) (b := 1) le_rfl).2.2]
  norm_num [theta]

/-- Control: events that read the digits. With one column of one bit, let the event of the empty family be that the fresh
bit differs from the digit, and that of the other family that it is equal. Each has chance `1/2` at each fixed digit. A
prover that guesses the fresh bit meets the event for sure, over `φ/2`. -/
theorem reads_digits :
    let B := fun (Δ : Digits 1 1 1 1) (_ : List Bool) (J : Fin 1 → Finset (Fin 1)) (x : Fin (2 ^ 1)) =>
      (J 0 = ∅ ↔ x ≠ Δ (0, 0) 0)
    let τ : Fin (2 ^ 1) → Strategy 1 1 1 1 := fun x _ => ⟨(0, 0), fun _ => {x}⟩
    (∀ Δ h J, chance (B Δ h J) ≤ 1 / 2) ∧
      phi 1 1 1 1 * (1 / 2) < chance (Chooses (guess ∅) 0 (fun _ => 0) (fun _ => univ) B τ) := by
  intro B τ
  refine ⟨fun Δ h J => ?_, ?_⟩
  · rw [chance_eq]
    have two : ∀ y : Fin (2 ^ 1), y = 0 ∨ y = 1 := by decide
    change (∑ x : Fin 2, _) / _ ≤ _
    rw [Fin.sum_univ_two]
    by_cases hJ : J 0 = ∅ <;> rcases two (Δ (0, 0) 0) with e | e <;> simp [B, ind, hJ, e]
  · have all : ∀ ω, Chooses (guess ∅) 0 (fun _ => 0) (fun _ => univ) B τ ω := by
      rintro ⟨Δ, x⟩
      by_cases hx : x = Δ (0, 0) 0
      · have e : play (τ x) Δ start 1 = onPass start (τ x []) :=
          step_pass (τ x) (Set.notMem_empty _) fun c => by
            obtain rfl : c = 0 := Subsingleton.elim _ _
            exact mem_singleton.2 hx.symm
        refine ⟨1, fun j _ => ?_, ?_⟩
        · change _ ∉ (play (τ x) Δ start 1).marked
          rw [e]; exact Set.notMem_empty _
        · change (if (0 : Fin 1) ∈ univ then (play (τ x) Δ start 1).known (0, 0) else ∅) = ∅ ↔ x ≠ Δ (0, 0) 0
          rw [e]
          simp [State.known, onPass, τ, start, hx]
      · refine ⟨0, fun j _ => Set.notMem_empty _, ?_⟩
        change (if (0 : Fin 1) ∈ univ then (start : State (Fin 1 × Fin 1) (Fin 1) (Fin (2 ^ 1))).known (0, 0) else ∅) = ∅ ↔
          x ≠ Δ (0, 0) 0
        simp [State.known, start, hx]
    rw [chance_eq, sum_congr rfl fun ω _ => ind_pos (all ω), sum_const, card_univ, nsmul_eq_mul, mul_one,
      div_self (by exact_mod_cast Fintype.card_ne_zero)]
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by norm_num)).trans_lt ?_
    norm_num [theta]

/-- A test after which all marks are lost. -/
def stepLost {Pair Col Digit : Type} (σ : List Bool → Test Pair Col Digit) (Δ : Pair → Col → Digit)
    (s : State Pair Col Digit) : State Pair Col Digit := { step σ Δ s with marked := ∅ }

/-- Control: if marks are lost after each test, a prover that tries all digit vectors in turn comes to know all columns
for sure. -/
theorem marks_lost (n b : ℕ) : ∃ σ : Strategy 1 1 n b, ∀ Δ : Digits 1 1 n b,
    ∃ t, ((stepLost σ Δ)^[t] start).known (0, 0) = univ := by
  let e := Fintype.equivFin (Fin n → Fin (2 ^ b))
  let σ : Strategy 1 1 n b := fun h =>
    ⟨(0, 0), fun c => if hh : h.length < Fintype.card (Fin n → Fin (2 ^ b)) then {e.symm ⟨_, hh⟩ c} else univ⟩
  refine ⟨σ, fun Δ => ?_⟩
  have inv : ∀ t, ((stepLost σ Δ)^[t] start).marked = ∅ ∧ ((stepLost σ Δ)^[t] start).verdicts.length = t ∧
      ∀ c, Δ (0, 0) c ∈ ((stepLost σ Δ)^[t] start).fits (0, 0) c := by
    intro t
    induction t with
    | zero => exact ⟨rfl, rfl, fun c => mem_univ _⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      generalize (stepLost σ Δ)^[t] start = s at ih
      have hm : (σ s.verdicts).pair ∉ s.marked := by rw [ih.1]; exact Set.notMem_empty _
      refine ⟨rfl, ?_⟩
      unfold stepLost
      by_cases hp : ∀ c, Δ (σ s.verdicts).pair c ∈ (σ s.verdicts).pass c
      · rw [step_pass σ hm hp]
        exact ⟨congrArg (· + 1) ih.2.1, fun c => (mem_onPass s (σ s.verdicts) c _).2 ⟨ih.2.2 c, hp c⟩⟩
      · rw [step_fail σ hm hp]
        exact ⟨congrArg (· + 1) ih.2.1, ih.2.2⟩
  refine ⟨e (Δ (0, 0)) + 1, ?_⟩
  rw [Function.iterate_succ_apply']
  obtain ⟨h1, h2, h3⟩ := inv (e (Δ (0, 0)))
  generalize (stepLost σ Δ)^[e (Δ (0, 0))] start = s at h1 h2 h3
  have hs : ∀ c, (σ s.verdicts).pass c = {Δ (0, 0) c} := fun c => by
    simp only [σ, h2, Fin.is_lt, dif_pos, Fin.eta, Equiv.symm_apply_apply]
  unfold stepLost
  rw [step_pass σ (by rw [h1]; exact Set.notMem_empty _) fun c => by rw [hs]; exact mem_singleton_self _]
  refine eq_univ_of_forall fun c => mem_filter.2 ⟨mem_univ _, card_eq_one.2 ⟨Δ (0, 0) c, Finset.ext fun x => ?_⟩⟩
  refine (mem_onPass s (σ s.verdicts) c x).trans ?_
  rw [hs]
  exact ⟨fun h => h.2, fun h => ⟨mem_singleton.1 h ▸ h3 c, h⟩⟩

/-- Control at 31 columns of 11 bits: if marks are lost after each test, an unmarked pair reaches nine known columns with
chance 1, over the bound `2^-99`. -/
theorem marks_needed : ∃ σ : Strategy 1 1 31 11, 1 / 2 ^ 99 < chance fun Δ : Digits 1 1 31 11 =>
    ∃ t p, p ∉ ((stepLost σ Δ)^[t + 1] start).marked ∧ 9 ≤ (((stepLost σ Δ)^[t + 1] start).known p).card := by
  obtain ⟨σ, h⟩ := marks_lost 31 11
  refine ⟨σ, ?_⟩
  rw [chance_eq, sum_congr rfl fun Δ _ => ind_pos ?_, sum_const, card_univ, nsmul_eq_mul, mul_one,
    div_self (by exact_mod_cast Fintype.card_ne_zero)]
  · norm_num
  obtain ⟨t, ht⟩ := h Δ
  cases t with
  | zero =>
    have := ht.ge (mem_univ 0)
    simp [State.known, start] at this
  | succ t =>
    refine ⟨t, (0, 0), ?_, by rw [ht]; simp⟩
    rw [Function.iterate_succ_apply']
    exact Set.notMem_empty _

/-- A prover that alters nothing learns nothing: with digits of one bit or more it never has a known column. -/
theorem idle_never {n b : ℕ} (hb : 1 ≤ b) (Δ : Digits 1 1 n b) : ¬ Reaches 1 (guess ∅) Δ := by
  have inv : ∀ t, (play (guess ∅) Δ start t).marked = ∅ ∧ ∀ p c, (play (guess ∅) Δ start t).fits p c = univ := by
    intro t
    induction t with
    | zero => exact ⟨rfl, fun _ _ => rfl⟩
    | succ t ih =>
      rw [play, Function.iterate_succ_apply']
      change (step _ Δ (play (guess ∅) Δ start t)).marked = ∅ ∧ ∀ p c, (step _ Δ (play (guess ∅) Δ start t)).fits p c = univ
      rw [step_pass _ (by rw [ih.1]; exact Set.notMem_empty _) fun c => by simp [guess]]
      refine ⟨ih.1, fun p c => eq_univ_of_forall fun x => ?_⟩
      obtain rfl : p = (0, 0) := Subsingleton.elim _ _
      exact (mem_onPass _ (guess ∅ _) c x).2 ⟨by rw [ih.2]; exact mem_univ _, by simp [guess]⟩
  rintro ⟨t, p, -, h⟩
  have : b ≠ 0 := by omega
  simp [State.known, (inv t).2, this] at h

end Glaze.Lasting.Witness

end
