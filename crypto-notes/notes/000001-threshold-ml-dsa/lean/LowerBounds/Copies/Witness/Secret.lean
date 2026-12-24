import LowerBounds.Copies.Proof.Secret
import LowerBounds.Copies.Proof.Count
/-! # Secret rules: witnesses and controls -/
noncomputable section
namespace LowerBounds.Copies.Secret.Witness
open Finset Equiv Classical LowerBounds.Copies LowerBounds.Copies.Secret

/-! ## Disjoint sets -/

/-- With chance `ε` no point is named, and else a uniform point is. -/
def mix (N : ℕ) (ε : ℝ) : Option (Fin N) → ℝ := fun ω => ω.elim ε fun _ => (1 - ε) / N

/-- If no point is named all sets count, and else the sets that hold the named point. -/
def star {N : ℕ} : Option (Fin N) → Finset (Fin N) → ℝ := fun ω X => ω.elim 1 fun x => if x ∈ X then 1 else 0

/-- **Witness.** A secret named point, lifted with chance `ε`, meets the premises, and a uniform set counts with mean
`ε + (1 - ε) r / N`. This is the bound itself at `ε = 0`, and for every `ε` at `N = 2 r`. -/
theorem sets_tight {N r : ℕ} {ε : ℝ} (hr : 0 < r) (h : 2 * r ≤ N) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    IsDist (mix N ε) ∧ (∀ ω (X : Finset (Fin N)), 0 ≤ star ω X ∧ star ω X ≤ 1) ∧
    (∀ X X' : Finset (Fin N), Disjoint X X' → ∑ ω, mix N ε ω * (star ω X * star ω X') ≤ ε) ∧
    (∑ X ∈ powersetCard r univ, ∑ ω, mix N ε ω * star ω X) / N.choose r = ε + (1 - ε) * r / N ∧
    (ε = 0 ∨ N = 2 * r → ε + (1 - ε) * r / N = r / N + (N - 2 * r + 1) * ε / 2) := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine ⟨⟨fun ω => ?_, ?_⟩, fun ω X => ?_, fun X X' hd => ?_, ?_, ?_⟩
  · cases ω with
    | none => exact h0
    | some x => exact div_nonneg (by linarith) N0.le
  · simp [mix, Fintype.sum_option]; field_simp; ring
  · cases ω with
    | none => simp [star]
    | some x => by_cases hx : x ∈ X <;> simp [star, hx]
  · rw [Fintype.sum_option, sum_eq_zero fun x _ => ?_]
    · simp [mix, star]
    · by_cases hx : x ∈ X
      · simp [star, disjoint_left.1 hd hx]
      · simp [star, hx]
  · have c0 : (0 : ℝ) < N.choose r := by exact_mod_cast Nat.choose_pos (by omega)
    rw [sum_congr rfl fun X hX => show _ = ε + (1 - ε) * r / N from ?_]
    · simp; field_simp
    · simp [Fintype.sum_option, mix, star, (mem_powersetCard.1 hX).2]; ring
  · rintro (rfl | rfl)
    · simp
    · have : (0 : ℝ) < r := by exact_mod_cast hr
      push_cast; field_simp; ring

/-- **Control.** Among 3 points no two sets of 2 are disjoint, so `p = 1` meets the other premises at `ε = 0`, and its mean
passes `2 / 3`. -/
theorem room_needed : (∀ X X' : Finset (Fin 3), #X = 2 → #X' = 2 → Disjoint X X' → ∑ _ω : Unit, (1 : ℝ) * (1 * 1) ≤ 0) ∧
    ¬ (∑ _X ∈ powersetCard 2 (univ : Finset (Fin 3)), ∑ _ω : Unit, (1 : ℝ) * 1) / (3 : ℕ).choose 2 ≤
      (2 : ℕ) / (3 : ℕ) + ((3 : ℕ) - 2 * (2 : ℕ) + 1) * 0 / 2 := by
  refine ⟨fun X X' h1 h2 hd => ?_, by norm_num⟩
  have := card_le_univ (X ∪ X')
  rw [card_union_of_disjoint hd, Fintype.card_fin] at this
  omega

/-! ## The game -/

variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {N f : ℕ}

theorem chance_of_iff (μ : Ω → ℝ) {A : Ω → Prop} (s : Finset Ω) (h : ∀ ω, A ω ↔ ω ∈ s) : chance μ A = ∑ ω ∈ s, μ ω :=
  sum_congr (by ext ω; simp [h]) fun _ _ => rfl

/-- If the state is all coins, the tie on average says that both sets finish with chance at most `ε`. -/
theorem tied_all_coins (rule : Ω → Rule (Fin N)) (ε : ℝ) : TiedOnAverage μ rule (fun _ => id) f ε ↔
    ∀ h F F', #(F ∩ F') ≤ f → chance μ (fun ω => Finishes rule h F ω ∧ Finishes rule h F' ω) ≤ ε := by
  have e : ∀ A B : Ω → Prop, ∑ ω, μ ω * (given μ id A ω * given μ id B ω) = chance μ fun ω => A ω ∧ B ω := fun A B => by
    rw [chance_eq]
    refine sum_congr rfl fun ω _ => ?_
    have g : ∀ A : Ω → Prop, given μ id A ω = (if A ω then μ ω else 0) / μ ω := fun A => by
      rw [given, chance_of_iff μ (A := fun ω' => id ω' = id ω) {ω} (by simp),
        chance_of_iff μ (if A ω then {ω} else ∅) fun ω' => ?_]
      · split_ifs <;> simp
      · by_cases e : ω' = ω <;> by_cases h : A ω <;> simp [e, h]
    rw [g, g]
    by_cases h0 : μ ω = 0
    · simp [h0]
    · by_cases hA : A ω <;> by_cases hB : B ω <;> simp [hA, hB, h0]
  simp only [TiedOnAverage, e]

/-- **Witness.** Rules that are tied for each value of the coins are tied on average with `ε = 0`. -/
theorem public_met (rule : Ω → Rule (Fin N)) (ht : ∀ ω h, Tied f 1 (rule ω h)) :
    TiedOnAverage μ rule (fun _ => id) f 0 := by
  refine (tied_all_coins rule 0).2 fun h F F' hc => le_of_eq ?_
  refine chance_of_iff μ ∅ fun ω => iff_of_false ?_ (by simp)
  rintro ⟨⟨E, hE, h1⟩, E', hE', h2⟩
  refine ht ω h ![E, E'] (fun i => by fin_cases i; exacts [hE, hE']) _ hc fun i j hij => ?_
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact inter_subset_inter h1 h2
  · exact (inter_comm _ _).le.trans (inter_subset_inter h1 h2)
  · exact absurd rfl hij

/-- **Witness at 17 of 25.** The rule of majorities meets the premise with 16 corrupt parties and `ε = 0`. The blind scheduler
blocks 3 of its batches with chance 0.27 or more, and no scheduler blocks 5. -/
theorem majorities_met : let rule : Unit → Rule (Fin 25) := fun _ => majorities 16
    TiedOnAverage (fun _ => 1) rule (fun _ => id) 16 0 ∧
    0.27 ≤ blockedChance (fun _ => 1) rule (unused 16 1 3) 3 ∧
    ∀ R, (∀ σ, Live 17 (R σ)) → blockedChance (fun _ => 1) rule R 5 = 0 := by
  intro rule
  obtain ⟨h2, h3⟩ := unclockedUpper 25 17 16 (by norm_num)
  have ht : TiedOnAverage (fun _ : Unit => 1) rule (fun _ => id) 16 0 := public_met _ fun _ => h2
  refine ⟨ht, ((atBLS Unit Unit _ 0 ⟨by simp, by simp⟩ (by norm_num)).1 _ _ ht).2, fun R hR => ?_⟩
  rw [blockedChance, sum_eq_zero, zero_div]
  exact fun σ _ => sum_eq_zero fun _ hω => absurd (h3 _ 4 (hR σ) (mem_filter.1 hω).2) (by norm_num)

/-- Each batch needs one secret party. -/
def secretParty (N : ℕ) : Fin N → Rule (Fin N) := fun x _ => {E | x ∈ E}

/-- **Witness with a secret.** A rule that needs one secret uniform party is tied on average with `ε = f / N`, and is not tied
once the party is known. At 2 of 100 with one corrupt party, the bound for one batch is 0.49 and the true chance is 0.5. -/
theorem secret_met : TiedOnAverage (fun _ => 1 / N) (secretParty N) (fun _ => id) f (f / N) ∧
    (0 < f → ∀ x h, ¬ Tied f 1 (secretParty N x h)) ∧
    blockedChance (fun _ => 1 / 100) (secretParty 100) (halving 1 1) 1 = 1 / 2 := by
  have fin : ∀ {N : ℕ} h F x, Finishes (secretParty N) h F x ↔ x ∈ F := fun h F x =>
    ⟨fun ⟨_, h1, h2⟩ => h2 h1, fun hx => ⟨F, hx, subset_rfl⟩⟩
  refine ⟨(tied_all_coins _ _).2 fun h F F' hc => ?_, fun hf x h ht => ?_, ?_⟩
  · rw [chance_of_iff _ (F ∩ F') (by simp [fin]), sum_const, nsmul_eq_mul, mul_one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)
  · exact ht (fun _ => {x}) (fun _ => mem_singleton_self x) {x} (by rw [card_singleton]; exact hf) fun _ _ _ => by simp
  · have one : ∀ σ : Perm (Fin 100),
        chance (fun _ => (1 / 100 : ℝ)) (fun x => Blocks (secretParty 100 x) (halving 1 1 σ) 1) = 1 / 2 := fun σ => by
      have : ({x | Blocks (secretParty 100 x) (halving 1 1 σ) 1} : Finset (Fin 100)) = ({x | 50 ≤ (σ x : ℕ)} : Finset _)ᶜ := by
        ext x
        have e : (Ico 0 1).biUnion (halving 1 1 σ) = ({x | 50 ≤ (σ x : ℕ)} : Finset _) := by
          ext y; simp [mem_halving]
        simp only [Blocks, Nat.lt_one_iff, forall_eq, e, mem_filter, mem_univ, true_and, mem_compl]
        exact ⟨fun h hx => h {x} (mem_singleton_self x) (by simpa using hx), fun h E hE hs => h (by simpa using hs hE)⟩
      rw [chance, this, sum_const, card_compl, card_from]
      norm_num
    have f0 : ((100 : ℕ).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    rw [blockedChance, sum_congr rfl fun σ _ => one σ, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel_left₀ _ f0]

/-- A coin that falls after the state is fixed: on heads any `T` parties finish, and on tails no set does. -/
def coin (N T : ℕ) : Bool → Rule (Fin N) := fun ω _ => {E | ω = true ∧ #E = T}

/-- **Witness and control.** Let heads have chance `κ`. Given a state that does not show the coin, the rule is tied on average
with `ε = κ²`, and each live scheduler blocks its batches with chance `1 - κ`. So a term in `ε` is needed, and at `κ = 1`,
where no tie is left, nothing is blocked. -/
theorem tie_needed {κ : ℝ} (h0 : 0 ≤ κ) (T j : ℕ) :
    TiedOnAverage (fun ω => cond ω κ (1 - κ)) (coin N T) (fun _ _ => ()) f (κ ^ 2) ∧
    ∀ R, (∀ σ, Live T (R σ)) → blockedChance (fun ω => cond ω κ (1 - κ)) (coin N T) R (j + 1) = 1 - κ := by
  refine ⟨fun h F F' _ => ?_, fun R hR => ?_⟩
  · have g : ∀ F ω, 0 ≤ given (fun ω => cond ω κ (1 - κ)) (fun _ => ()) (Finishes (coin N T) h F) ω ∧
        given (fun ω => cond ω κ (1 - κ)) (fun _ => ()) (Finishes (coin N T) h F) ω ≤ κ ∧
        given (fun ω => cond ω κ (1 - κ)) (fun _ => ()) (Finishes (coin N T) h F) ω =
          given (fun ω => cond ω κ (1 - κ)) (fun _ => ()) (Finishes (coin N T) h F) true := fun F ω => by
      have : ¬ Finishes (coin N T) h F false := fun ⟨_, h, _⟩ => by simp [coin] at h
      by_cases c : Finishes (coin N T) h F true <;> simp [given, chance_eq, this, c, h0]
    rw [Fintype.sum_bool, (g F false).2.2, (g F' false).2.2]
    have := mul_le_mul (g F true).2.1 (g F' true).2.1 (g F' true).1 h0
    rw [← add_mul]
    simpa [sq] using this
  · have one : ∀ σ, chance (fun ω => cond ω κ (1 - κ)) (fun ω => Blocks (coin N T ω) (R σ) (j + 1)) = 1 - κ := fun σ => by
      have heads : ¬ Blocks (coin N T true) (R σ) (j + 1) := fun hB => by
        obtain ⟨E, hE, hc⟩ := exists_subset_card_eq (hR σ j)
        exact hB j j.lt_succ_self E ⟨rfl, hc⟩ (by simpa using hE)
      have tails : Blocks (coin N T false) (R σ) (j + 1) := fun _ _ _ h => by simp [coin] at h
      simp [chance_eq, heads, tails]
    have f0 : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    rw [blockedChance, sum_congr rfl fun σ _ => one σ, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel_left₀ _ f0]
end LowerBounds.Copies.Secret.Witness
