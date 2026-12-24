import ExactSeeds.Proof.Gated
/-! # Loops with gates in turn: nonces drawn ahead, the standard's loop, and the rate -/
noncomputable section
namespace ExactSeeds.Proof.Gated
open Classical Finset Function Common Completes
open ExactSeeds.Proof.Loop
open LowerBounds.Exact (law fixedHash)
open scoped ENNReal

section Tools
variable {α : Type}
/-- The first `a` values of `u`, and then those of `v`. -/
def glue (a : ℕ) (u v : ℕ → α) (i : ℕ) : α := if i < a then u i else v (i - a)
theorem mean_many_add (p : PMF α) (d : α) (b : ℕ) : ∀ (a : ℕ) (F : (ℕ → α) → ℝ≥0∞),
    mean (many (a + b) p d) F = mean (many a p d) fun u => mean (many b p d) fun v => F (glue a u v)
  | 0, F => by rw [many_zero, mean_pure, zero_add]; rfl
  | a + 1, F => by
    simp only [Nat.add_right_comm a 1 b, many_succ, mean_bind, mean_map, mean_many_add p d b a]
    refine congrArg _ (funext fun x => congrArg _ (funext fun u => congrArg _ (funext fun v => congrArg F (funext fun i => ?_))))
    cases i <;> simp [glue, Loop.cons]
theorem firstSome_add {Q : Type} {R : Q → Type} (p : Prog Q R (Option α)) (b : ℕ) :
    ∀ a, firstSome p (a + b) = firstSome p a >>= fun o => o.elim (firstSome p b) fun x => pure (some x)
  | 0 => by rw [zero_add]; rfl
  | a + 1 => by
    rw [Nat.add_right_comm, firstSome_succ, firstSome_succ, bind_assoc, firstSome_add p b a]
    exact congrArg _ (funext fun o => by cases o <;> rfl)
theorem mean_firstSome (p : Loop.Closed (Option α)) (t : ℕ) (φ : Option α → ℝ≥0∞) : mean (law (firstSome p (t + 1))) φ =
    mean (law p) fun o => o.elim (mean (law (firstSome p t)) φ) fun x => φ (some x) := by
  rw [firstSome_succ, law_bind, mean_bind]
  exact congrArg _ (funext fun o => by cases o; exacts [rfl, by rw [Option.elim_some, law_pure, mean_pure]; rfl])
theorem mem_firstSome {p : Loop.Closed (Option α)} {x : α} : ∀ t, some x ∈ (law (firstSome p t)).support → some x ∈ (law p).support
  | 0, h => by rw [firstSome_zero, law_pure] at h; cases (PMF.mem_support_pure_iff _ _).1 h
  | t + 1, h => by
    rw [firstSome_succ, law_bind, PMF.mem_support_bind_iff] at h
    obtain ⟨_ | y, hy, h⟩ := h
    · exact mem_firstSome t h
    · rw [Option.elim_some, law_pure] at h
      exact (PMF.mem_support_pure_iff _ _).1 h ▸ hy
theorem firstSome_fails (p : Loop.Closed (Option α)) : ∀ t, mean (law (firstSome p t)) (fun o => ind ¬ o ≠ none) ≤
    mean (law p) (fun o => ind ¬ o ≠ none) ^ t
  | 0 => by rw [pow_zero]; exact mean_ind_le_one _ _
  | t + 1 => by
    rw [mean_firstSome, pow_succ', ← mean_mul_const]
    refine mean_mono _ fun o _ => ?_
    cases o with
    | none => exact (firstSome_fails p t).trans_eq (by rw [ind_pos (by simp), one_mul])
    | some x => exact (ind_neg (by simp)).le.trans zero_le
end Tools

variable (H : Bytes → Out) (σ : Slots) (A : Mat) (s : Pair) (mu : Bytes) (m g : ℕ)
/-- The first result among loops on blocks of `m` given nonces. -/
def blocks : ℕ → (ℕ → Vec 5 ℤ) → Option Sig
  | 0, _ => none
  | t + 1, y => (turn H σ A s mu ((List.range m).map y) g).elim (blocks t fun i => y (m + i)) some
variable {H σ A s mu m g}
theorem blocks_congr : ∀ (t : ℕ) {y y' : ℕ → Vec 5 ℤ}, (∀ i < t * m, y i = y' i) → blocks H σ A s mu m g t y = blocks H σ A s mu m g t y'
  | 0, _, _, _ => rfl
  | t + 1, y, y', h => by
    rw [blocks, blocks, List.map_congr_left fun i hi => h i (by have := List.mem_range.1 hi; rw [Nat.succ_mul]; omega),
      blocks_congr t fun i hi => h (m + i) (by rw [Nat.succ_mul]; omega)]
theorem ahead_blocks (φ : Option Sig → ℝ≥0∞) : ∀ t, (mean (many (t * m) (nonce 3) 0) fun kept => mean (many (t * m) (nonce 2) 0)
      fun fresh => φ (blocks H σ A s mu m g t fun i => join (kept i) (fresh i))) =
    mean (law (firstSome (gated (fixedHash H) σ A s mu m g) t)) φ
  | 0 => by simp only [blocks, mean_const, firstSome_zero, law_pure, mean_pure]
  | t + 1 => by
    rw [mean_firstSome, ← ahead, Nat.succ_mul, add_comm, mean_many_add]
    refine congrArg _ (funext fun u => ?_)
    simp only [mean_many_add _ _ (t * m) m]
    rw [mean_comm]
    refine congrArg _ (funext fun u' => ?_)
    have first (v v') : ((List.range m).map fun i => join (glue m u v i) (glue m u' v' i)) = (List.range m).map fun i => join (u i) (u' i) :=
      List.map_congr_left fun i hi => by simp only [glue, if_pos (List.mem_range.1 hi)]
    simp only [blocks, first]
    cases turn H σ A s mu ((List.range m).map fun i => join (u i) (u' i)) g with
    | none => simpa [glue] using ahead_blocks φ t
    | some x => simp only [Option.elim_some, mean_const]
variable (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4)
include h1 h2
theorem turns_eq (le : m ≤ g) (φ : Option Sig → ℝ≥0∞) : ∀ t, mean (law (firstSome (gated (fixedHash H) σ A s mu m g) t)) φ =
    mean (law (firstSome (cappedPass (fixedHash H) σ A s mu) (t * m))) φ
  | 0 => by rw [zero_mul]; rfl
  | t + 1 => by
    rw [mean_firstSome, loop_eq h1 h2 _ m g le, turns_eq le φ t, Nat.succ_mul, add_comm, firstSome_add, law_bind, mean_bind]
    exact congrArg _ (funext fun o => by cases o; exacts [rfl, by rw [Option.elim_some, Option.elim_some, law_pure, mean_pure]])
omit h1 h2 in
theorem turnsLoop : TurnsLoop := fun _ _ _ _ _ _ _ t h1 h2 le => ext_mean fun φ => turns_eq h1 h2 le φ t
omit h1 h2 in
theorem gatedRate : GatedRate := fun H σ B A s mu m g t p a h1 h2 p0 hp ha a1 => by
  have often := Shares.Witness.capped_often H σ B A mu h1 h2
  have gate := ENNReal.toReal_le_of_le_ofReal (add_nonneg (by norm_num) (wide_nonneg B A))
    (clear_le (H := H) (σ := σ) (A := A) (mu := mu) h1 h2 B)
  have one := (gated_fails h1 h2 p0 (by rw [onePass] at hp; linarith) (gate.trans ha) a1).2 m g
  have all := ENNReal.toReal_mono (ENNReal.pow_ne_top (mean_ind_ne_top _ _)) (firstSome_fails (gated (fixedHash H) σ A s mu m g) t)
  rw [ENNReal.toReal_pow] at all
  replace all := all.trans (pow_le_pow_left₀ ENNReal.toReal_nonneg one _)
  rw [toReal_not] at all
  rw [← mean_ind]
  linarith
omit h1 h2 in
/-- One loop is a turn of one. -/
theorem firstSome_one {α Q : Type} {R : Q → Type} (p : Prog Q R (Option α)) : firstSome p 1 = p := by
  rw [firstSome_succ]
  exact (congrArg _ (funext fun o => by cases o <;> rfl)).trans (bind_pure p)
omit h1 h2 in
theorem rates : Rates := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> norm_num [rate, fails]
end ExactSeeds.Proof.Gated
