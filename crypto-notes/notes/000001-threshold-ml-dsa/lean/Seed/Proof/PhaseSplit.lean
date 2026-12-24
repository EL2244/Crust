import Seed.Proof.PhaseFit
/-! # The event Split -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Game
open Core
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ} {α : Type}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G]
  [Nonempty G] [Fintype I] [Fintype Tl] {N B : ℕ} {η : ℝ} {z : w.Draws} {σ σ' : w.State} {xs ys : List w.Call}

/-- The call x is the first to read an entry, before the secret is set, and the entry's weights are bad. -/
def Hit (z : w.Draws) (xs : List w.Call) (x : w.Call) : Prop :=
  (after true z xs).secret = none ∧ ∃ e, Reads z xs e x ∧ ¬ WasRead z xs e ∧ weighAt z e ∈ bad z e

theorem first_read {e : w.Entry} (h : WasRead z xs e) : ∃ x ys, x :: ys <:+ xs ∧ Reads z ys e x ∧ ¬ WasRead z ys e := by
  induction xs with
  | nil => obtain ⟨x, ys, h, -⟩ := h; simp at h
  | cons x xs ih =>
    by_cases c : WasRead z xs e
    · obtain ⟨y, ys, h1, h2⟩ := ih c
      exact ⟨y, ys, h1.trans (List.suffix_cons _ _), h2⟩
    · obtain ⟨y, ys, h1, h2⟩ := h
      rcases List.suffix_cons_iff.1 h1 with e | h1
      · cases e
        exact ⟨_, _, List.suffix_rfl, h2, c⟩
      · exact absurd ⟨y, ys, h1, h2⟩ c
theorem hit_of (hw : w.Ok N B η) (h : ¬ Clean z xs) : ∃ x ys, x :: ys <:+ xs ∧ Hit z ys x := by
  by_contra hn
  refine h fun x ys m hx ht => fit_of hw fun e he hb => hn ?_
  obtain ⟨y, t, h1, h2, h3⟩ := first_read he
  exact ⟨y, t, h1.trans ((List.suffix_cons _ _).trans hx),
    secret_none ht.1 ((List.suffix_cons _ _).trans h1), e, h2, h3, hb⟩

theorem entry_le (hw : w.Ok N B η) (real : Bool) (e : w.Entry) (P : w.Draws → w.State → Prop)
    (hP : ∀ z g σ, P z σ → P (setAt z e g) σ) (S : Finset w.Draws)
    (hS : Tree.Whole (rep real) xs S) (S₁ S₂ : Finset w.Draws) (h₁ : ∀ z ∈ S₁, z ∈ S ∧ P z (after true z xs) ∧
      (after true z xs).secret = none ∧ ¬ WasRead z xs e ∧ weighAt z e ∈ bad z e)
    (h₂ : ∀ z ∈ S, P z (after true z xs) → z ∈ S₂) : (#S₁ : ℝ≥0∞) ≤ ENNReal.ofReal (B * η) * #S₂ := by
  have hm := Tree.card_meets_le (fun z : w.Draws => weighAt z e) (fun z g => setAt z e g) (fun _ => weighAt_setAt e)
    (fun _ => setAt_weighAt e) (fun _ => setAt_setAt e)
    {z ∈ S | P z (after true z xs) ∧ (after true z xs).secret = none ∧ ¬ WasRead z xs e}
    (fun z hz g => by
      obtain ⟨h0, h1, h2, h3⟩ := mem_filter.1 hz
      have a := after_setAt (g := g) hw h3
      exact mem_filter.2 ⟨hS z h0 _ fun x ys hx => rep_setAt hw real h3 h2 hx, by rw [a]; exact hP _ _ _ h1,
        by rw [a]; exact h2, unread_setAt hw h3⟩)
    (fun z => bad z e) (fun _ _ _ => rfl) ⌊B * η * Fintype.card G⌋₊ fun z _ => Nat.le_floor (card_bad hw e)
  have h0 : 0 ≤ B * η := mul_nonneg (Nat.cast_nonneg _) hw.check.1
  have hG : (Fintype.card G : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← ENNReal.mul_le_mul_iff_left hG (ENNReal.natCast_ne_top _)]
  refine le_trans (mul_le_mul_left (Nat.cast_le.2 (card_le_card fun z hz => ?_)) _) (hm.trans ?_)
  · obtain ⟨h0, h1, h2, h3, h4⟩ := h₁ z hz
    exact mem_filter.2 ⟨mem_filter.2 ⟨h0, h1, h2, h3⟩, h4⟩
  · rw [mul_right_comm (ENNReal.ofReal _)]
    refine mul_le_mul' ?_ (Nat.cast_le.2 (card_le_card fun z hz => h₂ z (mem_filter.1 hz).1 (mem_filter.1 hz).2.1))
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Fintype.card G), ← ENNReal.ofReal_mul h0]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le (mul_nonneg h0 (Nat.cast_nonneg _)))

theorem round_le (hw : w.Ok N B η) (real : Bool) (j : F) (x : Inbox F w.τ) (S : Finset w.Draws)
    (hS : Tree.Whole (rep real) xs S) :
    (#{z ∈ S | Hit z xs (.round j x)} : ℝ≥0∞) ≤ 2 * N * ENNReal.ofReal (B * η) * #S := by
  let E (y : Bool × F) (z : w.Draws) (σ : w.State) := entryOf z j (σ.mem j) (filtered σ x) y.1 y.2
  let T (y : Bool × F) (e : w.Entry) := {z ∈ S | E y z (after true z xs) = e ∧
    (after true z xs).secret = none ∧ ¬ WasRead z xs e ∧ weighAt z e ∈ bad z e}
  have h1 : {z ∈ S | Hit z xs (.round j x)} ⊆ (univ ×ˢ w.base.committee).biUnion fun y =>
      (S.image fun z => E y z (after true z xs)).biUnion (T y) := fun z hz => by
    obtain ⟨h0, h1, e, ⟨κ, i, h3, rfl⟩, h4⟩ := mem_filter.1 hz
    exact mem_biUnion.2 ⟨(κ, i), mem_product.2 ⟨mem_univ _, h3⟩, mem_biUnion.2 ⟨_, mem_image_of_mem _ h0,
      mem_filter.2 ⟨h0, rfl, h1, h4⟩⟩⟩
  refine (Nat.cast_le.2 ((card_le_card h1).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ (ENNReal.ofReal (B * η) * #S) fun y _ => ?_).trans ?_
  · refine (Nat.cast_le.2 card_biUnion_le).trans ?_
    rw [Nat.cast_sum, card_eq_sum_card_fiberwise (f := fun z => E y z (after true z xs))
      (t := S.image fun z => E y z (after true z xs)) fun z hz => mem_image_of_mem _ hz, Nat.cast_sum, mul_sum]
    exact sum_le_sum fun e _ => entry_le hw real e (fun z σ => E y z σ = e) (fun _ _ _ h => h) S hS _ _
      (fun z hz => mem_filter.1 hz) fun z h1 h2 => mem_filter.2 ⟨h1, h2⟩
  · rw [card_product, card_univ, Fintype.card_bool, nsmul_eq_mul, ← mul_assoc, Nat.cast_mul]
    gcongr
    · exact le_rfl
    · exact hw.sizes.2.1

def isWeigh : w.Call → Bool | .hashWeigh .. => true | _ => false
def isRound : w.Call → Bool | .round .. => true | _ => false
theorem split_le (hw : w.Ok N B η) (real : Bool) (𝒜 : w.Adversary α) (l n : ℕ)
    (hl : 𝒜.Calls (· matches .hashWeigh ..) l) (hn : 𝒜.Calls (· matches .round ..) n) :
    (Tree.prob (rep real) 𝒜 fun _ z xs => ¬ Clean z xs).toReal ≤ split N B η l n := by
  replace hl : 𝒜.Calls isWeigh l := by
    convert hl using 2 with x
    cases x <;> rfl
  replace hn : 𝒜.Calls isRound n := by
    convert hn using 2 with x
    cases x <;> rfl
  have a := Tree.hits_le (rep real) (fun z xs x => Hit z xs x ∧ isWeigh x) (fun _ _ => False) (fun _ => 0)
    isWeigh (ENNReal.ofReal (B * η)) (fun xs x S hS => by
      simp only [zero_mul, add_zero, zero_add]
      cases x
      case hashWeigh r κ i d =>
        refine (entry_le hw real (r, κ, i, d) (fun _ _ => True) (fun _ _ _ _ => trivial) S hS _ S
          (fun z hz => ?_) fun _ h _ => h).trans (by simp [isWeigh])
        simp only [mem_filter] at hz
        obtain ⟨h0, ⟨h1, e, rfl, h2⟩, -⟩ := hz
        exact ⟨h0, trivial, h1, h2⟩
      all_goals simp [isWeigh]) (fun _ _ _ => by simp) 𝒜 l hl
  have b := Tree.hits_le (rep real) (fun z xs x => Hit z xs x ∧ isRound x) (fun _ _ => False) (fun _ => 0)
    isRound (2 * N * ENNReal.ofReal (B * η)) (fun xs x S hS => by
      simp only [zero_mul, add_zero, zero_add]
      cases x
      case round j x =>
        refine le_trans (Nat.cast_le.2 (card_le_card fun z hz => ?_)) 
          ((round_le hw real j x S hS).trans (by simp [isRound]))
        simp only [mem_filter] at hz ⊢
        exact ⟨hz.1, hz.2.1⟩
      all_goals simp [isRound]) (fun _ _ _ => by simp) 𝒜 n hn
  have c := (Tree.prob_mono (rep real) 𝒜 (E := fun _ z xs => ¬ Clean z xs) fun _ z xs h => by
    obtain ⟨x, ys, h1, h2⟩ := hit_of hw h
    have ⟨_, e, h3, _⟩ := h2
    cases x
    case hashWeigh => exact .inl (.inr ⟨_, ys, h1, h2, rfl⟩)
    case round => exact .inr (.inr ⟨_, ys, h1, h2, rfl⟩)
    all_goals exact h3.elim).trans ((Tree.prob_or_le _ _ _ _).trans (add_le_add a b))
  have h0 : 0 ≤ B * η := mul_nonneg (Nat.cast_nonneg _) hw.check.1
  refine (ENNReal.toReal_mono (by finiteness) c).trans (le_of_eq ?_)
  rw [zero_add, zero_add, ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal h0, ENNReal.toReal_ofNat, split]
  ring
end Seed.Phase.Game
