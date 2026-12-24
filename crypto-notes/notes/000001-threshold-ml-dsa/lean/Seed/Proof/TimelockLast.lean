import Seed.Proof.TimelockKey
/-! # The last step: under a uniform κ* the bit is hidden, and κ* is not guessed -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Timelock
open Classical Common Finset Seed.Keys Seed.Tree
open scoped ENNReal
variable {C Lb : Type}

def isHash : Call Lb C → Bool | .tag _ | .mask _ | .reject _ | .verdict .. => true | _ => false
def isAsk : Call Lb C → Bool | .verdict .. => true | _ => false
theorem held_keeps {xs ys : List (Call Lb C)} (hs : ys <:+ xs) {y} (h : heldAt ys = some y) : heldAt xs = some y := by
  obtain ⟨l, rfl⟩ := hs
  induction l with
  | nil => exact h
  | cons u l ih =>
    show u.step (heldAt (l ++ ys)) = some y
    rw [ih]
    cases u <;> rfl
theorem asked_of {xs ys : List (Call Lb C)} {l M₀ M₁} (hs : .challenge l M₀ M₁ :: ys <:+ xs) (h : heldAt ys = none) :
    heldAt xs = some (l, M₀, M₁) := held_keeps hs (by
  show Call.step (.challenge l M₀ M₁) (heldAt ys) = _
  rw [h]
  rfl)

/-- The bit and the tables, κ*, and second tables for the places under κ*. -/
abbrev Far (Lb C : Type) := (Bool × Tables Lb C) × Word × (Lb × Word → Tag) × (Tag → Word)
variable (i : Info) (on : Prop) (r : C → Word) (c : C) (D : (Fin 205 → Zp) → Word)
/-- The ideal answers: the challenge reads the second tables, and each verdict on c is a refusal. -/
def ideal (ω : Far Lb C) (h : Held Lb) : (u : Call Lb C) → u.Reply
  | .start => i
  | .challenge l M₀ M₁ => if on ∧ h = none then
      some (c, ω.2.2.1 (l, if ω.1.1 then M₁ else M₀), (if ω.1.1 then M₁ else M₀) +
        ω.2.2.2 (ω.2.2.1 (l, if ω.1.1 then M₁ else M₀))) else none
  | .verdict l b => if b.1 ≠ c ∧ on then openMsg ω.1.2 (r b.1) l b else none
  | .tag y => ω.1.2.1 y
  | .mask y => ω.1.2.2.1 y
  | .reject u => ω.1.2.2.2 u
/-- The tables trade their places under κ* with the second tables. -/
def trade (ω : Far Lb C) : Far Lb C :=
  ((ω.1.1, fun y => if y.1 = ω.2.1 ∧ y.2.2.1 = c then ω.2.2.1 (y.2.1, y.2.2.2) else ω.1.2.1 y,
    fun y => if y.1 = ω.2.1 then ω.2.2.2 y.2 else ω.1.2.2.1 y, ω.1.2.2.2), ω.2.1,
    fun y => ω.1.2.1 (ω.2.1, y.1, c, y.2), fun t => ω.1.2.2.1 (ω.2.1, t))
theorem trade_trade (ω : Far Lb C) : trade c (trade c ω) = ω := by
  obtain ⟨⟨β, T, U, Z⟩, κ, T', U'⟩ := ω
  simp only [trade, and_self, if_true, Prod.mk.injEq, true_and, and_true]
  refine ⟨funext fun y => ?_, funext fun y => ?_⟩
  · split_ifs with h
    · rw [← h.1, ← h.2]
    · rfl
  · split_ifs with h
    · rw [← h]
    · rfl
/-- The value that a call tests against κ*. -/
def guess : Call Lb C → Word | .tag y => y.1 | .mask y => y.1 | .verdict _ b => r b.1 | .reject v => D v | _ => 0
/-- The place that a verdict on c reads in the second table. -/
def place (ω : Far Lb C) (l : Lb) (b : Sent C) : Lb × Word := (l, b.2.2 - ω.2.2.2 b.2.1)
def Apart (ω : Far Lb C) (h : Held Lb) (l : Lb) (b : Sent C) : Prop :=
  ∀ y ∈ h, place ω l b ≠ (y.1, if ω.1.1 then y.2.2 else y.2.1)
/-- A verdict meets its tag at another place than the challenge's. -/
def Lucky (ω : Far Lb C) (xs : List (Call Lb C)) (u : Call Lb C) : Prop :=
  ∃ l b, u = .verdict l b ∧ Apart ω (heldAt xs) l b ∧ ω.2.2.1 (place ω l b) = b.2.1
def Met (ω : Far Lb C) (xs : List (Call Lb C)) : Prop := ∃ u ∈ xs.filter isHash, ω.2.1 = guess r D u
def Bad (ω : Far Lb C) (xs : List (Call Lb C)) : Prop := Met r D ω xs ∨ ∃ u ys, u :: ys <:+ xs ∧ Lucky ω ys u
abbrev rrep : Rep (Far Lb C) (Call Lb C) Call.Reply := fun ω xs u =>
  reply i on (upto r c ω.2.1) (ω.2.1, c) ω.1.1 ω.1.2 (heldAt xs) u
abbrev irep : Rep (Far Lb C) (Call Lb C) Call.Reply := fun ω xs u => ideal i on r c ω (heldAt xs) u
theorem follows (xs : List (Call Lb C)) (ω : Far Lb C) (hg : ¬ Bad r D ω xs) (u ys) (hs : u :: ys <:+ xs) :
    rrep i on r c (trade c ω) ys u = irep i on r c ω ys u := by
  have hm : isHash u → ω.2.1 ≠ guess r D u := fun e h =>
    hg (.inl ⟨u, List.mem_filter.2 ⟨hs.subset List.mem_cons_self, e⟩, h⟩)
  cases u with
  | start => rfl
  | reject v => rfl
  | challenge l M₀ M₁ => simp only [rrep, irep, reply, ideal, sealMsg, trade, and_self, if_true]; congr
  | tag y => exact if_neg fun e => hm rfl e.1.symm
  | mask y => exact if_neg fun e => hm rfl e.symm
  | verdict l b =>
    have hκ : r b.1 ≠ ω.2.1 := fun e => hm rfl e.symm
    simp only [rrep, irep, reply, ideal]
    by_cases hc : b.1 = c
    · rw [if_neg (fun e : b.1 ≠ c ∧ _ => e.1 hc)]
      split_ifs with hf
      · refine if_neg fun hp => hg (.inr ⟨_, ys, hs, l, b, rfl, fun y hy e => hf.2 y hy ?_, ?_⟩)
        all_goals simp only [upto, hc, if_true, trade, and_self] at hp
        · obtain ⟨e1, e2⟩ := Prod.mk.inj e
          have e3 : b.2.2 - ω.2.2.2 b.2.1 = if (trade c ω).1.1 then y.2.2 else y.2.1 := e2
          rw [← e3, ← e1]
          obtain ⟨c', tg, w⟩ := b
          simp only [sealMsg, trade, and_self, if_true] at hp hc ⊢
          rw [hp, hc, sub_add_cancel]
        · exact hp
      · rfl
    · have hf : (on ∧ Free ((trade c ω).2.1, c) (trade c ω).1.1 (trade c ω).1.2 (heldAt ys) l b) ↔ b.1 ≠ c ∧ on :=
        ⟨fun h => ⟨hc, h.1⟩, fun h => ⟨h.2, fun y _ e => hc (congrArg (·.2.1) e)⟩⟩
      rw [if_congr hf rfl rfl]
      simp only [upto, hc, if_false, openMsg, trade, hκ, false_and]
/-- The other bit, with the second tables moved so that the challenge stays. -/
def flip (y : Held Lb) (ω : Far Lb C) : Far Lb C := match y with
  | some y => ((!ω.1.1, ω.1.2), ω.2.1, ω.2.2.1 ∘ Equiv.swap (y.1, y.2.1) (y.1, y.2.2), fun t => ω.2.2.2 t + (y.2.1 + y.2.2))
  | none => ((!ω.1.1, ω.1.2), ω.2)
theorem word_self (a : Word) : a + a = 0 := funext fun i => CharTwo.add_self_eq_zero (a i)
theorem flip_flip (y : Held Lb) (ω : Far Lb C) : flip y (flip y ω) = ω := by
  obtain ⟨⟨β, T⟩, κ, T', U'⟩ := ω
  cases y with
  | none => simp [flip]
  | some y => simp [flip, Function.comp_def, add_assoc _ (y.2.1 + y.2.2), word_self]

variable [Fintype C] [Fintype Lb] (𝒜 : Adversary Lb C)
instance : Fintype (Tables Lb C) := .ofFinite _
instance : Fintype ((Lb × Word → Tag) × (Tag → Word)) := .ofFinite _
theorem ideal_half : (prob (irep i on r c) 𝒜 fun a ω _ => a = ω.1.1).toReal = 1 / 2 := by
  have h := close_on (rep := irep i on r c) (ideal := irep i on r c) (good := fun _ _ => True)
    (E₁ := fun a ω _ => ¬ a = ω.1.1) (E₂ := fun a ω _ => a = ω.1.1)
    (fun xs => flip (heldAt xs)) (fun xs => Function.LeftInverse.injective (flip_flip _)) (fun xs ω _ u ys hs => ?_)
    (fun a xs ω => by cases heldAt xs <;> cases a <;> simp [flip]) 𝒜
  · have h0 : prob (irep i on r c) 𝒜 (fun _ _ _ => ¬ True) = 0 := by simp [prob, val_const]
    rw [toReal_not (irep i on r c) 𝒜 fun a ω _ => a = ω.1.1, h0, ENNReal.toReal_zero] at h
    linarith [abs_nonpos_iff.1 h]
  cases u with
  | challenge l M₀ M₁ =>
    simp only [irep, ideal]
    by_cases ho : on ∧ heldAt ys = none
    · rw [if_pos ho, if_pos ho, asked_of hs ho.2]
      obtain ⟨⟨β, T⟩, κ, T', U'⟩ := ω
      have e1 : ∀ a b t : Word, a + (t + (a + b)) = b + t := fun a b t => by
        rw [show a + (t + (a + b)) = a + a + (b + t) by abel, word_self, zero_add]
      have e2 : ∀ a b t : Word, b + (t + (a + b)) = a + t := fun a b t => by rw [add_comm a b, e1]
      cases β <;> simp [flip, e1, e2]
    · rw [if_neg ho, if_neg ho]
  | _ => cases heldAt xs <;> rfl
theorem met_le {h : ℕ} (hh : 𝒜.Calls isHash h) :
    prob (irep i on r c) 𝒜 (fun _ ω xs => Met r D ω xs) ≤ h * (Fintype.card Word : ℝ≥0∞)⁻¹ := by
  have := hits_le (irep i on r c) (fun ω _ u => isHash u ∧ ω.2.1 = guess r D u) (fun _ _ => False) (fun _ => 0) isHash
    (Fintype.card Word : ℝ≥0∞)⁻¹ (fun xs u B hB => ?_) (fun _ _ _ => by simp) 𝒜 h hh
  · rw [zero_add] at this
    refine (prob_mono _ _ fun _ ω xs ⟨u, hu, e⟩ => .inr ?_).trans this
    obtain ⟨hu, hi⟩ := List.mem_filter.1 hu
    obtain ⟨l, ys, rfl⟩ := List.append_of_mem hu
    exact ⟨u, ys, ⟨l, rfl⟩, hi, e⟩
  simp only [zero_mul, add_zero, zero_add]
  cases hu : isHash u
  · simp
  · simpa using meets_one (fun ω : Far Lb C => ω.2.1) (fun ω g => (ω.1, g, ω.2.2)) (fun _ _ => rfl) (fun _ => rfl)
      (fun _ _ _ => rfl) B (fun _ => True) (fun ω hω _ g => ⟨hB ω hω _ fun u _ _ => by cases u <;> rfl, trivial⟩)
      (guess r D u)
theorem lucky_le {N : ℕ} (hN : 𝒜.Calls isAsk N) :
    prob (irep i on r c) 𝒜 (fun _ ω xs => ∃ u ys, u :: ys <:+ xs ∧ Lucky ω ys u) ≤ N * (Fintype.card Tag : ℝ≥0∞)⁻¹ := by
  have := hits_le (irep i on r c) Lucky (fun _ _ => False) (fun _ => 0) isAsk
    (Fintype.card Tag : ℝ≥0∞)⁻¹ (fun xs u B hB => ?_) (fun _ _ _ => by simp) 𝒜 N hN
  · rw [zero_add] at this
    exact (prob_mono _ _ fun _ ω xs h => .inr h).trans this
  simp only [zero_mul, add_zero, zero_add]
  by_cases hu : ∃ l b, u = .verdict l b
  · obtain ⟨l, b, rfl⟩ := hu
    refine le_trans (Nat.cast_le.2 (card_le_card fun ω hω => ?_)) ((meets_one (fun ω => ω.2.2.1 (place ω l b))
      (fun ω g => (ω.1, ω.2.1, Function.update ω.2.2.1 (place ω l b) g, ω.2.2.2))
      (fun ω g => Function.update_self (β := fun _ => Tag) (place ω l b) g ω.2.2.1) (fun ω => by rw [Function.update_eq_self])
      (fun ω g g' => congrArg (fun t => (ω.1, ω.2.1, t, ω.2.2.2)) (Function.update_idem ..)) B
      (fun ω => Apart ω (heldAt xs) l b) (fun ω hω hS g => ⟨hB ω hω _ fun u ys hs => ?_, hS⟩) b.2.1).trans_eq
        (by simp [isAsk]))
    · obtain ⟨hω, l', b', e, h⟩ := mem_filter.1 hω
      cases e
      simp only [mem_filter]
      exact ⟨hω, h⟩
    cases u with
    | challenge l' M₀ M₁ =>
      simp only [irep, ideal]
      by_cases h1 : on ∧ heldAt ys = none
      · rw [if_pos h1, if_pos h1, Function.update_of_ne (hS _ (asked_of hs h1.2)).symm]
      · rw [if_neg h1, if_neg h1]
    | _ => rfl
  · rw [Finset.filter_false_of_mem fun ω _ ⟨l, b, e, _⟩ => hu ⟨l, b, e⟩]
    simp
theorem bad_le {h N : ℕ} (hh : 𝒜.Calls isHash h) (hN : 𝒜.Calls isAsk N) :
    (prob (irep i on r c) 𝒜 fun _ ω xs => ¬ ¬ Bad r D ω xs).toReal ≤ (N + h) / 2 ^ 256 := by
  have hc : Fintype.card Word = 2 ^ 256 := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have h1 := ((prob_mono (irep i on r c) 𝒜 fun _ _ _ => not_not.1).trans (prob_or_le _ 𝒜 _ _)).trans
    (add_le_add (met_le i on r c D 𝒜 hh) (lucky_le i on r c 𝒜 hN))
  have hn : (Fintype.card Word : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  rw [← add_mul, ← Nat.cast_add] at h1
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hn) h1).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, hc, Nat.cast_add,
    Nat.cast_pow, Nat.cast_ofNat, add_comm, div_eq_mul_inv]
theorem rrep_eq (E : Bool → Bool → Word → List (Call Lb C) → Prop) :
    (prob (rrep i on r c) 𝒜 fun a ω xs => E a ω.1.1 ω.2.1 xs).toReal = mean Word fun κ =>
      mean (Bool × Tables Lb C) fun y => pv 𝒜 i on (upto r c κ) (κ, c) y.1 y.2 fun a xs => E a y.1 κ xs := by
  rw [prob_toReal, mean_prod, mean_comm, mean_prod]
  exact mean_congr fun κ => mean_const (mean (Bool × Tables Lb C) fun y =>
    pv 𝒜 i on (upto r c κ) (κ, c) y.1 y.2 fun a xs => E a y.1 κ xs)
/-- With κ* uniform, the chance to guess the bit is near 1/2. -/
theorem uniform_close {h N : ℕ} (hh : 𝒜.Calls isHash h) (hN : 𝒜.Calls isAsk N) :
    |(mean Word fun κ => mean (Bool × Tables Lb C) fun y =>
      pv 𝒜 i on (upto r c κ) (κ, c) y.1 y.2 fun a _ => a = y.1) - 1 / 2| ≤ (N + h) / 2 ^ 256 := by
  have h1 := close_on (rep := rrep i on r c) (ideal := irep i on r c) (good := fun ω xs => ¬ Bad r (fun _ => 0) ω xs)
    (E₁ := fun a ω _ => a = ω.1.1) (E₂ := fun a ω _ => a = ω.1.1) (fun _ => trade c)
    (fun _ => Function.LeftInverse.injective (trade_trade c)) (follows i on r c _) (fun _ _ _ => Iff.rfl) 𝒜
  rw [rrep_eq i on r c 𝒜 fun a β _ _ => a = β, ideal_half] at h1
  exact h1.trans (bad_le i on r c _ 𝒜 hh hN)
/-- With κ* uniform, a call H(reject; v) with D v = κ* is rare. -/
theorem uniform_found {h N : ℕ} (hh : 𝒜.Calls isHash h) (hN : 𝒜.Calls isAsk N) :
    (mean Word fun κ => mean (Bool × Tables Lb C) fun y =>
      pv 𝒜 i on (upto r c κ) (κ, c) y.1 y.2 fun _ xs => ∃ v, .reject v ∈ xs ∧ D v = κ) ≤ (N + h) / 2 ^ 256 := by
  have h1 := bad_le_on (rep := rrep i on r c) (ideal := irep i on r c) (good := fun ω xs => ¬ Bad r D ω xs)
    (F := fun ω xs => ∃ v, .reject v ∈ xs ∧ D v = ω.2.1) (fun _ => trade c)
    (fun _ => Function.LeftInverse.injective (trade_trade c)) (follows i on r c _)
    (fun xs ω hg ⟨v, hv, e⟩ => hg (.inl ⟨_, List.mem_filter.2 ⟨hv, rfl⟩, e.symm⟩)) 𝒜
  rw [rrep_eq i on r c 𝒜 fun _ _ κ xs => ∃ v, .reject v ∈ xs ∧ D v = κ] at h1
  exact h1.trans (bad_le i on r c _ 𝒜 hh hN)
end Seed.Timelock
