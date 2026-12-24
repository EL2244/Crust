import LowerBounds.Aggregate.Proof.Prob
/-! # The signer: which attempt it returns, and how likely a returned value is -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset

section First
variable {S : Type}

theorem first_succ {L : ℕ} (a : Fin (L + 1) → Option S) : first a = (a 0).or (first fun i => a i.succ) := rfl

/-- A returned value is one of the entries. -/
theorem first_eq_some : ∀ {L : ℕ} {a : Fin L → Option S} {s : S}, first a = some s → ∃ i, a i = some s
  | 0, _, _, h => by simp [first] at h
  | L + 1, a, s, h => by
    rw [first_succ] at h
    cases h0 : a 0 with
    | some s' => rw [h0] at h; simp at h; exact ⟨0, h ▸ h0⟩
    | none =>
      rw [h0] at h; simp only [Option.none_or] at h
      obtain ⟨i, hi⟩ := first_eq_some h; exact ⟨i.succ, hi⟩

/-- Dropping one entry either changes nothing, or that entry was the one returned. -/
theorem first_drop : ∀ {L : ℕ} (a : Fin L → Option S) (i : Fin L), first (update a i none) = first a ∨ a i = first a
  | 0, _, i => i.elim0
  | L + 1, a, i => by
    rw [first_succ, first_succ]
    cases i using Fin.cases with
    | zero =>
      simp only [update_self]
      cases h0 : a 0 with
      | none => left; simp
      | some s => right; simp
    | succ i =>
      have h1 : (update a i.succ none) 0 = a 0 := update_of_ne (Fin.succ_ne_zero i).symm _ _
      have h2 : (fun l : Fin L => update a i.succ none l.succ) = update (fun l => a l.succ) i none := by
        funext l; by_cases hl : l = i
        · subst hl; simp
        · rw [update_of_ne (fun h => hl (Fin.succ_injective _ h)), update_of_ne hl]
      rw [h1, h2]
      cases h0 : a 0 with
      | some s => left; simp
      | none =>
        simp only [Option.none_or]
        exact first_drop (fun l => a l.succ) i

theorem first_congr {L : ℕ} {a b : Fin L → Option S} (h : ∀ i, a i = b i) : first a = first b := by
  rw [funext h]
end First

namespace Signer
variable {K P Y W C S : Type} (G : Signer K P Y W C S)

/-- A signature of `sign` comes from one nonce, whose value it carries and whose hash it holds. -/
theorem sign_some {L : ℕ} {k : K} {h : W → C} {ys : Fin L → Y} {s : S} (hs : G.sign k h ys = some s) :
    ∃ i, G.attempt k h (ys i) = some s ∧ G.point (G.pub k) s = G.commit k (ys i) ∧
      G.hash s = h (G.commit k (ys i)) := by
  obtain ⟨i, hi⟩ := first_eq_some hs
  exact ⟨i, hi, G.correct _ _ _ _ hi⟩

/-- Signing reads the oracle only at the values that its nonces give. -/
theorem sign_congr {L : ℕ} (k : K) {h h' : W → C} (ys : Fin L → Y)
    (hh : ∀ i, h (G.commit k (ys i)) = h' (G.commit k (ys i))) : G.sign k h ys = G.sign k h' ys := by
  unfold sign attempt; exact first_congr fun i => by rw [hh i]

variable [Fintype Y]

/-- Light values that a uniform nonce gives, inside a set of at most `n` values, have total probability at most
`n m`. -/
theorem Pr_light (k : K) (T : Finset W) {m : ℝ} (hm0 : 0 ≤ m) :
    (Pr fun y => G.commit k y ∈ T ∧ G.mass k (G.commit k y) ≤ m) ≤ T.card * m := by
  classical
  have h1 : (Pr fun y => G.commit k y ∈ T ∧ G.mass k (G.commit k y) ≤ m) ≤
      ∑ x ∈ T.filter (fun x => G.mass k x ≤ m), G.mass k x := by
    unfold Pr mass Pr
    rw [← sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← Nat.cast_sum]
    apply Nat.cast_le.2
    rw [← card_biUnion]
    · apply card_le_card
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      simp only [mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨_, ⟨hy.1, hy.2⟩, rfl⟩
    · intro x _ x' _ hxx' 
      simp only [Function.onFun]
      rw [disjoint_filter]; intro y _ h1 h2; exact hxx' (h1.symm.trans h2)
  calc _ ≤ _ := h1
    _ ≤ ∑ _x ∈ T.filter (fun x => G.mass k x ≤ m), m := sum_le_sum fun x hx => (mem_filter.1 hx).2
    _ ≤ T.card * m := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) hm0

/-- **The cap.** With at most `L` attempts, a light returned value lies in `T` with probability at most `L n m`. -/
theorem Pr_return_cap {L : ℕ} (k : K) (h : W → C) (T : Finset W) {m : ℝ} (hm0 : 0 ≤ m) :
    (Pr fun ys : Fin L → Y => ∃ s, G.sign k h ys = some s ∧ G.point (G.pub k) s ∈ T ∧
      G.mass k (G.point (G.pub k) s) ≤ m) ≤ L * (T.card * m) := by
  calc _ ≤ Pr fun ys : Fin L → Y => ∃ i, G.commit k (ys i) ∈ T ∧ G.mass k (G.commit k (ys i)) ≤ m :=
        Pr_mono fun ys ⟨s, hs, hT, hm⟩ => by
          obtain ⟨i, -, hp, -⟩ := G.sign_some hs
          exact ⟨i, hp ▸ hT, hp ▸ hm⟩
    _ ≤ ∑ i : Fin L, Pr fun ys : Fin L → Y => G.commit k (ys i) ∈ T ∧ G.mass k (G.commit k (ys i)) ≤ m :=
        Pr_exists_fin _
    _ ≤ ∑ _i : Fin L, (T.card * m : ℝ) := sum_le_sum fun i _ => by
        rcases isEmpty_or_nonempty Y with hY | hY
        · have : IsEmpty (Fin L → Y) := by
            rw [isEmpty_pi]; exact ⟨i, hY⟩
          simp only [Pr, Fintype.card_eq_zero, Nat.cast_zero, div_zero]
          positivity
        · let l : Lens (Fin L → Y) Y := ⟨fun ys => ys i, fun ys y => update ys i y, by simp, by simp, by simp⟩
          calc _ = Pr (fun y => G.commit k y ∈ T ∧ G.mass k (G.commit k y) ≤ m) := l.Pr_get _
            _ ≤ _ := G.Pr_light k T hm0
    _ = L * (T.card * m) := by simp

/-- **The pass rate.** If attempts pass at rate at least `α > 0`, a light returned value lies in `T` with probability
at most `n m / α`, however many attempts are allowed. -/
theorem Pr_return_rate [Nonempty Y] (k : K) (h : W → C) (T : Finset W) (m α : ℝ) (hm : 0 ≤ m) (hα : 0 < α)
    (hr : α ≤ G.rate k h) : ∀ L : ℕ,
    (Pr fun ys : Fin L → Y => ∃ s, G.sign k h ys = some s ∧ G.point (G.pub k) s ∈ T ∧
      G.mass k (G.point (G.pub k) s) ≤ m) ≤ T.card * m / α
  | 0 => by
    rw [Pr_congr (F := fun _ => False) fun ys => by simp [sign, first]]
    rw [Pr_false]; positivity
  | L + 1 => by
    set Ev := fun ys : Fin L → Y => ∃ s, G.sign k h ys = some s ∧ G.point (G.pub k) s ∈ T ∧
      G.mass k (G.point (G.pub k) s) ≤ m
    have ih := Pr_return_rate k h T m α hm hα hr L
    -- split off the first nonce
    let l : Lens (Fin (L + 1) → Y) (Fin L → Y) :=
      ⟨fun ys => Fin.tail ys, fun ys t => Fin.cons (ys 0) t, by simp, by simp, by simp⟩
    let l0 : Lens (Fin (L + 1) → Y) Y := ⟨fun ys => ys 0, fun ys y => update ys 0 y, by simp, by simp, by simp⟩
    set E := fun ys : Fin (L + 1) → Y => ∃ s, G.sign k h ys = some s ∧ G.point (G.pub k) s ∈ T ∧
      G.mass k (G.point (G.pub k) s) ≤ m
    have hsplit : ∀ ys : Fin (L + 1) → Y, E ys →
        (G.commit k (ys 0) ∈ T ∧ G.mass k (G.commit k (ys 0)) ≤ m) ∨
          (G.attempt k h (ys 0) = none ∧ Ev (Fin.tail ys)) := by
      intro ys ⟨s, hs, hT, hms⟩
      unfold sign at hs; rw [first_succ] at hs
      cases h0 : G.attempt k h (ys 0) with
      | some s' =>
        rw [h0] at hs; simp only [Option.some_or, Option.some.injEq] at hs; subst hs
        have := (G.correct _ _ _ _ h0).1
        left; exact ⟨this ▸ hT, this ▸ hms⟩
      | none =>
        rw [h0] at hs; simp only [Option.none_or] at hs
        right; exact ⟨rfl, s, hs, hT, hms⟩
    have hfail : (Pr fun y : Y => G.attempt k h y = none) ≤ 1 - α := by
      have : (Pr fun y : Y => G.attempt k h y = none) = 1 - G.rate k h := by
        rw [rate, ← Pr_not]; exact Pr_congr fun y => by cases G.attempt k h y <;> simp
      linarith
    have hA : (Pr fun ys : Fin (L + 1) → Y => G.commit k (ys 0) ∈ T ∧ G.mass k (G.commit k (ys 0)) ≤ m) ≤
        T.card * m :=
      calc _ = Pr (fun y => G.commit k y ∈ T ∧ G.mass k (G.commit k y) ≤ m) := l0.Pr_get _
        _ ≤ _ := G.Pr_light k T hm
    have hB : (Pr fun ys : Fin (L + 1) → Y => G.attempt k h (ys 0) = none ∧ Ev (Fin.tail ys)) ≤
        (1 - α) * (T.card * m / α) := by
      rw [l.Pr_set]
      have : ∀ ys : Fin (L + 1) → Y, (Pr fun t => G.attempt k h ((l.set ys t) 0) = none ∧ Ev (Fin.tail (l.set ys t))) =
          (if G.attempt k h (ys 0) = none then 1 else 0) * Pr Ev := by
        intro ys
        simp only [l, Fin.cons_zero, Fin.tail_cons]
        by_cases h0 : G.attempt k h (ys 0) = none
        · simp [h0]
        · simp [h0, Pr_false]
      simp only [this]
      rw [Ex_mul_const]
      have hE : (Ex fun z : Fin (L + 1) → Y => if G.attempt k h (z 0) = none then (1 : ℝ) else 0) =
          Pr fun ys : Fin (L + 1) → Y => G.attempt k h (ys 0) = none := by
        rw [Pr_eq_Ex]; congr 1; funext z; by_cases hz : G.attempt k h (z 0) = none <;> simp [hz]
      rw [hE]
      calc (Pr fun ys : Fin (L + 1) → Y => G.attempt k h (ys 0) = none) * Pr Ev
          = (Pr fun y : Y => G.attempt k h y = none) * Pr Ev := by rw [l0.Pr_get (fun y => G.attempt k h y = none)]
        _ ≤ (1 - α) * (T.card * m / α) :=
          mul_le_mul hfail ih (Pr_nonneg _) (by linarith [Pr_nonneg (fun y : Y => G.attempt k h y = none)])
    calc Pr E ≤ Pr (fun ys : Fin (L + 1) → Y => (G.commit k (ys 0) ∈ T ∧ G.mass k (G.commit k (ys 0)) ≤ m) ∨
          (G.attempt k h (ys 0) = none ∧ Ev (Fin.tail ys))) := Pr_mono hsplit
      _ ≤ _ := Pr_or _ _
      _ ≤ T.card * m + (1 - α) * (T.card * m / α) := add_le_add hA hB
      _ = T.card * m / α := by field_simp; ring
end Signer
end LowerBounds.Aggregate
