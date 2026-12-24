import AllLive.Proof.Box.Sound
/-! # The charge that a state holds for its accept bits and releases -/
noncomputable section
namespace AllLive.Proof.Steps
open Classical Common Common.Hop Function
open Finset hiding image
open Inner (Call Content Plan)
variable {r : Row} (C : Finset r.Party) (b ρ : ℝ)

/-- All honest parties were asked to respond. -/
def Done (c : Content r) : Prop := ∀ j ∉ C, (c.asked j).isSome
def bitsOf (c : Content r) : ℕ := if c.plan.isSome then #Cᶜ else #{j ∈ Cᶜ | (c.flags j).isSome}
def sumsOf (c : Content r) : ℕ := if c.plan.isSome ∧ Done C c then 1 else 0
/-- `b` is the cost of the bits of one party, and `ρ` that of the releases of one session. -/
def cost (c : Content r) : ℝ := b * bitsOf C c + ρ * sumsOf C c
def charge (s : Inner.State r) : ℝ := (s.contents.map (cost C b ρ)).sum
variable {C b ρ} {qs : ℕ} {S : Finset r.Party} {s : Inner.State r} {c : Content r} {m : ℕ} {i : r.Party} {lost : Bool}
theorem charge_set (h : s.contents[m]? = some c) (c' : Content r) {s' : Inner.State r} (e : s'.contents = s.contents.set m c') :
    charge C b ρ s - charge C b ρ s' = cost C b ρ c - cost C b ρ c' := by
  unfold charge; rw [e]; clear e
  generalize s.contents = l at h
  induction l generalizing m with
  | nil => cases h
  | cons a l ih =>
    cases m with
    | zero => cases h; simp only [List.set_cons_zero, List.map_cons, List.sum_cons]; ring
    | succ m => have := ih (m := m) h; simp only [List.set_cons_succ, List.map_cons, List.sum_cons]; linarith
theorem charge_start (mu : Dig) :
    charge C b ρ { s with contents := s.contents ++ [fresh mu] } = charge C b ρ s := by
  simp [charge, cost, bitsOf, sumsOf, fresh]
theorem Fine.not_done (h : Fine C lost c) (hi : i ∉ C) (ha : c.asked i = none) : ¬ Done C c := fun d => by
  have := d i hi; rw [ha] at this; cases this
theorem Fine.asked_none (h : Fine C lost c) (hw : c.w i = none) : c.asked i = none := by
  cases e : c.asked i with
  | none => rfl
  | some want =>
    obtain ⟨f, hf, -⟩ := h.asked i want e
    have := h.flags i (by rw [hf]; rfl); rw [hw] at this; cases this
theorem Fine.honest (h : Fine C lost c) {want} (ha : Asks c i want) : i ∉ C := by
  obtain ⟨f, hf, -⟩ := ha.2; exact (h.w i (h.flags i (by rw [hf]; rfl))).1
theorem cost_joined (w) : cost C b ρ (joined c i w) = cost C b ρ c := rfl
theorem cost_complete (h : Fine C s.lost c) (x : May C qs s c i) {w} (f : Full C (joined c i w)) (p) :
    cost C b ρ c - cost C b ρ { joined c i w with plan := some p } = -(b * #Cᶜ) := by
  have n := h.no_plan x.2.1 x.2.2.1
  have cl := h.clean n (by simpa [joined] using f.1)
  have d : ¬ Done C { joined c i w with plan := some p } := h.not_done x.2.1 (h.asked_none x.2.2.1)
  simp [cost, bitsOf, sumsOf, n, cl, d]
theorem cost_flag_some (hp : c.plan.isSome) (f) : cost C b ρ (flagged c i f) = cost C b ρ c := by
  simp only [cost, bitsOf, sumsOf, flagged, hp, if_true]; rfl
theorem cost_flag_none (hp : c.plan = none) (hi : i ∉ C) (hf : c.flags i = none) (f) :
    cost C b ρ c - cost C b ρ (flagged c i f) = -b := by
  have : #{j ∈ Cᶜ | (update c.flags i (some f) j).isSome} = #{j ∈ Cᶜ | (c.flags j).isSome} + 1 := by
    rw [← Finset.card_insert_of_notMem (a := i) (by simp [hf])]
    congr 1; ext j; by_cases e : j = i
    · subst e; simp [hi]
    · simp [e, update_of_ne e]
  simp only [cost, bitsOf, sumsOf, flagged, hp, Option.isSome_none, Bool.false_eq_true, if_false, false_and, this]
  push_cast; ring
theorem cost_wanted (h : Fine C lost c) {want} (ha : Asks c i want) :
    cost C b ρ c - cost C b ρ (wanted c i want) = -(ρ * sumsOf C (wanted c i want)) := by
  have d := h.not_done (h.honest ha) ha.1
  have e : bitsOf C (wanted c i want) = bitsOf C c := rfl
  simp [cost, e, sumsOf, d]
theorem cost_le (hb : 0 ≤ b) (hρ : 0 ≤ ρ) (h : Fine C lost c) (hi : i ∉ C) : cost C b ρ c ≤
    b * ∑ j ∈ Cᶜ, ((if (c.w j).isSome then 1 else 0 : ℕ) : ℝ) + ρ * ((if (c.w i).isSome then 1 else 0 : ℕ) : ℝ) := by
  have h1 : bitsOf C c ≤ ∑ j ∈ Cᶜ, (if (c.w j).isSome then 1 else 0 : ℕ) := by
    rw [← Finset.card_filter]
    unfold bitsOf; split_ifs with p
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 p
      exact Finset.card_le_card fun j hj => Finset.mem_filter.2 ⟨hj, (h.plan p hp).2.1 j (Finset.mem_compl.1 hj)⟩
    · exact Finset.card_le_card fun j hj => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hj).1, h.flags j (Finset.mem_filter.1 hj).2⟩
  have h2 : sumsOf C c ≤ if (c.w i).isSome then 1 else 0 := by
    unfold sumsOf; split_ifs with p q
    · rfl
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 p.1; exact absurd ((h.plan p hp).2.1 i hi) q
    · exact Nat.zero_le _
    · rfl
  unfold cost
  gcongr
  exact_mod_cast h1
theorem charge_le (hb : 0 ≤ b) (hρ : 0 ≤ ρ) {d} (h : Inv C qs S d s) (hi : i ∉ C) : charge C b ρ s ≤ b * (#Cᶜ * qs) + ρ * qs := by
  have key (l : List (Content r)) (hl : ∀ c ∈ l, Fine C s.lost c) :
      (l.map (cost C b ρ)).sum ≤ b * ∑ j ∈ Cᶜ, (binds l j : ℝ) + ρ * binds l i := by
    induction l with
    | nil => simp [binds]
    | cons a l ih =>
      have := cost_le hb hρ (hl a (List.mem_cons_self ..)) hi
      have := ih fun c hc => hl c (List.mem_cons_of_mem _ hc)
      simp only [binds, List.map_cons, List.sum_cons, Nat.cast_add, Finset.sum_add_distrib] at *
      linarith
  refine (key _ h.fine).trans ?_
  gcongr
  · rw [← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ fun j _ => by exact_mod_cast h.few j
  · exact_mod_cast h.few i
end AllLive.Proof.Steps
