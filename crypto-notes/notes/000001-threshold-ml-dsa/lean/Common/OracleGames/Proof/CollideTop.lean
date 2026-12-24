import Common.OracleGames.Statement.Collide
import Common.OracleGames.Proof.SearchBase
import Common.Prog
import Common.Oracle
/-! # The bound on Collide for programs with n calls -/
noncomputable section
namespace Common.Collide
open Classical Function Finset
open scoped ENNReal
variable {X T : Type} {Y : X → Type} (μ : (x : X) → PMF (Y x))

/-- Two drawn points of the table have equal marks. -/
def Clash (g : (x : X) → Y x → T) (U : (x : X) → Option (Y x)) : Prop :=
  ∃ x x' y y', x ≠ x' ∧ U x = some y ∧ U x' = some y' ∧ g x y = g x' y'
theorem fresh (g : (x : X) → Y x → T) (γ : ℝ≥0∞)
    (hg : ∀ x x' y', x ≠ x' → (μ x).toOuterMeasure {y | g x y = g x' y'} ≤ γ) (U : (x : X) → Option (Y x))
    (s : Finset X) (hs : ∀ x, U x ≠ none → x ∈ s) (x : X) (hx : U x = none) :
    ∑' y, μ x y * (if Clash g (update U x (some y)) then 1 else 0) ≤
      s.card * γ + if Clash g U then 1 else 0 := by
  refine (mean_le_add (μ x) (fun y => if Clash g (update U x (some y)) then 1 else 0)
    (fun y => if ∃ x' ∈ s, ∃ y', U x' = some y' ∧ g x y = g x' y' then 1 else 0)
    (if Clash g U then 1 else 0) fun y _ => ?_).trans (add_le_add_left (mean_union (μ x) s
      (fun x' y => ∃ y', U x' = some y' ∧ g x y = g x' y') γ fun x' _ => ?_) _)
  · by_cases h : Clash g (update U x (some y))
    · rw [if_pos h]
      obtain ⟨a, b, c, d, hab, ha, hb, e⟩ := h
      by_cases ax : a = x
      · subst ax
        rw [update_of_ne hab.symm] at hb
        rw [update_self] at ha; cases ha
        rw [if_pos ⟨b, hs b (by simp [hb]), d, hb, e⟩]; exact le_self_add
      · rw [update_of_ne ax] at ha
        by_cases bx : b = x
        · subst bx
          rw [update_self] at hb; cases hb
          rw [if_pos ⟨a, hs a (by simp [ha]), c, ha, e.symm⟩]; exact le_self_add
        · rw [update_of_ne bx] at hb
          rw [if_pos (show Clash g U from ⟨a, b, c, d, hab, ha, hb, e⟩)]; exact le_add_self
    · rw [if_neg h]; exact zero_le
  · cases h : U x' with
    | none => simp
    | some y' =>
      have : x ≠ x' := fun e => by subst e; simp [hx] at h
      simpa using hg x x' y' this
/-- The list after the call c with the value y. -/
def noted (c : Probe X) (y : Y c.point) (l : List ((x : X) × Y x)) : List ((x : X) × Y x) :=
  if c matches .look _ then ⟨c.point, y⟩ :: l else l
theorem core (g : (x : X) → Y x → T) (γ : ℝ≥0∞)
    (hg : ∀ x x' y', x ≠ x' → (μ x).toOuterMeasure {y | g x y = g x' y'} ≤ γ)
    (p : Prog (Probe X) (fun c => Y c.point) Unit) : ∀ m, Law.Calls (fun _ => true) p m → ∀ (l : List ((x : X) × Y x))
    (U : (x : X) → Option (Y x))
    (s : Finset X) (t : ℕ), s.card ≤ t → (∀ x, U x ≠ none → x ∈ s) → (∀ a ∈ l, U a.1 = some a.2) →
    lazy μ ((p.serve answer l).bind fun r =>
      .ret (decide (∃ a ∈ r.2, ∃ b ∈ r.2, a.1 ≠ b.1 ∧ g a.1 a.2 = g b.1 b.2))) U true ≤
      (if Clash g U then 1 else 0) + ∑ i ∈ range m, ((t + i : ℕ) : ℝ≥0∞) * γ := by
  induction p with
  | ret u =>
    intro m _ l U s t _ _ hl
    change PMF.pure _ true ≤ _
    rw [PMF.pure_apply]
    split_ifs with h h'
    · exact le_self_add
    · obtain ⟨a, ha, b, hb, hab, e⟩ := of_decide_eq_true h.symm
      exact (h' ⟨_, _, _, _, hab, hl a ha, hl b hb, e⟩).elim
    all_goals exact zero_le
  | draw q k ih =>
    intro m hm l U s t ht hs hl
    change (q.bind _) true ≤ _
    rw [PMF.bind_apply]
    exact mean_le_of_support _ _ _ fun b hb => ih b m (hm b hb) l U s t ht hs hl
  | ask c k ih =>
    intro m hm l U s t ht hs hl
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := hm.1; simp at this; omega⟩
    have hk : ∀ y, Law.Calls (fun _ => true) (k y) m := hm.2
    change lazy _ (.ask c.point fun y => ((k y).serve answer (noted c y l)).bind _) U true ≤ _
    have agree (U' : (x : X) → Option (Y x)) (y : Y c.point) (h : U' c.point = some y) (h' : ∀ a ∈ l, U' a.1 = some a.2) :
        ∀ a ∈ noted c y l, U' a.1 = some a.2 := by
      unfold noted; split_ifs
      · simpa [h] using h'
      · exact h'
    cases h : U c.point with
    | some y =>
      rw [lazy_some _ h]
      exact (ih y m (hk y) _ U s t ht hs (agree U y h hl)).trans (add_le_add_right (steps_le ..) _)
    | none =>
      rw [lazy_none _ h, PMF.bind_apply, steps_succ, ← add_assoc]
      refine (mean_le_add _ _ _ _ fun y _ => ih y m (hk y) _ _ (insert c.point s) (t + 1)
        ((card_insert_le ..).trans (by omega)) (fun x hx => ?_) (agree _ y (by simp) fun a ha => ?_)).trans
        (add_le_add_left ((fresh μ g γ hg U s hs _ h).trans ?_) _)
      · by_cases e : x = c.point
        · simp [e]
        · rw [update_of_ne e] at hx; exact mem_insert_of_mem (hs x hx)
      · have : a.1 ≠ c.point := fun e => by
          have h' : U a.1 = none := e.symm ▸ h
          rw [hl a ha] at h'; cases h'
        rw [update_of_ne this]; exact hl a ha
      · rw [add_comm]; exact add_le_add_right (mul_le_mul_left (Nat.cast_le.2 ht) _) _
theorem counted : Counted := by
  intro W X T Y ω μ f γ P n h0 hf hP
  have := steps_toReal n (.ofReal γ)
  rw [ENNReal.toReal_ofReal h0] at this
  rw [← this]
  refine ENNReal.toReal_mono (steps_ne_top n ENNReal.ofReal_ne_top) ?_
  change (ω.bind _) true ≤ _
  rw [PMF.bind_apply]
  refine mean_le_of_support _ _ _ fun w _ => (core μ (f w) _ (hf w) (P w) n (hP w) [] _ ∅ 0 (by simp) (by simp) (by simp)).trans ?_
  rw [if_neg (by simp [Clash]), zero_add]
end Common.Collide
