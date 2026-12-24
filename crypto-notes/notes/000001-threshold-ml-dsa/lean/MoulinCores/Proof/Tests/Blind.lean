import MoulinCores.Proof.Plan
import MoulinCores.Proof.Tests.Run

/-! # The blind vault, call by call -/
noncomputable section
namespace MoulinCores.Tests
open Common Common.KeyOnly Classical Function
open scoped ENNReal
variable {p : Profile} {N : Counts} {k : Public}

/-- A call leaves the record as it was, or is allowed and notes its reply. -/
theorem blind_support {x : Ask p} {s : Seen p × (Name → High)} {r} (h : r ∈ (blind N k x s).support) :
    r.2.1 = s.1 ∨ s.1.Allows N x ∧ r.2.1 = s.1.note x r.1 := by
  unfold blind at h
  split_ifs at h with ha
  · right
    refine ⟨ha, ?_⟩
    cases x <;>
    · simp only [bind, PMF.mem_support_bind_iff] at h
      obtain ⟨arc, -, y, -, h⟩ := h
      obtain rfl := (PMF.mem_support_pure_iff ..).1 h
      rfl
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    exact .inl rfl

/-- The rule of the blind vault for a verdict. -/
def blindTest (k : Public) (s : Seen p) (a : Name) (v : View) : PMF (Option (Vec 5 Fq)) := do
  if ← s.toss a v then some <$> ((modq ·.1) <$> given ((s.plan a).response (s.moves a)) (image k.1.2 · = s.coset k.2 a v)) else pure none

theorem blind_eq (x : Ask p) (s : Seen p × (Name → High)) : blind N k x s = blindWith N k (blindTest k) x s := by
  cases x <;> try rfl
  rename_i a v
  simp only [blind, blindWith]
  split_ifs
  · simp only [pure_bind]
    rfl
  · rfl

theorem blindWith_other {test} {x : Ask p} (h : ∀ a v, x ≠ .verdict a v) (s : Seen p × (Name → High)) :
    blindWith N k test x s = blind N k x s := by
  cases x <;> first | rfl | exact absurd rfl (h _ _)

theorem note_tests {x : Ask p} (h : ∀ a v, x ≠ .verdict a v) (s : Seen p) (r : x.Reply) : (s.note x r).tests = s.tests := by
  cases x <;> first | rfl | exact absurd rfl (h _ _) | (simp only [Seen.note]; split_ifs <;> rfl)

/-- A bound between two blind vaults that differ in the rule for the verdict. -/
theorem blindWith_bound {test test' : Seen p → Name → View → PMF (Option (Vec 5 Fq))} {Φ : ℕ → ℝ≥0∞ → ℝ≥0∞} (cap : ℕ)
    (Inv : Seen p → Prop) (keep : ∀ s x r, Inv s → s.Allows N x → Inv (s.note x r))
    (base : ∀ n y, y ≤ 1 → y ≤ Φ n y)
    (jensen : ∀ n (β : Type) (p : PMF β) (g : β → ℝ≥0∞), mean p (fun b => Φ n (g b)) ≤ Φ n (mean p g))
    (room : ∀ s a v, Inv s → s.Allows N (.verdict a v) → s.tests < cap)
    (one : ∀ s a v n, Inv s → s.Allows N (.verdict a v) → ∀ f g : Option (Vec 5 Fq) → ℝ≥0∞, (∀ r, f r ≤ 1) →
      (∀ r, f r ≤ Φ n (g r)) → mean (test s a v) f ≤ Φ (n + 1) (mean (test' s a v) g))
    (start : Inv {}) (D : Prog (Ask p) Ask.Reply Prop) :
    mean (lawWith (blindWith N k test) D ({}, 0)) (fun r => ind r.1) ≤
      Φ cap (mean (lawWith (blindWith N k test') D ({}, 0)) fun r => ind r.1) := by
  refine run_bound (Φ := Φ) (H := blindWith N k test) (G := blindWith N k test') (φ := fun r => ind r.1)
    (fun s => cap - s.1.tests) (fun s => Inv s.1) base jensen ?_ (fun _ => ind_le_one _) D ({}, 0) start
  intro x s hs f g f1 fg
  by_cases hx : ∀ a v, x ≠ .verdict a v
  · rw [blindWith_other hx, blindWith_other hx]
    refine le_trans (mean_mono _ fun r hr => ?_) (jensen _ _ _ g)
    rcases blind_support hr with e | ⟨ha, e⟩
    · simpa only [e] using fg r (e ▸ hs)
    · have := fg r (e ▸ keep _ _ _ hs ha)
      rwa [e, note_tests hx] at this
  · push Not at hx
    obtain ⟨a, v, rfl⟩ := hx
    simp only [blindWith]
    by_cases ha : s.1.Allows N (.verdict a v)
    · simp only [if_pos ha, PMF.monad_map_eq_map, mean_map]
      have lt := room _ _ _ hs ha
      have e : cap - s.1.tests = cap - (s.1.tests + 1) + 1 := by omega
      rw [e]
      exact one _ _ _ _ hs ha _ _ (fun _ => f1 _) fun r => fg (r, _, s.2) (keep _ _ r hs ha)
    · simp only [if_neg ha]
      change mean (PMF.pure _) _ ≤ Φ _ (mean (PMF.pure _) _)
      simp only [mean_pure]
      exact fg _ hs

end MoulinCores.Tests
