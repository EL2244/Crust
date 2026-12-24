import Proof.Cover
/-!
A commitment and the child that pays its fee, for Appendix A. The child has only a PQC witness and is called for at
height 0. The adversary can `sweep` the coin after `δ` blocks. The party relies on the commitment too if `both` holds.
-/
namespace Upgrade.Cover.Chain

inductive Tx | parent | child | sweep deriving DecidableEq
inductive Wit | ecc | pqc | fee | free deriving DecidableEq
open Tx Wit Item Classical

@[reducible] noncomputable def chain (δ : ℕ) (both : Prop) : Protocol where
  Event := Unit
  Tx := Tx
  Wit := Wit
  Secret := Unit
  Key := Bool
  Msg := Wit
  items w := {signature (decide (w ≠ free)) w}
  pqc w := w ≠ ecc
  completes t
    | ecc | pqc => t = parent
    | fee => t = child
    | free => t = sweep
  conflict t t' := t = parent ∧ t' = sweep ∨ t = sweep ∧ t' = parent
  ancestor p t := p = parent ∧ t = child
  consistent o := (∀ h, sweep ∈ o.block h → δ ≤ h) ∧ (∀ h, child ∈ o.block h → ∃ s ≤ h, parent ∈ o.block s) ∧
    ∀ h h', parent ∈ o.block h → sweep ∉ o.block h'
  needs _ := ∅
  own k := k = true
  oneTime _ := False
  given _ _ := {i | ¬ both ∧ i = signature true ecc}
  gets _ _ := Set.univ
  called _ t := if t = child ∨ t = parent ∧ both then some 0 else none
  usual _ t := if t = parent then ecc else fee
  backup _ t := if t = parent then pqc else fee
  payout o := if ∃ h, sweep ∈ o.block h then 0 else 1

variable {δ Δ D l : ℕ} {both : Prop} {sh : ℕ → Prop}

theorem called_iff {o t e} : (chain δ both).called o t = some e ↔ (t = child ∨ t = parent ∧ both) ∧ e = 0 := by
  simp only [chain]; split_ifs with h <;> simp [h, eq_comm]

theorem makes {o s t w} (c : (chain δ both).completes t w) : Makes (P := chain δ both) o s t w :=
  ⟨c, fun _ _ => ⟨0, by omega, trivial⟩⟩

theorem able : Able (chain δ both) := fun _ _ t e c =>
  makes (by obtain ⟨rfl | ⟨rfl, -⟩, -⟩ := called_iff.1 c <;> simp)

theorem covered : Covered (chain δ both) where
  unaided _ _ t e c := by obtain ⟨rfl | ⟨rfl, -⟩, -⟩ := called_iff.1 c <;> exact ⟨by simp, makes (by simp)⟩
  harmless r l := by
    refine harmless able l ⟨fun s t x _ k => by simp at k, fun h k m₁ m₂ _ ot => ot.elim, fun s t k m t' w' se i _ c j => ?_⟩
    obtain ⟨-, e, c', -⟩ := l.sends s t _ se
    obtain ⟨rfl | ⟨rfl, -⟩, -⟩ := called_iff.1 c' <;> cases w' <;> simp_all

theorem guarantees (le : Δ ≤ D) (lt : D < δ) : Guarantees (chain δ both) 1 Δ D := fun r l _ _ tk => by
  have : Settled r.outline child (0 + D) :=
    (tk child 0 (called_iff.2 ⟨.inl rfl, rfl⟩)).elim (·.mono (by omega)) (·.2)
  obtain ⟨s, a, t', b, rfl | c | ⟨_, ⟨rfl, -⟩, c⟩⟩ := this
  · obtain ⟨s', -, k⟩ := l.consistent.2.1 s b
    exact (ite_eq_right fun ⟨h, g⟩ => l.consistent.2.2 s' h k g).ge
  · simp at c
  · obtain rfl : t' = sweep := by simpa using c
    have := l.consistent.1 s b; omega

theorem ordered : Ordered (chain δ True) where
  founded := ⟨fun _ => ⟨_, fun _ k => k.1 ▸ ⟨_, fun _ k => by simp at k⟩⟩⟩
  first _ _ _ _ _ c a := .inr ⟨0, by omega, called_iff.2 ⟨.inr ⟨a.1, trivial⟩, rfl⟩⟩

/-- The commitment with its child meets the hypotheses of the proposition without notice. -/
theorem premises (le : Δ ≤ D) (lt : D < δ) : let P := chain δ True
    Able P ∧ Covered P ∧ Ordered P ∧ Guarantees P 1 Δ D :=
  ⟨able, covered, ordered, guarantees le lt⟩

variable (δ Δ both) in
/-- The cutoff is at `Δ - 1`, where the party sends again. Block `m` holds both transactions, or else the sweep. -/
def story (m : ℕ) : Run (chain δ both) where
  events _ := ∅
  mined h t w := h = m ∧ if both then t = parent ∧ w = pqc ∨ t = child ∧ w = fee else t = sweep ∧ w = free
  sent s t w := (s = 0 ∨ s = Δ - 1) ∧ (t = child ∧ w = fee ∨ both ∧ t = parent ∧ w = if s = 0 then ecc else pqc)

theorem settled_iff {m h t} (n : t ≠ sweep) : Settled (story δ Δ both m).outline t h ↔ m ≤ h := by
  refine ⟨fun ⟨_, a, _, ⟨_, k, _⟩, _⟩ => k ▸ a, fun a => ⟨m, a, ?_⟩⟩
  by_cases b : both
  · exact ⟨t, by cases t <;> simp_all [Run.outline, story], .inl rfl⟩
  · exact ⟨sweep, by simp [Run.outline, story, b], by cases t <;> simp_all⟩

/-- The nodes hold the ECC witness and the child below the cutoff, and from there on what has a PQC parent. -/
theorem disabled {m : ℕ} (h : 2 ≤ Δ) (lt : Δ - 1 < m) (h₁ : both → m ≤ 2 * Δ - 1) (h₂ : ¬ both → δ ≤ m) :
    Disabled ⟨Δ - 1, 0, False, l, sh⟩ Δ (Δ - 1) (story δ Δ both m) := by
  have seen : ∀ {h s t w}, s < h → (story δ Δ both m).sent s t w → (chain δ both).completes t w →
      (story δ Δ both m).Spends h t w := fun a k c => ⟨c, by rintro _ rfl; exact .inl (.inr ⟨_, a, _, _, k, rfl⟩)⟩
  have fee₀ : (story δ Δ both m).sent 0 child fee := ⟨.inl rfl, .inl ⟨rfl, rfl⟩⟩
  have pqc₁ : both → (story δ Δ both m).sent (Δ - 1) parent pqc := fun b =>
    ⟨.inr rfl, .inr ⟨b, rfl, (ite_eq_right (by omega)).symm⟩⟩
  have P := fun h => settled_iff (δ := δ) (Δ := Δ) (both := both) (m := m) (h := h) (t := parent) (by simp)
  have C := fun h => settled_iff (δ := δ) (Δ := Δ) (both := both) (m := m) (h := h) (t := child) (by simp)
  refine ⟨⟨?_, by simp [story], ?_, fun _ _ _ _ _ _ => ⟨0, by omega, trivial⟩, ?_, ?_⟩, ?_,
    ⟨fun h t => match t with
      | parent => if h < Δ - 1 then some ecc else if both then some pqc else none
      | child => if h < Δ - 1 ∨ both then some fee else none
      | sweep => none, fun _ _ => none, ?_, ?_, ?_, ?_, nofun, ?_⟩, ?_⟩
  · by_cases b : both <;> simp_all [Run.outline, story]
  · rintro _ t w ⟨rfl, k⟩
    split_ifs at k with b
    · rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [seen lt (pqc₁ b) rfl, seen (by omega) fee₀ rfl]
    · obtain ⟨rfl, rfl⟩ := k
      exact ⟨rfl, by rintro _ rfl; exact .inr (.inl (by simp))⟩
  · rintro s t w ⟨-, ⟨rfl, rfl⟩ | ⟨b, rfl, rfl⟩⟩
    · exact ⟨makes rfl, 0, called_iff.2 ⟨.inl rfl, rfl⟩, .inr ⟨by omega, by simp⟩⟩
    · exact ⟨makes (by split_ifs <;> rfl), 0, called_iff.2 ⟨.inr ⟨rfl, b⟩, rfl⟩, by by_cases s = 0 <;> simp [*]⟩
  · intro t e c
    obtain ⟨rfl | ⟨rfl, b⟩, rfl⟩ := called_iff.1 c
    exacts [⟨_, fee₀⟩, ⟨_, .inl rfl, .inr ⟨b, rfl, rfl⟩⟩]
  · rintro _ t w ⟨rfl, k⟩ -
    split_ifs at k
    · rcases k with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
    · simp [k.2]
  · intro h t w k
    cases t <;> simp only at k <;> [skip; skip; cases k] <;> split_ifs at k <;> cases k
    · by_cases b : both
      · exact seen (s := 0) (by omega) ⟨.inl rfl, .inr ⟨b, rfl, rfl⟩⟩ rfl
      · exact ⟨rfl, by rintro _ rfl; exact .inl (.inl ⟨0, by omega, b, rfl⟩)⟩
    · exact seen (by omega) (pqc₁ ‹_›) rfl
    · exact seen (by omega) fee₀ rfl
  · rintro s t w ⟨a, ⟨rfl, rfl⟩ | ⟨b, rfl, rfl⟩⟩ -
    · by_cases b : both <;> simp [P, C, b]; omega
    · simp only [b]; right; left; split_ifs <;> simp
  · intro h t w k
    by_cases b : both <;> by_cases a : h + 1 < Δ - 1 <;> by_cases a' : h < Δ - 1 <;> cases t <;>
      simp [P, C, a, a', b] at k ⊢ <;> first | exact .inl k | omega | (subst k; simp; omega)
  · intro h t w k a
    cases t <;> simp only at k a <;> [skip; skip; cases k] <;> split_ifs at k <;> cases k <;> simp; omega
  · intro t e s w c _ k k' p _ up
    obtain ⟨rfl | ⟨rfl, b⟩, rfl⟩ := called_iff.1 c
    · obtain ⟨w', g⟩ := up parent ⟨rfl, rfl⟩
      have g₀ := g s le_rfl (by omega)
      have g₁ := g (s + Δ - 1) (by omega) (by omega)
      simp only [P, C] at g₀ g₁ ⊢
      by_contra n
      have g₀ := (g₀.resolve_left (by omega)).1
      have g₁ := (g₁.resolve_left (by omega)).1
      rw [ite_eq_right (by omega)] at g₁
      split_ifs at g₀ g₁ with a b b <;> cases g₀.trans g₁.symm
      have := h₁ b; omega
    · have g₁ := k' (s + Δ - 1) (by omega) (by omega)
      simp only [P] at k g₁ ⊢
      rw [ite_eq_right (by omega), ite_eq_left b] at g₁
      split_ifs at k with a
      · cases k.trans g₁.symm
      · have := h₁ b; omega
  · intro s t w
    have : Δ - 1 ≠ 0 := by omega
    cases t <;> simp only [Pending, P, C, Makes] <;> simp [story] <;> grind

/-- Without notice, the commitment and its child can both take `2Δ - 1` blocks. -/
theorem run_with_child (δ : ℕ) (h : 2 ≤ Δ) : ∃ r : Run (chain δ True), Disabled ⟨Δ - 1, 0, False, l, sh⟩ Δ (Δ - 1) r ∧
    r.sent 0 parent ecc ∧ r.sent 0 child fee ∧ ¬ Settled r.outline parent (2 * Δ - 2) ∧
    ¬ Settled r.outline child (2 * Δ - 2) ∧ r.mined (2 * Δ - 1) child fee :=
  ⟨story δ Δ True (2 * Δ - 1), disabled h (by omega) (by simp) (by simp), by simp [story], by simp [story],
    by rw [settled_iff (by simp)]; omega, by rw [settled_iff (by simp)]; omega, by simp [story]⟩

/-- A party that relies on the child of another's ECC spend loses, however long the delay. -/
theorem foreign_parent (h : 2 ≤ Δ) (le : Δ ≤ δ) : ¬ Safe (chain δ False) 1 ⟨Δ - 1, 0, False, l, sh⟩ Δ (Δ - 1) := fun S => by
  have := S _ (disabled (m := δ) h (by omega) (by simp) (by simp))
  simp [Run.outline, story] at this

end Upgrade.Cover.Chain
