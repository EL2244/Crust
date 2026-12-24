import Refine.OwnKeys.Proof.Open
import Refine.OwnKeys.Proof.Table
import Seed.OwnKeys.Proof.Read
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.OwnKeys
open Aeneas Aeneas.Std Result Rust Classical Finset Seed Seed.OwnKeys own_key_timelock
variable {N : ℕ} [X : Ext]
variable {k : MlKem} {H : Oracles N}

theorem verdict_inj {v v'} (h : verdict v = verdict v') : v = v' := by cases v <;> cases v' <;> simp_all [verdict]
theorem verdict_wait {v} (h : v ≠ .Wait) : verdict v ≠ .wait := fun e => h (verdict_inj (v' := .Wait) e)
def dec (d : Reading) : Bool := d matches .Deciding
theorem of_run {tb label given x d v} (hg : Good N tb) (hr : Runs X tb.cx k H) (hl : Short label)
    (h : «open» tb label given x d = ok v) :
    (∀ b, Shows tb x.val b → verdict v = read point k H (model N tb) (tb.d, label) b (releases given) (dec d)) ∧
      ((¬ ∃ b : Message N, Shows tb x.val b) → v = .Refuse) := by
  have := reads tb label given x d hg hr hl
  rw [h, WP.spec_ok] at this
  exact this

theorem codeOneVerdict : CodeOneVerdict k H := by
  intro tb label g g' x v v' hg hr hl h h' w w'
  have a := of_run hg hr hl h
  have a' := of_run hg hr hl h'
  by_cases e : ∃ b : Message N, Shows tb x.val b
  · obtain ⟨b, hb⟩ := e
    have := oneVerdict point k H (model N tb) (tb.d, label) (fit hg) b (releases g) (releases g')
    erw [← a.1 b hb, ← a'.1 b hb] at this
    exact (this (verdict_wait w) (verdict_wait w')).imp verdict_inj fun c => ⟨b, hb, c⟩
  · exact .inl ((a.2 e).trans (a'.2 e).symm)

theorem codeDecides : CodeDecides k H := by
  intro tb label g x v hg hr hl
  refine ⟨fun ht h => ?_, fun g' v' d d' h h' w w' => ?_⟩
  · have a := of_run hg hr hl h
    by_cases e : ∃ b : Message N, Shows tb x.val b
    · obtain ⟨b, hb⟩ := e
      have := (decides point k H (model N tb) (tb.d, label) (fit hg) b (releases g)).1 ht
      erw [← a.1 b hb] at this
      exact fun c => this (c ▸ rfl)
    · rw [a.2 e]; simp
  · have a := of_run hg hr hl h
    have a' := of_run hg hr hl h'
    by_cases e : ∃ b : Message N, Shows tb x.val b
    · obtain ⟨b, hb⟩ := e
      have := (decides point k H (model N tb) (tb.d, label) (fit hg) b (releases g)).2 (releases g')
        (dec d) (dec d')
      rw [← a.1 b hb, ← a'.1 b hb] at this
      exact (this (verdict_wait w) (verdict_wait w')).imp verdict_inj fun ⟨j, κ, κ', c⟩ => ⟨b, j, κ, κ', hb, c⟩
    · exact .inl ((a.2 e).trans (a'.2 e).symm)

theorem codeOpens : CodeOpens k H := by
  intro tb label M fresh a σ out g d hg hr hl h ha hs ht
  have s := seals tb label M fresh a σ hg hr hl h ha
  rw [hs, WP.spec_ok] at s
  obtain ⟨v, hv, -⟩ := WP.spec_imp_exists (reads tb label g out.deref d hg hr hl)
  refine (opens point k H (model N tb) (tb.d, label) (fit hg) σ M (releases g) (dec d) ht).imp_left fun e => ?_
  rw [hv, verdict_inj (v' := .Accept M) (((of_run hg hr hl hv).1 _ (by simpa using s)).trans e)]
end Refine.OwnKeys
