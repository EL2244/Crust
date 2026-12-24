import Refine.SeedEngine.Proof.Program.Effects
import Refine.SeedEngine.Proof.Plan.Facts
import Refine.SeedEngine.Statement.Spread
/-! # Programs with the two further calls have the sizes of Sound -/
noncomputable section
namespace Refine.SeedEngine.Batch.Spread
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Build (Sound)
variable {c : Program} {n : ℕ}

theorem sound_onCovering (h : Sound c n) : Sound (onCovering c) n :=
  ⟨h.small, h.terms, h.modes, h.slot, h.lengths, h.sums, h.nodes, h.publics, h.steps, h.lines, h.ties, h.numbers, h.factors, h.regions,
    h.stars, h.wide, h.picks, h.kind⟩
theorem sound_inParts (h : Sound c n) : Sound (inParts c) n :=
  ⟨h.small, h.terms, h.modes, h.slot, h.lengths, h.sums, h.nodes, h.publics, h.steps, h.lines, h.ties, h.numbers, h.factors, h.regions,
    h.stars, h.wide, h.picks, h.kind⟩
theorem Built.lt (h : Built c n) : n < 2 ^ 31 := by induction h <;> assumption
theorem Built.sound (h : Built c n) : Sound c n := by
  induction h with
  | new t p m ht hm =>
    refine ⟨by omega, ht, ⟨rfl, rfl, rfl, Build.vec_nil⟩, ht.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl,
      .plain rfl⟩ <;> simp [Build.new]
  | call x _ hx h1 hm ih => exact ih.call (by omega) x hx h1
  | onCovering _ ih => exact sound_onCovering ih
  | inParts _ ih => exact sound_inParts ih
  | pack on _ ih => exact ih.packing on
/-- A program that is not refused has more than 2f preparers. -/
theorem Built.many (h : Built c n) (ok : c.refused = false) : 2 * c.plan.terms.f.val < Build.card c.plan.parties.preparers := by
  induction h with
  | new t p =>
    have a : Build.Within p.wide p.preparers ∧ 2 * t.f.val < Build.card p.wide := by
      simp only [Build.new, Bool.not_eq_false', decide_eq_true_eq] at ok
      exact ⟨ok.2.2.1, ok.2.2.2.2.1⟩
    refine a.2.trans_le (Finset.card_le_card fun j hj => ?_)
    rw [Proof.mem_members] at hj ⊢
    have := hj.2
    rw [← show _ = p.wide.val from a.1, Nat.testBit_and, Bool.and_eq_true] at this
    exact ⟨hj.1, this.2⟩
  | call x b hx h1 hm ih =>
    have e := b.sound.extends x hx (by omega)
    rw [e.fixed.1, e.fixed.2]; exact ih (e.refused ok)
  | onCovering _ ih => exact ih ((Build.need_refused ..).1 ok).1
  | inParts _ ih => exact ih ((Build.need_refused ..).1 ok).1
  | pack _ _ ih => exact ih ok

end Refine.SeedEngine.Batch.Spread
