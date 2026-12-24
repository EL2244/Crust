import RobustTables.Proof.Blame.Plan
import RobustTools.Proof.Keys

/-! # The honest holders form a quorum, and each quorum gives the true values -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}

theorem quorum' : Quorum := fun p R _ π C w y hN hC hw hy => by
  have card : 2 * p.f + 1 ≤ #(univ \ C) := by
    rw [card_sdiff_of_subset (subset_univ C), card_univ, Fintype.card_fin]; omega
  refine ⟨⟨card, ?_⟩, fun T hT ⟨_, g, d, _, fit⟩ => ?_⟩
  · obtain ⟨v, h⟩ := hw.shares 0
    exact ⟨v, (h.of_univ _).congr (fun l hl => (hy l (mem_sdiff.1 hl).2).symm) rfl⟩
  obtain ⟨g₀, d₀, h₀⟩ := hw
  have big : p.f < #(T \ C) := by have := le_card_sdiff C T; omega
  have same {g' : Polynomial R} (d' : g'.natDegree ≤ p.f) (e : ∀ l, g'.eval (π.x l) = w l) : g = g' :=
    Interp.ext π.x (T \ C) (π.apart_on _) g g' (by omega) (by omega) fun l hl => by
      rw [fit l (mem_sdiff.1 hl).1, hy l (mem_sdiff.1 hl).2, e l]
  have value (a) : valueAt π a T y = g.eval a :=
    Points.Shares.interpolate (S := ↑T) ⟨g, d, rfl, fit⟩ subset_rfl (by omega)
  exact ⟨fun l => by rw [value, same d₀ fun l => h₀ l trivial, h₀ l trivial],
    fun a v ⟨g', d', e, h⟩ => by rw [value, same d' fun l => h l trivial, e]⟩

end RobustTables.Blame
