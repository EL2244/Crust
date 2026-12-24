import RobustTables.Witness.Run.Prepare
import RobustTables.Witness.Run.Met
import MoulinTables.Witness.Steady

/-! # Control: no tally before the pass

Two preparers take two different values for `e_u`. With no tally both pass, and one of the two values is false. With the tally neither has passed at this point. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Course
open RobustTools (Wording Tallying Committing holding)
namespace Run
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {α β : Type}

/-- Two preparers start the run, and take the replies `e = 0` and `e = 1`. -/
def rush (j l : p.Party) (b : Name) : Y.Player C Unit := do
  prepare b
  let _ ← turn (.start j b []); let _ ← turn (.start l b [])
  let _ ← turn (.reply j b (.first 0 ∅)); let _ ← turn (.reply l b (.first 1 ∅))

variable {r : Rules} {U : Sets p.Party p.f} {N : ℕ} {key : Key} {E : Fixed Y C} {ε : ℝ} {j l : p.Party} {b a : Name}
theorem rush_ends (ok : X.Ok ε) (hk : KeyTest key.2) (flat : Y.blocks b = none) (ha : a ∈ X.attempts b) (hj : j ∈ X.crew b \ C) (hl : l ∈ X.crew b \ C) (ne : j ≠ l) :
    Ends r U N key E (fun _ w => w.1.2.2 ↔ ¬ r.tally) (rush j l b) (World.first Y C) := by
  refine ends_then (prepare_ends ok hk b) ?_
  rintro _ ⟨⟨s, T, br⟩, τ⟩ ⟨μ, h⟩
  have sj := h.stands hj; have sl := h.stands hl
  obtain rfl : T = _ := h.track
  obtain rfl : τ = _ := h.tallies
  have calm : ¬ br := h.whole
  have go (u : Y.Sight) (e) : ¬ E.Stops r u (.first e ∅) := fun c => c.1.elim nofun
  have last (n) : Sight.rounds Y b ≤ n + 1 := by simp [Sight.rounds, flat]
  have due (e) : (E.opening b []).Takes b (.first e ∅) := ⟨rfl, empty_subset _⟩
  refine ends_seq (on_start sj (by simp) (ends_seq (on_start ⟨sl.known, sl.offers, sl.stage⟩ (by simp [Track.put, ne.symm]) ?_)))
  by_cases t : r.tally
  · refine ends_seq (on_last (u := E.opening b []) ⟨sj.known, sj.offers, sj.stage⟩ (by simp [Track.put, ne]) (due _) (go _ _) (last _) t hj rfl fun _ => ?_)
    refine ends_seq (on_last (u := E.opening b []) ⟨sl.known, sl.offers, sl.stage⟩ (by simp [Track.put, ne.symm]) (due _) (go _ _) (last _) t hl ?_ fun _ =>
      ends_pure (by simp [calm, t]))
    simp only [Committing.State.put, update_apply]
    split_ifs <;> simp [Committing.State.start, ne.symm]
  · refine ends_seq (on_rush (u := E.opening b []) ⟨sj.known, sj.offers, sj.stage⟩ (by simp [Track.put, ne]) (due _) (go _ _) (last _) t ?_)
    refine ends_seq (on_rush (u := E.opening b []) (k := blankKnown Y) (o := (blankOffer Y, μ)) ⟨sl.known, sl.offers, ?_⟩ (by simp [Track.put, ne.symm]) (due _) (go _ _)
      (last _) t (ends_pure (iff_of_true ?_ t)))
    · simp only [Front.note]
      split_ifs
      exacts [by simpa [Front.move, ne.symm] using sl.stage, sl.stage]
    · by_cases z : (s.2.2.nonces a).reply = 0
      · exact .inr (.inl ⟨a, ha, fun e => absurd (congrFun (z.symm.trans e.symm) 0) (show (0 : Short) ≠ 1 by decide)⟩)
      · exact .inl (.inr (.inl ⟨a, ha, Ne.symm z⟩))
end Run
open Run
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}

/-- **The tally is needed.** Take a batch with no fold and an attempt, two preparers outside `C` and a key that passes its test. Whatever the oracles of the game below answer,
the script ends in a broken run if parties pass with no tally. Under all rules it ends in a run that is not broken, which says little: the script hands out no root and no
list, so nobody can pass, and the idle script meets this half too. An echo of the replies would also stop this script. -/
theorem tally_needed {ε : ℝ} (ok : X.Ok ε) (U : Sets p.Party p.f) (N : ℕ) {key : Key} (hk : KeyTest key.2) {b a : Name} (flat : Y.blocks b = none) (ha : a ∈ X.attempts b)
    {j l : p.Party} (hj : j ∈ X.crew b \ C) (hl : l ∈ X.crew b \ C) (ne : j ≠ l) (G : Controls.Fix X) :
    (∀ y ∈ (fixed G.all (ranBy { tally := False } U N key (rush (Y := Y) (C := C) j l b))).support, y.2.2.2) ∧
    ∀ y ∈ (fixed G.all (ran U N key (rush (Y := Y) (C := C) j l b))).support, ¬ y.2.2.2 :=
  ⟨Ends.ranBy (P := fun _ s => s.2.2) fun _ _ => (rush_ends ok hk flat ha hj hl ne).mono fun _ _ h => h.2 id,
    ranBy_all U N key (rush (Y := Y) (C := C) j l b) ▸ Ends.ranBy (P := fun _ s => ¬ s.2.2) fun _ _ => (rush_ends ok hk flat ha hj hl ne).mono fun _ _ h c => h.1 c trivial⟩

/-- On the row among 4 holders, each set of 3 or 4 holders prepares a batch, which has an attempt and two preparers outside any one holder. -/
theorem Run.four_met (n : ℕ) (hn : n = 3 ∨ n = 4) : ∃ (p : Profile) (d : MoulinTables.Chains) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁) (Y : X.Course)
    (U : Sets p.Party p.f) (key : Key) (b a : Name) (j l : p.Party), p.N = 4 ∧ p.f = 1 ∧ Met p d X ∧ RunMet Y ∧ X.Fine U.1 U.1 (MoulinCores.bits 256) ∧
      key.2 ∈ Stock.key.support ∧ KeyTest key.2 ∧ #(X.crew b) = n ∧ a ∈ X.attempts b ∧ j ∈ X.crew b \ U.1 ∧ l ∈ X.crew b \ U.1 ∧ j ≠ l := by
  obtain ⟨p, d, X, _, _, Y, e, h, hY⟩ := run_premises_met _ List.mem_cons_self
  simp only [Prod.mk.injEq] at e
  obtain ⟨hN, hf, -⟩ := e
  have all : #(univ : Finset p.Party) = 4 := by simp [hN]
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset p.Party)) (n := n) (by omega)
  obtain ⟨U, -, hU⟩ := exists_subset_card_eq (s := (univ : Finset p.Party)) (n := p.f) (by omega)
  obtain ⟨b, hb⟩ := (h.laid.often S (by rw [h.ok.holders.2.1]; omega)).nonempty
  obtain rfl : X.crew b = S := hb
  obtain ⟨j, hj, l, hl, ne⟩ := one_lt_card.1 (show 1 < #(X.crew b \ U) by have := le_card_sdiff U (X.crew b); omega)
  obtain ⟨s, hs, hk, -⟩ := MoulinTables.Witness.stock_key
  exact ⟨p, d, X, _, _, Y, ⟨U, hU⟩, (0, s), b, 36 * b, j, l, hN, hf, h, hY, ⟨h.ok, Subset.rfl, hU⟩, hs, hk, hS, by simp [h.laid.attempts], hj, hl, ne⟩
/-- **The premises of this control are met** on the row among 4 holders, with one corrupt holder and a stock key. -/
theorem tally_needed_met : ∃ (p : Profile) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁) (Y : X.Course) (U : Sets p.Party p.f) (key : Key) (b a : Name)
    (j l : p.Party), p.N = 4 ∧ p.f = 1 ∧ X.Fine U.1 U.1 (MoulinCores.bits 256) ∧ RunMet Y ∧ key.2 ∈ Stock.key.support ∧ KeyTest key.2 ∧ Y.blocks b = none ∧
      a ∈ X.attempts b ∧ j ∈ X.crew b \ U.1 ∧ l ∈ X.crew b \ U.1 ∧ j ≠ l := by
  obtain ⟨p, -, X, _, _, Y, U, key, b, a, j, l, hN, hf, -, hY, ok, hs, hk, n, rest⟩ := four_met 4 (.inr rfl)
  exact ⟨p, X, _, _, Y, U, key, b, a, j, l, hN, hf, ok, hY, hs, hk, by rw [hY.folds, if_neg (by omega)], rest⟩

end RobustTables.Witness
