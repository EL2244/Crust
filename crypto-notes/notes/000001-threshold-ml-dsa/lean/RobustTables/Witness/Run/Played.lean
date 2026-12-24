import RobustTables.Witness.Run.Rounds
import RobustTables.Witness.Run.NoTally

/-! # The run for `u` can be played to a pass, and the set `K` must enter the chain -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Course Run
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {U : Sets p.Party p.f} {ε : ℝ} {key : Key} {b : Name}

theorem Run.Done.same (ok : X.Ok ε) (U : Sets p.Party p.f) {K : Finset Name} {w : World Y C} (h : Done b (fun _ => K) w) : (fun s : X.State × Y.Track × Prop =>
    ¬ s.2.2 ∧ ((s.1.1.chosen b = some K ∧ ∀ j ∈ X.crew b, s.1.1.stage j b = .passed) ∨ (Y.blocks b ≠ none ∧ Stopped b s.2.1))) w.1 := by
  obtain ⟨j₀, h₀⟩ := card_pos.1 (show 0 < #(X.crew b) by have := Passes.wide ok U.2 (b := b); omega)
  rcases h with h | h
  · obtain ⟨K₁, e⟩ := Option.ne_none_iff_exists'.1 (h.done j₀ h₀).1
    obtain ⟨_, -, rfl⟩ := h.first K₁ e
    exact ⟨fun c => (h.broken.1 c).elim fun _ x => x.2 e, .inl ⟨e, fun j hj => (h.done j hj).2 e⟩⟩
  · exact ⟨h.2.2, .inr ⟨h.1, h.2.1⟩⟩
/-- **An honest coordinator brings the run to a pass.** Take a batch with no corrupt preparer, a set `K` of its attempts and a key that passes its test. Whatever the oracles of
the game below answer, the script ends in a run that is not broken. All preparers have passed with the set `K`, unless the check folds and a coin of a level has met a node.
No bound on the chance of such a stop is given, and the script does not go on to a signature. Among `3f + 1` preparers the premise leaves no corrupt holder. -/
theorem run_plays (fine : X.Fine C U.1 ε) (ok : Y.Ok) (hk : KeyTest key.2) (free : ∀ j ∈ X.crew b, j ∉ C) {K : Finset Name} (hK : K ⊆ (X.attempts b).toFinset)
    (N : ℕ) (G : Controls.Fix X) : ∀ y ∈ (fixed G.all (ran U N key (play (Y := Y) (C := C) b (fun _ => K) K))).support, let (_, s, T, broken) := y
      ¬ broken ∧ ((s.1.chosen b = some K ∧ ∀ j ∈ X.crew b, s.1.stage j b = .passed) ∨ (Y.blocks b ≠ none ∧ Stopped b T)) := by
  have := Ends.ranBy (r := {}) (U := U) (N := N) (G := G) (P := fun _ s =>
    ¬ s.2.2 ∧ ((s.1.1.chosen b = some K ∧ ∀ j ∈ X.crew b, s.1.1.stage j b = .passed) ∨ (Y.blocks b ≠ none ∧ Stopped b s.2.1))) (fun _ _ => 
    (play_ends (K := fun _ => K) (K₀ := K) ⟨fine, ok, free, trivial, trivial, fun _ => hK, fun _ => by simp⟩ hk).mono
    fun _ _ => Done.same fine.ok U)
  rwa [ranBy_all] at this
/-- **The set `K` must enter the chain.** Let the chain leave it out, and let the coordinator name different sets to two preparers of a batch with no corrupt preparer. Whatever the
oracles of the game below answer, the script ends in a broken run, unless the check folds and a coin of a level has met a node. -/
theorem chain_needed (fine : X.Fine C U.1 ε) (ok : Y.Ok) (hk : KeyTest key.2) (free : ∀ j ∈ X.crew b, j ∉ C) {K : p.Party → Finset Name}
    (hK : ∀ j, K j ⊆ (X.attempts b).toFinset) {j l : p.Party} (hj : j ∈ X.crew b) (hl : l ∈ X.crew b) (ne : K j ≠ K l) (N : ℕ) (G : Controls.Fix X) :
    ∀ y ∈ (fixed G.all (ranBy { chain := False } U N key (play (Y := Y) (C := C) b K ∅))).support, let (_, _, T, broken) := y
      broken ∨ (Y.blocks b ≠ none ∧ Stopped b T) :=
  Ends.ranBy (P := fun _ s => s.2.2 ∨ (Y.blocks b ≠ none ∧ Stopped b s.2.1)) fun _ _ =>
    (play_ends ⟨fine, ok, free, trivial, trivial, hK, fun _ => if_neg id⟩ hk).mono fun _ w h => h.imp (fun h => h.broken.2 (by
      by_cases c : w.1.1.1.chosen b = some (K j)
      exacts [⟨l, hl, fun e => ne (Option.some.inj (c.symm.trans e))⟩, ⟨j, hj, c⟩])) fun h => ⟨h.1, h.2.1⟩
/-- **The premises of both are met** among 4 and among 25 holders with a stock key, for each number `M` of preparers. With `3f + 1` preparers no holder is corrupt and the check has
no fold. With fewer it folds, and a set `C` of `3f + 1 - M` holders is corrupt. -/
theorem run_plays_met : ∀ x ∈ [(4, 1), (25, 8)], ∃ (p : Profile) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁) (Y : X.Course) (key : Key),
    (p.N, p.f) = x ∧ RunMet Y ∧ key.2 ∈ Stock.key.support ∧ KeyTest key.2 ∧ ∀ M, 2 * p.f + 1 ≤ M → M ≤ 3 * p.f + 1 →
      ∃ (C : Finset p.Party) (U : Sets p.Party p.f) (b : Name) (K : p.Party → Finset Name), X.Fine C U.1 (MoulinCores.bits 256) ∧ #C + M = 3 * p.f + 1 ∧ #(X.crew b) = M ∧
        (∀ j ∈ X.crew b, j ∉ C) ∧ (Y.blocks b = none ↔ M = 3 * p.f + 1) ∧ (∀ j, K j ⊆ (X.attempts b).toFinset) ∧ ∃ j ∈ X.crew b, ∃ l ∈ X.crew b, K j ≠ K l := fun x hx => by
  obtain ⟨p, d, X, _, _, Y, e, h, hY⟩ : ∃ (p : Profile) (d : MoulinTables.Chains) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁) (Y : X.Course),
      ((p.N, p.f) = x ∧ 0 < p.f) ∧ Met p d X ∧ RunMet Y := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · obtain ⟨p, d, X, _, _, Y, e, h⟩ := run_premises_met _ List.mem_cons_self
      simp only [Prod.mk.injEq] at e
      exact ⟨p, d, X, _, _, Y, ⟨Prod.ext e.1 e.2.1, by omega⟩, h⟩
    · obtain ⟨p, d, X, _, _, Y, e, h⟩ := run_premises_met _ (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [Prod.mk.injEq] at e
      exact ⟨p, d, X, _, _, Y, ⟨Prod.ext e.1 e.2.1, by omega⟩, h⟩
  obtain ⟨s, hs, hk, -⟩ := MoulinTables.Witness.stock_key
  refine ⟨p, X, _, _, Y, (0, s), e.1, hY, hs, hk, fun M lo hi => ?_⟩
  have all : #(univ : Finset p.Party) = 3 * p.f + 1 := by simp [h.ok.holders.1]
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset p.Party)) (n := M) (by omega)
  obtain ⟨b, rfl⟩ : ∃ b, X.crew b = S := (h.laid.often S (by rw [h.ok.holders.2.1]; omega)).nonempty
  have out : #(X.crew b)ᶜ + M = 3 * p.f + 1 := by rw [← hS, card_compl_add_card, ← all, card_univ]
  obtain ⟨C', fine⟩ := h.sets (X.crew b)ᶜ (by omega)
  obtain ⟨j, hj, l, hl, ne⟩ := one_lt_card.1 (show 1 < #(X.crew b) by omega)
  refine ⟨_, ⟨C', fine.card⟩, b, fun i => if i = j then {36 * b} else ∅, fine, out, hS, fun _ => notMem_compl.2, ?_, fun i => ?_, j, hj, l, hl, by simp [ne.symm]⟩
  · rw [hY.folds]; split_ifs <;> simp <;> omega
  · dsimp only; split_ifs <;> simp [h.laid.attempts]

end RobustTables.Witness
