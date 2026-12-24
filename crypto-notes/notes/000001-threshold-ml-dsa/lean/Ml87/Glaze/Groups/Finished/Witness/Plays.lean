import Ml87.Glaze.Groups.Finished.Main
/-! # Plays at 17 of 25: the rules can be met, and four of them are shown needed -/
namespace Ml87.Glaze.Groups.Finished.Witness
open _root_.Glaze.Game _root_.Glaze.Game.Finished Finset

/-- The parties from `a` to `b`. -/
def span (a b : ℕ) : Finset (Fin 25) := {i | a ≤ i.val ∧ i.val ≤ b}
/-- Sixteen cheaters, and two sets of 17 that add party 0 or party 4. -/
def voted : Pool 25 Bool := ⟨true, univ, 17, 21, fun p => insert (if p then 0 else 4) (span 5 20), span 5 20⟩
def votes : List (Act 25 Bool) := [.take 0 true, .vote 4 true, .vote 3 true, .vote 2 true, .vote 1 true]
theorem first (same) : voted.Runs same votes := by
  refine .cons (.cons (.cons (.cons (.cons .nil ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) (by decide) ⟨by decide, subset_univ _, ?_⟩
  any_goals first | decide | exact ⟨rfl, mem_univ _, by simp [Act.who]⟩
  exact ⟨by simp [Act.who], span 0 20, subset_univ _, by decide, fun v => by fin_cases v <;> simp [voted, span]⟩
/-- Under all rules a set of 17 takes a quartet, on four honest votes, sixteen free ones and the taker's own. -/
theorem takes : #voted.U < voted.T ∧ voted.s = _root_.Glaze.Game.Finished.quorum #voted.L voted.T ∧ voted.Runs Eq votes ∧ voted.Full votes true :=
  ⟨by decide, by decide, first _, by decide, fun j => by fin_cases j <;> simp [voted, span, votes]⟩
/-- If a maker may take a quartet that it gave to another pair, two pairs are full at the true quorum. -/
theorem otherPair : ∃ l, voted.Runs (fun _ _ => True) l ∧ voted.Full l true ∧ voted.Full l false := by
  refine ⟨.take 4 false :: .vote 24 false :: .vote 23 false :: .vote 22 false :: .vote 21 false :: votes, ?_,
    ⟨by decide, fun j => by fin_cases j <;> simp [voted, span, votes]⟩, by decide, fun j => by fin_cases j <;> simp [voted, span]⟩
  refine .cons (.cons (.cons (.cons (.cons (first _) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) (by decide) ⟨by decide, subset_univ _, ?_⟩
  any_goals first | decide | exact ⟨rfl, mem_univ _, by simp [Act.who, votes]⟩
  exact ⟨by simp [Act.who, votes], span 4 24, subset_univ _, by decide, fun v => by fin_cases v <;> simp [voted, span]⟩
/-- Two sets of 20 beside sixteen cheaters, in the plain form. -/
def plain : Pool 25 Bool := ⟨false, univ, 17, 20, fun p => if p then span 0 19 else span 5 24, span 4 19⟩
/-- With one member less than the quorum, two pairs are full. -/
theorem smallerSets : ∃ l, plain.Runs Eq l ∧ plain.Full l true ∧ plain.Full l false := by
  refine ⟨[.take 24 false, .take 23 false, .take 22 false, .take 21 false, .take 20 false, .take 3 true, .take 2 true, .take 1 true, .take 0 true], ?_,
    ⟨by decide, fun j => by fin_cases j <;> simp [plain, span]⟩, by decide, fun j => by fin_cases j <;> simp [plain, span]⟩
  refine .cons (.cons (.cons (.cons (.cons (.cons (.cons (.cons (.cons .nil ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_
  all_goals first | decide | exact ⟨by decide, subset_univ _, by decide, by simp [Act.who]⟩
/-- A set of 21 beside sixteen cheaters, in the plain form. -/
def plain21 : Pool 25 Bool := ⟨false, univ, 17, 21, fun p => if p then span 0 20 else span 4 24, span 5 20⟩
theorem plainTakes : #plain21.U < plain21.T ∧ plain21.s = _root_.Glaze.Game.Finished.quorum #plain21.L plain21.T ∧ ∃ l, plain21.Runs Eq l ∧ plain21.Full l true := by
  refine ⟨by decide, by decide, [.take 4 true, .take 3 true, .take 2 true, .take 1 true, .take 0 true], ?_, by decide, fun j => by fin_cases j <;> simp [plain21, span]⟩
  refine .cons (.cons (.cons (.cons (.cons .nil ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_
  all_goals first | decide | exact ⟨by decide, subset_univ _, by decide, by simp [Act.who]⟩
/-- If a party forgets that it took the quartet, as a restored process does, two pairs are full at the true quorum. Each act passes the tests on an empty past. -/
theorem restored : ∃ l, (∀ a ∈ l, a.who ∉ plain21.U ∧ plain21.Allows Eq [] a) ∧ plain21.Full l true ∧ plain21.Full l false := by
  refine ⟨[.take 24 false, .take 23 false, .take 22 false, .take 21 false, .take 4 false, .take 4 true, .take 3 true, .take 2 true, .take 1 true, .take 0 true], ?_,
    ⟨by decide, fun j => by fin_cases j <;> simp [plain21, span]⟩, by decide, fun j => by fin_cases j <;> simp [plain21, span]⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨by decide, by decide, subset_univ _, by decide, nofun⟩
/-- The voted form with 20 votes in place of 21. -/
def voted20 : Pool 25 Bool := ⟨true, univ, 17, 20, fun p => insert (if p then 0 else 21) (span 5 20), span 5 20⟩
theorem fewerVotes : ∃ l, voted20.Runs Eq l ∧ voted20.Full l true ∧ voted20.Full l false := by
  refine ⟨[.take 21 false, .vote 24 false, .vote 23 false, .vote 22 false, .take 0 true, .vote 3 true, .vote 2 true, .vote 1 true], ?_,
    ⟨by decide, fun j => by fin_cases j <;> simp [voted20, span]⟩, by decide, fun j => by fin_cases j <;> simp [voted20, span]⟩
  refine .cons (.cons (.cons (.cons (.cons (.cons (.cons (.cons .nil ?_ ?_) ?_ ?_) ?_ ?_) (by decide) ⟨by decide, subset_univ _, ?_⟩) ?_ ?_) ?_ ?_) ?_ ?_) (by decide) ⟨by decide, subset_univ _, ?_⟩
  any_goals first | decide | exact ⟨rfl, mem_univ _, by simp [Act.who]⟩
  · exact ⟨by simp [Act.who], span 0 3 ∪ span 5 20, subset_univ _, by decide, fun v => by fin_cases v <;> simp [voted20, span]⟩
  · exact ⟨by simp [Act.who], span 5 24, subset_univ _, by decide, fun v => by fin_cases v <;> simp [voted20, span]⟩
deriving instance DecidableEq for Act
/-- No cheater: 21 makers vote, and then the 17 members take. -/
def honest : Pool 25 Unit := ⟨true, univ, 17, 21, fun _ => span 0 16, ∅⟩
def ok : List (Act 25 Unit) → Bool
  | [] => true
  | .vote i _ :: l => ok l && l.all (fun a => a.who != i)
  | .take i p :: l => ok l && decide (i.val ≤ 16) && l.all (fun a => a.who != i || a == .vote i p) && (List.finRange 25).all (fun v => decide (20 < v.val) || l.contains (.vote v p))
theorem sound : ∀ l, ok l = true → honest.Runs Eq l
  | [], _ => .nil
  | .vote i p :: l, h => by
    simp only [ok, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
    exact .cons (sound l h.1) (by simp [honest]) ⟨rfl, mem_univ _, h.2⟩
  | .take i p :: l, h => by
    simp only [ok, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine .cons (sound l h1) (by simp [honest]) ⟨by simp [honest, span, h2], subset_univ _, ?_⟩
    refine (if_pos rfl).mpr ⟨fun a ha e => ⟨p, (h3 a ha).resolve_left (not_not.2 e), rfl⟩, span 0 20, subset_univ _, by decide, fun v hv => .inr (.inr ?_)⟩
    have := h4 v (List.mem_finRange v)
    simp [span] at hv
    exact this.resolve_left (by omega)
theorem honestPlay : honest.s = _root_.Glaze.Game.Finished.quorum #honest.L honest.T ∧ ∃ l, honest.Runs Eq l ∧ honest.Full l () :=
  ⟨by decide, ((List.finRange 25).take 17).map (.take · ()) ++ ((List.finRange 25).take 21).map (.vote · ()), sound _ (by decide +kernel), by decide, by decide +kernel⟩
/-- On one quartet with error 1, a guess of the four keys passes with chance exactly `P⁻⁴`. -/
theorem guessed (Δ₀ : Fin 4 → Score) : (Common.unif (Fin 4 → Score)).toOuterMeasure {Δ | ∀ _ l : Fin 4, Δ l * 1 = Δ₀ l} = 1 / prime ^ 4 := by
  have : {Δ : Fin 4 → Score | ∀ _ l : Fin 4, Δ l * 1 = Δ₀ l} = {Δ₀} := by
    ext Δ; simp only [mul_one, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h => funext fun l => h 0 l, fun h _ l => congrFun h l⟩
  rw [this, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
  simp [ZMod.card]
/-- True links pass always, and so do sums that read the keys. -/
theorem unguarded (s : Fin 4 → Score) : (Common.unif (Fin 4 → Score)).toOuterMeasure {Δ | ∀ _ l : Fin 4, Δ l * 0 = 0} = 1 ∧
    (Common.unif (Fin 4 → Score)).toOuterMeasure {Δ | ∀ j l : Fin 4, Δ l * s j = (fun Δ' : Fin 4 → Score => s j * Δ' l) Δ} = 1 :=
  ⟨(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun _ _ _ _ => mul_zero _, (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun _ _ _ _ => mul_comm ..⟩
/-- One point more than `T - 1` gives the share of the dealer. -/
theorem morePoints (A S : Finset (Fin 25)) (h : #A < #S) (a r) : ∑ j ∈ S, weight S j * through A a r j = a := weighed le_rfl h a r
/-- With three keys the term on row 151 is above `2⁻⁵⁹`. -/
theorem threeKeys : ∃ L ∈ Joined.lines, L.number = 151 ∧ 2⁻¹ ^ 59 < (2 ^ 72 * L.m / L.K / prime ^ 3 : ℚ) := by decide +kernel

end Ml87.Glaze.Groups.Finished.Witness
