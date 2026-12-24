import Gyre.Reshare.Witness.Fifty
/-! # Witness: what the game with committees shows the adversary, and a winner within counted moves -/
noncomputable section
namespace Gyre.Reshare.Witness
open Common Classical Finset
open Gyre.Engine (Setup Members Coins Suite trim gyre)
open Gyre.Band.Engine (band)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

/-- The answers of the real game. -/
abbrev real' (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) :=
  answer (Q := Empty) (R := fun _ => Unit) (σ := Unit) Γ H E (fun _ _ _ _ _ v z => pure (v, z)) ω
/-- A dealer that accepts a list shows each corrupt member of its committee its points. -/
theorem deal_shows (ω : Coins p) (s : State p) (n : ℕ) (x : Proc p) (M : Members p) (hx : s.procs[n]? = some x)
    (ok : x.members = none ∧ M x.party = some n ∧ (∀ i, (M i).isSome → i ∈ x.task.com.members) ∧
      x.task.com.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ x.task.com.T + x.task.com.f ∧
      ∀ i ∉ p.C, ∀ m ∈ M i, ∃ y ∈ s.procs[m]?, y.party = i ∧ y.task = x.task) :
    Leaves (fun y => ∀ i ∈ p.C ∩ x.task.com.members,
        (List.ofFn fun t => x.task.com.at (trim (rowsOf (x.task, M)) (dealt ω x.task.com n) t) i) <:+: y.1)
      (real' Γ H E ω (.deal n M) (s, ())) := by
  simp only [real', answer, Move.proc, hx, if_pos ok]
  intro γ i hi
  obtain ⟨a, b, e⟩ := List.append_of_mem (mem_toList.2 hi)
  refine List.IsInfix.trans ?_ (List.prefix_append _ _).isInfix
  rw [e, List.flatMap_append, List.flatMap_cons]
  exact ⟨_, _, List.append_assoc ..⟩
/-- A member that has voted shows all its coins once the votes reach its committee's threshold. -/
theorem disclose_shows (ω : Coins p) (s : State p) (n : ℕ) (x : Proc p) (M : Members p) (hx : s.procs[n]? = some x)
    (hM : x.members = some M) (h₁ : (x.party, (x.task, M), .vote) ∈ s.said) (h₂ : x.task.com.T ≤ s.count (x.task, M) .vote) :
    real' Γ H E ω (.disclose n) (s, ()) =
      pure ((List.ofFn (ω.of n)).flatMap List.ofFn, { s with disclosed := (x.party, (x.task, M)) :: s.disclosed }, ()) := by
  simp only [real', answer, Move.proc, hx, hM, Option.elim, step, h₁, h₂, and_self, if_true]
/-- A pad can be read if one of its ends is corrupt or has disclosed the batch. -/
theorem pad_shows (ω : Coins p) (s : State p) (x : PadIn p)
    (h : ∃ i ∈ [x.2.2.2.2.1, x.2.2.2.2.2], i ∈ p.C ∨ (i, x.1) ∈ s.disclosed) :
    real' Γ H E ω (.pad x) (s, ()) = (fun r => ([r], s, ())) <$> padOf x := by
  simp only [real', answer]
  rw [if_pos (by simpa using h)]
theorem moves_calls (o : Move p → Bool) (l : List (Move p)) : (moves l).Calls o l.length := by
  induction l with
  | nil => trivial
  | cons mv l ih => exact ⟨(Bool.toNat_le _).trans (Nat.le_add_left 1 _), fun _ => ih.mono (by
      have := Bool.toNat_le (o mv); simp only [List.length_cons]; omega)⟩
/-- At 17 of 25 the premise on counts holds for an adversary that wins, with either setting of the masks. -/
theorem bounded_wins (H E) (m : Bytes) :
    (∃ (𝒜 : Adversary fifty) (NG N qG a : ℕ), Bounded 𝒜 qG a ∧ 0 < (World.plain H E).Pr (game gyre H E NG N 𝒜)) ∧
    ∃ (𝒜 : Adversary fifty) (NG N qG a : ℕ), Bounded 𝒜 qG a ∧ 0 < (World.plain H E).Pr (game band H E NG N 𝒜) :=
  let ⟨l, _, NG, N, _, h⟩ := winnable Engine.gyreGood H E old 1610 roomy_fifty.1 old_fit (by rw [honest_old]; decide) m
  let ⟨l', _, NG', N', _, h'⟩ := winnable Band.Engine.good H E old 1610 roomy_fifty.1 old_fit (by rw [honest_old]; decide) m
  ⟨⟨_, NG, N, _, _, ⟨(moves_calls _ l).map, (moves_calls _ l).map⟩, h⟩,
    _, NG', N', _, _, ⟨(moves_calls _ l').map, (moves_calls _ l').map⟩, h'⟩
end Gyre.Reshare.Witness
