import Gyre.Engine.Proof.SchemeCaps
import Gyre.Engine.Proof.Sum
/-! # Witness: what the game shows the adversary, and what its caps take away -/
noncomputable section
namespace Gyre.Engine.Witness
open Common Gyre.Circuit Classical Finset
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

/-- The answers of the real game. -/
abbrev real' (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) :=
  answer (Q := Empty) (R := fun _ => Unit) (σ := Unit) Γ H E (fun _ _ _ _ _ v z => pure (v, z)) ω
/-- A dealer that accepts a list shows each corrupt party its points, in each row that the batch uses. -/
theorem deal_shows (ω : Coins p) (s : State p) (n : ℕ) (x : Proc p) (M : Members p) (hx : s.procs[n]? = some x)
    (ok : x.members = none ∧ M x.party = some n ∧ p.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ p.T + p.f ∧
      ∀ i ∉ p.C, ∀ m ∈ M i, ∃ y ∈ s.procs[m]?, y.party = i ∧ y.task = x.task) :
    Leaves (fun y => ∀ i ∈ p.C, (List.ofFn fun t => (trim (rowsOf (x.task, M)) (ω.of n) t).at i) <:+: y.1)
      (real' Γ H E ω (.deal n M) (s, ())) := by
  simp only [real', answer, Move.proc, hx, if_pos ok]
  intro γ i hi
  obtain ⟨a, b, e⟩ := List.append_of_mem (mem_toList.2 hi)
  refine List.IsInfix.trans ?_ (List.prefix_append _ _).isInfix
  rw [e, List.flatMap_append, List.flatMap_cons]
  exact ⟨_, _, List.append_assoc ..⟩
/-- A member that has voted shows all its coins once `T` votes count. -/
theorem disclose_shows (ω : Coins p) (s : State p) (n : ℕ) (x : Proc p) (M : Members p) (hx : s.procs[n]? = some x)
    (hM : x.members = some M) (h₁ : (x.party, (x.task, M), .vote) ∈ s.said) (h₂ : p.T ≤ s.count (x.task, M) .vote) :
    real' Γ H E ω (.disclose n) (s, ()) =
      pure ((List.ofFn (ω.of n)).flatMap List.ofFn, { s with disclosed := (x.party, (x.task, M)) :: s.disclosed }, ()) := by
  simp only [real', answer, Move.proc, hx, hM, Option.elim, step, h₁, h₂, and_self, if_true]
/-- A pad can be read if one of its ends is corrupt or has disclosed the batch. -/
theorem pad_shows (ω : Coins p) (s : State p) (x : PadIn p)
    (h : ∃ i ∈ [x.2.2.2.2.1, x.2.2.2.2.2], i ∈ p.C ∨ (i, x.1) ∈ s.disclosed) :
    real' Γ H E ω (.pad x) (s, ()) = (fun r => ([r], s, ())) <$> padOf x := by
  simp only [real', answer]
  rw [if_pos (by simpa using h)]

/-- The game with no caps: a valid signature under a stored key, on a message that fewer than `T - |C|` honest members echoed at each place. -/
def uncapped (H : Bytes → Out) (E : Rho → Mat) (𝒜 : Adversary p) : (World.plain H E).Prog Prop := do
  let ((name, m, σ), s, _) ← play gyre H E (fun _ _ _ _ _ _ v z => pure (v, z)) () 𝒜
  pure ((← accepts (World.plain H E).hash 55 (.of (name.rho, E name.rho) name.t) m σ) ∧ (∃ i, (s.stored i name).isSome) ∧
    ∀ w B M V, #p.C + #{j | (j, (Task.sign name w B, M), Statement.vouch (V ++ [.message m])) ∈ s.said} < p.T)
/-- The caps take away only runs that pass them: at the counts that the processes allow, the game is the game with no caps. -/
theorem caps_only (hp : p.Ok) (𝒜 : Adversary p) : (World.plain H E).Pr (uncapped H E 𝒜) =
    (World.plain H E).Pr (game gyre H E p.procs (p.procs * Scheme.most p) 𝒜) := by
  refine congrArg ENNReal.toReal (Eq.trans ?_ (game_mean _ _ 𝒜).symm)
  show Env.closed.law (uncapped H E 𝒜) True = _
  rw [← mean_ind_true]
  refine (congrArg (mean · Common.ind) (closed_law_bind _ _)).trans ?_
  rw [mean_bind]
  refine (congrArg (mean · _) (Env.closed.law_sample_seq _ fun ω => real gyre H E 𝒜 ω)).trans ?_
  rw [mean_bind]
  refine mean_congr _ fun ω _ => mean_congr _ fun y hy => ?_
  refine (congrArg (mean · Common.ind) (closed_law_bind _ _)).trans ?_
  rw [mean_bind]
  refine (congrArg (mean · _) (law_accepts H (y.1.1.rho, E y.1.1.rho) y.1.1.t y.1.2.1 y.1.2.2)).trans ?_
  rw [mean_pure]
  refine (congrArg (mean · Common.ind) (Env.closed.law_pure _)).trans ((mean_pure _ _).trans (congrArg Common.ind (propext ?_)))
  have c := Scheme.caps hp (real_reached 𝒜 ω y hy)
  simp only [State.Excused, not_exists, not_le, c.1, c.2, and_true]
end Gyre.Engine.Witness
