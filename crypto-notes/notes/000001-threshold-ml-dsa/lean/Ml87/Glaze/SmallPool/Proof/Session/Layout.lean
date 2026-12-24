import Ml87.Glaze.SmallPool.Proof.Places
-- At the constants of ML-DSA-87.
/-! # The pool in a session of the engine: one order for each name

Calls of the network keep the task of each name, and calls of a member keep the desk. -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Common hiding Vec
open Function Classical

/-- A call of the network keeps the task of each name. -/
theorem carry_task {Γ : Setting} {C : Finset (Party Γ.ρ)} (s) (x : Net Γ C) (z : Desk Γ C) :
    Leaves (fun y => ∀ id, ∀ t ∈ z.task id, y.2.task id = some t) (forward s x z) := by
  cases x with
  | crs => exact fun _ _ h => h
  | start | coin | pass => exact fun _ _ _ h => h
  | reply c x held =>
    intro l
    show Leaves _ (Option.elim _ _ _)
    cases l[c]? with
    | none => exact fun _ _ h => h
    | some a =>
      show Leaves _ (ite _ _ _)
      split_ifs
      · exact fun _ _ h => h
      · intro y id t h
        show Desk.task (ite _ _ _) id = _
        split_ifs <;> exact h
  | seat id c =>
    intro l
    show Leaves _ (Option.elim _ _ _)
    cases l[c]? with
    | none => exact fun _ _ h => h
    | some a =>
      show Leaves _ (ite _ _ _)
      split_ifs with q
      · intro _ id' t h
        show update z.task id _ id' = _
        by_cases e : id' = id
        · subst e; rw [update_self, q.2.2.1 t h]
        · rw [update_of_ne e]; exact h
      · exact fun _ _ h => h
/-- A call of a member keeps the desk. -/
theorem own_desk {Γ : Setting} {C : Finset (Party Γ.ρ)} {r bad i x z} : ∀ y ∈ ((engine Γ C r).own bad i x z).support, y.2.2.1 = z.2.1 := by
  intro y hy
  dsimp only [engine] at hy
  split_ifs at hy
  · rw [(PMF.mem_support_pure_iff ..).1 hy]
  cases x with
  | take =>
    rw [(PMF.mem_support_pure_iff ..).1 hy]
    simp only [Option.elim]
    split
    · beta_reduce; split_ifs <;> rfl
    · rfl
  | passed => rw [(PMF.mem_support_pure_iff ..).1 hy]
  | _ =>
    simp only [Option.elim] at hy
    split at hy
    · beta_reduce at hy
      split_ifs at hy
      · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; rfl
      · rw [(PMF.mem_support_pure_iff ..).1 hy]
    · rw [(PMF.mem_support_pure_iff ..).1 hy]
theorem ordered : Ordered := fun Γ C r => by
  refine ⟨fun z id => (z.2.1.task id).map order, fun bad x z y hy id B hB => ?_, fun bad i x z y hy id B hB => by beta_reduce; rw [own_desk y hy]; exact hB,
    fun bad i id T B z _ y hy ne => ?_⟩
  · obtain ⟨y', hy', rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hB
    exact congrArg (Option.map order) (lawWith_leaves _ (carry_task z.1 x z.2.1) _ y' hy' id t ht)
  · beta_reduce
    rw [own_desk y hy]
    dsimp only [engine] at hy
    split_ifs at hy
    · exact absurd (congrArg Prod.fst ((PMF.mem_support_pure_iff ..).1 hy)) ne
    rw [(PMF.mem_support_pure_iff ..).1 hy] at ne
    cases ht : z.2.1.task id with
    | none => simp [ht] at ne
    | some t =>
      simp only [Option.elim] at ne
      split at ne
      · rename_i p hp
        beta_reduce at ne
        split_ifs at ne with q
        · have : p.1 = t := by
            simp only [ht, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hp
            obtain ⟨_, -, _, -, rfl⟩ := hp; rfl
          rw [← q.2.1, this]; rfl
        · exact absurd rfl ne
      · exact absurd rfl ne

end Glaze.Game.Joined.OnEngine.Squares
