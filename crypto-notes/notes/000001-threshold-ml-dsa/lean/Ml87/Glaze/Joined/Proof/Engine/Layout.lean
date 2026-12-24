import Ml87.Glaze.MoulinUnaided.Proof.EngineSharedDrawn
import Ml87.Glaze.Joined.Proof.Engine.Gives
import Ml87.Glaze.Joined.Proof.Engine.Room
-- A copy of `Glaze.Joined.Proof.Engine.Layout` at the constants of ML-DSA-87.
/-! # The pool in a session of the engine: lemma A5, the figures, and one order for each name -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Function Classical

theorem small : Small := fun r hr N hN => by
  obtain ⟨-, f, t⟩ := MoulinUnaided.Engine.numbers r hr
  have r' : (r : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hr
  have N' : (N : ℝ) ≤ 128 := by exact_mod_cast hN
  have p : (2 : ℝ) ^ (-0.7 : ℝ) ≤ 0.62 := le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by norm_num) (by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (-0.7 * (10 : ℕ) : ℝ) = (-7 : ℤ) by norm_num, Real.rpow_intCast]; norm_num)
  have a : (2 : ℝ) ^ (-130.7 : ℝ) ≤ 0.62 / 2 ^ 130 := by
    rw [show (-130.7 : ℝ) = -0.7 - (130 : ℕ) by norm_num, Real.rpow_sub (by norm_num), Real.rpow_natCast]; gcongr
  have c : (1 : ℝ) / 2 ^ 93000 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  have d : Moulin.Engine.factor r * (r * 2 ^ (-135 : ℝ)) ≤ 1.0003 * (1 / 2 ^ 71) :=
    mul_le_mul f t (by positivity) (by norm_num)
  have s : Moulin.Engine.soundnessError r ≤ 1 / 2 ^ 200 + 2 ^ 64 * (0.62 / 2 ^ 130) := add_le_add c (by gcongr)
  have e : (N : ℝ) / 2 ^ 294 ≤ 128 / 2 ^ 200 :=
    div_le_div₀ (by positivity) N' (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  exact ⟨f, (add_le_add (add_le_add e s) d).trans (by norm_num)⟩


theorem lawWith_leaves {Q α σ : Type} {R : Q → Type} {P : α → Prop} (h : (x : Q) → σ → PMF (R x × σ)) {p : Prog Q R α} (hp : Leaves P p) (s : σ) :
    ∀ r ∈ (lawWith h p s).support, P r.1 := by
  induction p generalizing s with
  | ret a => intro r hr; rw [lawWith, PMF.mem_support_pure_iff] at hr; exact hr ▸ hp
  | draw p k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hp b) s r hb
  | ask x k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih _ (hp _) _ r hb
/-- A call of the network keeps the task of each name. -/
theorem carry_task {Γ : Setting} {C : Finset (Party Γ.ρ)} (s) (x : Net Γ C) (z : Desk Γ C) :
    Leaves (fun y => ∀ id, ∀ t ∈ z.task id, y.2.task id = some t) (x.carry s z) := by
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

end Glaze.Game.Joined.OnEngine
