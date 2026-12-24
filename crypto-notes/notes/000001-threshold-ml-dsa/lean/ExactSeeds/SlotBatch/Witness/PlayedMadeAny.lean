import ExactSeeds.SlotBatch.Witness.PlayedMade
import ExactSeeds.SlotBatch.Witness.PlayedDeployedSigns
import ExactSeeds.SlotBatch.Witness.JoinMet
/-! # One suite among 25 holders makes a key beside each corrupt set -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness
open Classical Finset Function Common Suite
open Prep.Key.Design (program)
open Prep.Key (Wide.plan Wide.order)
open Keygen (make fails)
open SlotBatch.Witness SlotBatch.Witness.Join
open SlotRuns (Engine)
set_option maxRecDepth 4000

/-- The three choices of an instance: lever (b), short verdicts, and the way to give out the key. -/
structure Choice where (lever brief again : Bool)
variable (z : Choice)
/-- The suite, written for no corrupt holder. -/
abbrev calm (expandA : Rho → Mat) := suite nobody z.lever z.brief z.again expandA
theorem calm_full (expandA : Rho → Mat) : (calm z expandA).Full expandA z.lever z.brief z.again := by
  refine ⟨runs_met .., suite_met .., ⟨?_, by norm_num [fewKeys], by norm_num [fewKeys], by norm_num [fewKeys], (by decide : 25 ≤ 2 ^ 32)⟩,
    fun A => ⟨Full.setting_paired .., Full.rings .., (Full.bound_small nobody A z.lever _ ?_ ?_ ?_ ?_ ?_).1, ?_, ?_, ?_,
      fun _ => ⟨?_, ?_⟩⟩, engine_sized .., rfl, (by decide : 8 ≤ 12)⟩
  · exact le_of_eq_of_le (congrArg (2 ^ 30 + · * 2 ^ 30)
      (by decide : 2 + (Fintype.card (Fin 25) + 1) * SeedEngine.parts 19 = 4942)) (by norm_num)
  all_goals norm_num [fewUnder, fewKeys, Counts.runs, Engine.Counts.calls]

variable (e : Rho → Mat) (C : Finset (Fin 25)) (U : SeedEngine.Sets (Fin 25) 8) (lead : Fin 25)
/-- The plan of key generation for no corrupt holder, and under the sets `C` and `U`. -/
abbrev calmPlan : (calm z e).E.Plan := Wide.plan nobody e z.again (given z.lever)
def movedPlan : ((calm z e).under C U).E.Plan where
  prog := Move.program (E := (calm z e).E) (C.map (calm z e).holder.toEmbedding) (calmPlan z e).prog
  known := Classical.arbitrary _
  lasting := fun _ _ => none
  priv := fun _ => ()
  salt := Classical.arbitrary _
  name := id
  source := fun _ c => c.elim
  first := fun _ _ => ()
  entry := fun _ _ _ => ()
  rule := fun _ _ _ => 0
  write := fun r m => (calmPlan z e).write r
    (Moving.msg (E := Move.setting (calm z e).E (C.map (calm z e).holder.toEmbedding)) (calm z e).E.corrupt m)
  lead := lead
  back := (calmPlan z e).back
theorem movedPlan_fits : (movedPlan z e C U lead).Fits ((calm z e).under C U).X where
  parse _ _ := rfl
  fresh _ c := c.elim
  allowed _ _ := trivial
  needs _ l := l.elim
  shared _ l := l.elim
  read r m _ _ _ := by
    have step {E : SeedEngine.Setting} (X : E.Profile) (D : Finset E.H) (P r y) (m : (Move.setting E D).Msg)
        (h : ∀ P, X.read P r y = some (Moving.msg (E := Move.setting E D) E.corrupt m)) : (Move.profile D X).read P r y = some m :=
      (congrArg (Option.map _) (h _)).trans (congrArg some (Moving.msg_forth D m))
    exact step (calm z e).X _ _ r _ m fun _ => (Prep.Key.Wide.coding _).2 _
  back := (Prep.Key.Wide.plan_fits nobody e z.again (given z.lever)).back
theorem moved_target (x) : (movedPlan z e C U lead).prog.target x = none := by
  have := Prep.Key.Honest.roles (Wide.order nobody e z.again (given z.lever)) x
  unfold SeedEngine.Setting.Program.target
  rw [show (movedPlan z e C U lead).prog.role x = Move.role (E := (calm z e).E) _ ((program (Wide.order nobody e z.again (given z.lever))).role x)
    from rfl]
  revert this
  cases (program (Wide.order nobody e z.again (given z.lever))).role x <;> first | exact fun _ => rfl | exact fun h => h.elim
theorem moved_small : (movedPlan z e C U lead).prog.nodeChance + 1 / 2 ^ 69 ≤ 1 / 2 ^ 68 := by
  have zero : (movedPlan z e C U lead).prog.nodeChance = 0 :=
    sum_eq_zero fun c _ => by rw [show ((movedPlan z e C U lead).prog.blocks c).length = 0 by cases c <;> rfl]; simp
  rw [zero, zero_add]
  gcongr <;> norm_num
theorem moved_out : ∃ r x, (movedPlan z e C U lead).prog.out r x ≠ none :=
  ⟨.small, (0, (0 : Fin 9)), fun n => Prep.Key.Wide.out_ne nobody e z.again (given z.lever) (s := .small) nofun
    ⟨.short, .key₁ 0, rfl, rfl, trivial⟩ (Option.map_eq_none_iff.1 n)⟩
/-- The coordinator of key generation. -/
abbrev maker := make (S := (calm z e).under C U) (movedPlan z e C U lead)
variable {C U}
theorem moved_fits (within : C ⊆ U.1) : ((calm z e).under C U).Fits e C (Engine.least z.brief) :=
  Proof.Moved.fits_move (suite_fits nobody ..) within
theorem maker_fails (within : C ⊆ U.1) (H) : fails (S := (calm z e).under C U) H C (maker z e C U lead) ≤ 1 / 2 ^ 68 :=
  (Keygen.fails_make (fun _ _ => rfl) (moved_target z e C U lead) (moved_fits z e within) (movedPlan_fits z e C U lead)
    (moved_out z e C U lead) ⟨rfl, rfl⟩).trans (moved_small z e C U lead)
theorem maker_any (none : C = ∅) (H κ₀) : fails (S := (calm z e).under C U) H ∅
    (call (R := ((calm z e).under C U).Answers) (.inr (.fix fun _ => κ₀)) >>= fun _ => maker z e C U lead) ≤ 1 / 2 ^ 68 := by
  subst none
  exact (Keygen.fails_any (fun _ _ => rfl) (moved_target z e ∅ U lead) (movedPlan_fits z e ∅ U lead) (moved_out z e ∅ U lead) ⟨rfl, rfl⟩
    (moved_fits z e (empty_subset _)) κ₀).trans (moved_small z e ∅ U lead)
theorem maker_keeps (within : C ⊆ U.1) :
    Suite.Keeps (maker z e C U lead) ⟨2 ^ 26, 2 ^ 26, 2 ^ 26, 2 ^ 26, 1⟩ ⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0⟩ := by
  refine Keygen.make_keeps ((moved_fits z e within).programs (fun _ => 0) _ rfl).2.2.1 ?_
  have a : Fintype.card ((s : ((calm z e).under C U).E.S) × ((calm z e).under C U).E.Las s) = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun l => l.2.elim⟩
  have l : (movedPlan z e C U lead).prog.last ≤ 70 := Prep.Key.Wide.last_le nobody e z.again (given z.lever)
  rw [a, show Fintype.card ((calm z e).under C U).E.H = 25 from Fintype.card_fin 25, show ((calm z e).under C U).E.deep = 19 from rfl, one_mul]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ l)) _).trans (by decide)
theorem maker_apart : (maker z e C U lead).Calls (onKeys fun _ => true) 0 := Keygen.make_under Keygen.on_keys
end ExactSeeds.SlotBatch.Joined.Witness
