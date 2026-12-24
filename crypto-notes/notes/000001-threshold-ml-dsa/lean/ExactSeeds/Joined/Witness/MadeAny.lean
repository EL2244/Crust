import ExactSeeds.Joined.Witness.Made
import ExactSeeds.Joined.Witness.DeployedSigns
import ExactSeeds.Joined.Proof.MovedKey
/-! # One suite among nine holders makes a key beside each corrupt set -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common Suite
open Prep.Key.Design (program)
open Keygen (make fails)
set_option maxRecDepth 4000

abbrev four : SeedEngine.Sets (Fin 9) 4 := ⟨{0, 1, 2, 3}, by decide⟩
/-- The suite, written for no corrupt holder. -/
abbrev calm (expandA : Rho → Mat) := suite true ∅ four (empty_subset _) expandA
theorem calm_full (expandA : Rho → Mat) : (calm expandA).Full expandA := by
  refine ⟨runs_fits .., suite_fits .., (suite_rings ..).1, (suite_rings ..).2, rfl, rfl, Keygen.places_le _ _,
    fun ν => ⟨ν, _, rfl, rfl, Keygen.last_le _ _, key_node_lt ∅ four _ expandA⟩,
    ⟨?_, by norm_num [fewKeys], by norm_num [fewKeys], by norm_num [fewKeys], (by decide : 9 ≤ 2 ^ 32)⟩, (deployed_met true).2.1 _ ?_,
    fun A => ⟨setup_fits .., Prep.Witness.Full.places_le _, ⟨(0, none), (picker_first _).trans_ne nofun⟩, batch_rounds true ∅ four _ A⟩⟩
  · exact le_of_eq_of_le (congrArg (2 ^ 30 + · * 2 ^ 30)
      (by decide : 2 + (Fintype.card (Fin 9) + 1) * SeedEngine.parts 19 = 1902)) (by norm_num)
  · constructor <;> norm_num [fewUnder, fewKeys]

theorem key_reads (κ : Prep.Witness.Key) (e lead P r m) : (Keygen.profile κ e).read P r ((keyPlan κ e lead).write r m) = some m := by
  have key {α : Type} [Fintype α] (a : α) : (if h : (Fintype.equivFin α a : ℕ) < Fintype.card α then
      some ((Fintype.equivFin α).symm ⟨_, h⟩) else none) = some a := (dif_pos (Fin.is_lt _)).trans (by simp)
  dsimp only [Keygen.profile, keyPlan]
  exact key m
variable (e : Rho → Mat) (C : Finset (Fin 9)) (U : SeedEngine.Sets (Fin 9) 4) (lead : Fin 9)
/-- The plan of key generation under the sets `C` and `U`. -/
def movedPlan : ((calm e).under C U).E.Plan where
  prog := Move.program (E := (calm e).E) (C.map (calm e).holder.toEmbedding) (program (Keygen.order (key ∅ four (empty_subset _) 0) e))
  known := Classical.arbitrary _
  lasting := fun _ _ => none
  priv := fun _ => ()
  salt := Classical.arbitrary _
  name := id
  source := fun _ c => c.elim
  first := fun _ _ => ()
  entry := fun _ _ _ => ()
  rule := fun _ _ _ => 0
  write := fun r m => (keyPlan (key ∅ four (empty_subset _) 0) e lead).write r
    (Move.msg (E := Move.setting (calm e).E (C.map (calm e).holder.toEmbedding)) (calm e).E.corrupt m)
  lead := lead
theorem movedPlan_fits : (movedPlan e C U lead).Fits ((calm e).under C U).X where
  parse _ _ := rfl
  fresh _ c := c.elim
  allowed _ _ := trivial
  needs _ l := l.elim
  shared _ l := l.elim
  read r m _ _ _ := by
    have step {E : SeedEngine.Setting} (X : E.Profile) (D : Finset E.H) (P r y) (m : (Move.setting E D).Msg)
        (h : ∀ P, X.read P r y = some (Move.msg (E := Move.setting E D) E.corrupt m)) : (Move.profile D X).read P r y = some m :=
      (congrArg (Option.map _) (h _)).trans (congrArg some (Moving.msg_forth D m))
    refine step (calm e).X _ _ r _ m fun _ => key_reads _ e lead ..
  back x b k := nomatch (show (none : Option _) = some b from k)
theorem moved_target (x) : (movedPlan e C U lead).prog.target x = none :=
  (congrArg (·.target x) (Proof.Moved.program_move (C := C.map (calm e).holder.toEmbedding) (U := ((calm e).under C U).K.base.plus)
    (Keygen.order (key ∅ four (empty_subset _) 0) e))).symm.trans (Keygen.no_target _ x)
theorem moved_small : (movedPlan e C U lead).prog.nodeChance + 1 / 2 ^ 69 ≤ 1 / 2 ^ 68 :=
  le_of_eq_of_le (congrArg (· + _) (sum_congr rfl fun c _ => by cases c <;> rfl)) (Keygen.small ∅ four (empty_subset _) e)
/-- The coordinator of key generation. -/
abbrev maker := make (S := (calm e).under C U) (movedPlan e C U lead)
variable {C U}
theorem moved_fits (within : C ⊆ U.1) : ((calm e).under C U).Fits e C (q ^ 11) := Proof.Moved.fits_move (suite_fits ..) within
theorem maker_fails (within : C ⊆ U.1) (H) : fails (S := (calm e).under C U) H C (maker e C U lead) ≤ 1 / 2 ^ 68 :=
  (Keygen.fails_make (fun _ _ => rfl) (moved_target e C U lead) (moved_fits e within) (movedPlan_fits e C U lead) ⟨rfl, rfl⟩).trans
    (moved_small e C U lead)
theorem maker_any (none : C = ∅) (H κ₀) : fails (S := (calm e).under C U) H ∅
    (call (R := ((calm e).under C U).Answers) (.inr (.fix fun _ => κ₀)) >>= fun _ => maker e C U lead) ≤ 1 / 2 ^ 68 := by
  subst none
  exact (Keygen.fails_any (fun _ _ => rfl) (moved_target e ∅ U lead) (movedPlan_fits e ∅ U lead) ⟨rfl, rfl⟩
    (moved_fits e (empty_subset _)) κ₀).trans (moved_small e ∅ U lead)
theorem maker_keeps (within : C ⊆ U.1) :
    Suite.Keeps (maker e C U lead) ⟨2 ^ 21, 2 ^ 21, 2 ^ 21, 2 ^ 21, 1⟩ ⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0⟩ := by
  refine Keygen.make_keeps ((moved_fits e within).programs (fun _ => 0) _ rfl).2.2.1 ?_
  have a : Fintype.card ((s : ((calm e).under C U).E.S) × ((calm e).under C U).E.Las s) = 0 := Fintype.card_eq_zero_iff.2 ⟨fun l => l.2.elim⟩
  have l : (movedPlan e C U lead).prog.last ≤ 78 := Keygen.last_le (key ∅ four (empty_subset _) 0) e
  rw [a, show Fintype.card ((calm e).under C U).E.H = 9 from Fintype.card_fin 9, show ((calm e).under C U).E.deep = 19 from rfl, one_mul]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ l)) _).trans (by decide)
theorem maker_apart : (maker e C U lead).Calls (onKeys fun _ => true) 0 := Keygen.make_under Keygen.on_keys
end ExactSeeds.Joined.Witness
