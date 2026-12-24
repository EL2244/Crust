import SeedEngine.Witness.GameFill
import SeedEngine.Witness.GameHonest
import SeedEngine.Witness.GameStrict
import SeedEngine.Proof.HonestFilled
/-! # An honest batch with an own list that is not sent back

The coordinator erases the list of the owner of the one place, the owner writes it back, and the batch passes. A rule that puts
lists in place need not let a batch pass: one that returns a string that nobody reads stops each party. -/
noncomputable section
namespace SeedEngine.Witness.Small
open Common Finset Function Classical Setting
open scoped ENNReal

/-- The coordinator sends zero in place of the list to the owner of the place. -/
def erase : G.Fill := fun P j _ _ e => if P.owner (.prog ()) = some j then 0 else e

theorem restores (known x) : (plan known x).Restores overwrite erase := fun j r m sent lo hi _ own => by
  obtain rfl : r = 1 := le_antisymm (hi.trans_eq (by simp [Program.last, Program.closing, Program.span, Program.height, plan, inputProgram])) lo
  unfold overwrite erase
  split_ifs with h
  exacts [(own (.prog ()) rfl h).symm, rfl]

/-- **The batch passes with a list that is not sent back.** The owner gets zero for each string, the rules meet the premise, and
all honest targets always get a result. -/
theorem erased_passes (known : G.Table) (x : Fin 4 → Z) :
    (∀ r sent e, erase inputProgram 1 r sent e = 0) ∧ (plan known x).Restores overwrite erase ∧
    ∀ r ∈ ((realStripped (profile fun _ => inputProgram) overwrite erase).law
      ((plan known x).run (profile fun _ => inputProgram))).support, ∀ j ≠ 0, (r.2.2 j).isSome := by
  refine ⟨fun _ _ _ => if_pos rfl, restores known x, fun r hr j hj => ?_⟩
  have := (Proof.Honest.passesFilled G ok _ _ (plan known x) input_good (plan_fits known x) _ _ (mem_insert_self _ _)
    (restores known x)).2
  rw [show (plan known x).prog.nodeChance = 0 by simp [Program.nodeChance, plan, inputProgram],
    show (plan known x).refusal _ = 0 by simp only [Plan.refusal, ind_neg (not_refused _ _ _ _), mean_const],
    add_zero, nonpos_iff_eq_zero, mean_ind_eq_zero] at this
  exact not_not.1 (this r hr) j ⟨mem_univ j, by simpa using hj⟩

/-- A rule that returns one string, which the strict profile refuses. -/
def junk : G.Fill := fun _ _ _ _ _ => (16 : Z)

theorem junk_unread (P r) : Strict.strict.read P r (16 : Z) = none :=
  if_neg fun c => absurd c.2 (by show ¬ ZMod.val (16 : ZMod q) < 16; decide +kernel)

/-- **A rule may put lists in place and stop all parties.** On a profile under which an honest batch passes, this rule meets
`Fill.Puts`, and each live party stops at its first reply. -/
theorem junk_stops : junk.Puts Strict.strict ∧ ∀ i n e y (s : G.Real) L, s.runs i n = .live L →
    filling Strict.strict junk (.reply i n e y) s = pure (.stop, { s with runs := put s.runs i n .stopped }) := by
  have h := junk_unread
  refine ⟨fun P j r sent e m k => absurd ((h _ _).symm.trans k) nofun, fun i n e y s L k => ?_⟩
  generalize Strict.strict = X at h ⊢
  simp only [filling, engine, k, advance, junk, h]
  split_ifs <;> rfl

end SeedEngine.Witness.Small
