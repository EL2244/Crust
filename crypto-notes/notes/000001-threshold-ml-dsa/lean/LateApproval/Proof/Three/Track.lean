import LateApproval.Proof.Three.Defs
import LateApproval.Proof.Track
import MoulinTables.Proof.Detach
import MoulinTables.Proof.Flat
import MoulinTables.Proof.Late
import MoulinCores.Proof.Join.Figures

/-! # Three rounds: from the signer on fresh values to the late game, for a win on a message with no pass -/
noncomputable section
namespace LateApproval.Three
open Common Common.KeyOnly Finset Function Classical MoulinTables
open MoulinCores (smoothFactor)
variable {p : Profile}

/-- The log of a call of the vault. -/
def noted (x : Ask p) (r : x.Shown) : Log → Log := Log.note (fun _ => false) x.use (x.up r.1, r.2)
/-- A win on a message with no pass in the log of the caller. -/
def judged (D : Prog (Ask p) Ask.Shown (Prop × Bytes × High)) : Prog (Ask p) Ask.Shown Prop :=
  (fun r => r.1.1 ∧ r.1.2.1 ∉ r.2.released) <$> logged noted D {}
theorem lifted_logged {α : Type} (D : Prog (Ask p) Ask.Shown α) (L : Log) :
    lifted (logged noted D L) = logged (Log.note fun _ => false) (lifted D) L := by
  induction D generalizing L with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b L)
  | ask x k ih =>
    refine congrArg (Prog.ask x.use) (funext fun r => (ih (x.down r.1, r.2) _).trans ?_)
    cases x <;> rfl
theorem lifted_judged (D : Prog (Ask p) Ask.Shown (Prop × Bytes × High)) : lifted (judged D) = unreleased (lifted D) := by
  rw [unreleased, ← lifted_logged]; exact via_map ..

/-- The vault with rules keeps the tie between the log and its record. -/
theorem vault_tied (N : Counts) (ball : Seed → Out) (key : Key) (x : Ask p) (L : Log) (s : Option (Seen₃ p × Vault p))
    (h : ∀ t ∈ s, L.Tied t.1) : ∀ r ∈ (vaultWith N ball key.1.2 (plainAnswer key) x s).support, ∀ t ∈ r.2, (noted x r.1 L).Tied t.1 := by
  intro r hr
  rcases s with _ | s
  · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact nofun
  simp only [vaultWith, guarded] at hr
  split_ifs at hr with al
  swap
  · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact nofun
  rcases Fresh.complete_or x with ⟨l, rfl⟩ | hx
  · rw [vaultAnswer] at hr
    split_ifs at hr
    · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact nofun
    · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      rintro t ⟨⟩
      exact (h s rfl).note _ _ _ _ al.1
  · have va : vaultAnswer ball key.1.2 (plainAnswer key) x s = (fun r => ((r.1, []), some r.2)) <$> plainAnswer key x s := by
      cases x with
      | complete l => exact absurd rfl (hx l)
      | _ => rfl
    rw [va] at hr
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
    rintro t ⟨⟩
    exact (h s rfl).note _ _ _ _ al.1

/-- **A win that the signer does not excuse is a win on a message with no pass in the late game.** Under a key that is not good there is none. -/
theorem track (p : Profile) (N : Counts) (ball : Seed → Out) (key : Key) (ok : p.Ok) (D : Prog (Ask p) Ask.Shown (Prop × Bytes × High)) :
    let real := Run.odds (R := Ask.Shown) ⟨_, detached (ruled p N) N.caps ball key, ((ruled p N).start, 0),
      fun r => r.1.1 ∧ (ruled p N).valid r.2.1 ∧ ¬ excused r.2.1 r.1.2.1 r.1.2.2⟩ D
    (GoodKey key → real ≤ smoothFactor ^ N.tries * (kept (late N ball key.pub (keyed (three p.seeds) key.2)) {}).odds (unreleased (lifted D))) ∧
      (¬ GoodKey key → real = 0) := by
  intro real
  refine ⟨fun good => ?_, fun bad => ?_⟩
  · have e := Detach.abs_inv Prod.fst Detach.Inv (Detach.step (N := N) ok ball good) D (s := (some ({}, {}), 0)) fun _ _ => Nat.zero_le _
    have e1 : real ≤ (kept (vaultWith N ball key.1.2 (plainAnswer key)) ({}, {})).odds (judged D) := by
      have := logged_le noted (fun L s => ∀ t ∈ s, L.Tied t.1) (vault_tied N ball key)
        (E := fun r : (Prop × Bytes × High) × _ => r.1.1 ∧ (ruled p N).valid r.2 ∧ ¬ excused r.2 r.1.2.1 r.1.2.2)
        (E' := fun r => (r.1.1.1 ∧ r.1.1.2.1 ∉ r.1.2.released) ∧ r.2 ≠ none)
        (fun a L s i ⟨w, ⟨t, ht, _⟩, no⟩ => ⟨⟨w, fun m => no ⟨t, ht, (i t ht).1 _ m⟩⟩, by rw [show s = some t from ht]; nofun⟩) D
        (l := {}) (s := some ({}, {})) (by rintro t ⟨⟩; exact tied_start)
      rw [← e, PMF.toOuterMeasure_map_apply] at this
      simp only [Run.odds, real, judged, lawWith_map, PMF.toOuterMeasure_map_apply]
      exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (measure_le_one ..)) this
    have e2 := stepFlat p N ball key ok good (judged D)
    have e3 := stepLate p N ball key good (judged D)
    have e4 : (kept (through (late N ball key.pub (keyed _ key.2))) {}).odds (judged D) =
        (kept (late N ball key.pub (keyed (three p.seeds) key.2)) {}).odds (unreleased (lifted D)) := by
      rw [← lifted_judged]; simp only [Run.odds, lawWith_through]; rfl
    exact e1.trans (e2.trans (mul_le_mul_of_nonneg_left (e3.trans e4.le) (pow_nonneg (zero_le_one.trans MoulinCores.Join.one_le_smoothFactor) _)))
  · have z := (stepDetach p N ball key ok).2 bad ((·.1) <$> D)
    refine le_antisymm (le_of_le_of_eq ?_ z) ENNReal.toReal_nonneg
    simp only [Run.odds, real, lawWith_map, PMF.toOuterMeasure_map_apply]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (measure_le_one ..)) (MeasureTheory.measure_mono fun r h => ⟨h.1, h.2.1⟩)

end LateApproval.Three
