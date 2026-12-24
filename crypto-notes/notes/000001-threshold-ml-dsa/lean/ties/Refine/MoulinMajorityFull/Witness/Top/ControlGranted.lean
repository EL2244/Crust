import Refine.MoulinMajorityFull.Witness.Top.Control
/-! # A control with its program named

The program `bad` is written by hand and is not the translated code with a test removed. At its first call it stores a share
in the form of a key generation's, with no approval. Against it, the attacker `biter` ends the play with every call
returned and with a stored share that lacks an approval. So the verdict on approvals can hold in a play that does not
break. The same program with the translated calls would have to run a whole key generation, which no witness here does. -/
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.TopWitness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common (Sends)
open scoped ENNReal

/-- The attacker makes at most three moves and no oracle call. At every table, with at least one fixed chance above 0,
the play against `bad` ends unbroken, `Granted` holds, and so does `Lost`. -/
def ControlGranted : Prop := (∀ i, Law.Calls Move.isOra (biter i) 0) ∧ Sends Move.isOra biter 3 ∧
  ∃ c : ℝ≥0∞, 0 < c ∧ ∀ g : Tables, c ≤ (play kitB 1 bad g biter).toOuterMeasure
    {e | e.2.broke = false ∧ Granted kitB g () e.2 ∧ Lost kitB g e.1 e.2}

theorem run_unbroken (g : Tables) (s : Party big → Dig) (hs : s j1 ≠ s j2) (a w)
    (h : distOn (fun x w => (PMF.uniformOfFintype (Fin 3 → Sixty)).map fun u => World.move kitB 1 bad g u x w)
      (biter (keysOf s)) ({ pk := keysOf s, seeds := s } : World bad g) = PMF.pure (a, w)) : w.broke = false := by
  set R := committeeOf (keysOf s) with hR
  set w0 : World bad g := { pk := keysOf s, seeds := s }
  have h1 := step_committee g w0 R (fits_committee g s hs)
  set w1 : World bad g := { w0 with committees := (0, R) :: w0.committees }
  have h2 := step_spawn g w1 R (List.replicate 64 0) ⟨(0, R), List.mem_cons_self .., rfl⟩ (List.length_replicate ..)
  set w2 : World bad g := { w1 with
    proc := update w1.proc j1 (some (R, false)), calls := update w1.calls j1 0, made := w1.made + 1,
    started := update w1.started j1 (w1.made, R) }
  have h3 := step_ask g w2 R (by simp only [w2, Function.update_self]; try rfl) (by simp only [w2, Function.update_self])
    (fun _ => rfl) (by rw [hR, committee_length]; norm_num)
  simp only [biter, distOn, ans_pure, PMF.pure_bind] at h
  rw [h1] at h; dsimp only at h; rw [h2] at h; dsimp only at h; rw [h3] at h
  have m : (a, w) ∈ (PMF.pure (a, w) : PMF _).support := by simp
  rw [← h, PMF.support_pure, Set.mem_singleton_iff] at m
  rw [(Prod.mk.inj m).2]

theorem controlGranted : ControlGranted := by
  refine ⟨calls_biter, sends_biter, (PMF.uniformOfFintype (Party big → Dig)) seed0, ?_, fun g => ?_⟩
  · simp only [PMF.uniformOfFintype_apply]
    exact ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)
  obtain ⟨w, hw, hg⟩ := run_granted g seed0 seed0_ne
  rw [play, PMF.toOuterMeasure_bind_apply]
  refine le_trans ?_ (ENNReal.le_tsum seed0)
  show _ ≤ _ * (distOn _ (biter (keysOf seed0)) ({ pk := keysOf seed0, seeds := seed0 } : World bad g)).toOuterMeasure _
  rw [hw, PMF.toOuterMeasure_pure_apply, if_pos (show ((.inr (.inl ([], noSig)) : Named big), w) ∈
    {e : Named big × World bad g | e.2.broke = false ∧ Granted kitB g () e.2 ∧ Lost kitB g e.1 e.2} from
      ⟨run_unbroken g seed0 seed0_ne _ w hw, hg, Or.inr (Or.inr (Or.inl hg))⟩), mul_one]
end Refine.MoulinMajorityFull.TopWitness
