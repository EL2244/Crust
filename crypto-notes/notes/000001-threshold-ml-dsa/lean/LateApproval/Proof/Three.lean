import LateApproval.Proof.Three.Ruled
import LateApproval.Proof.Three.Track
import LateApproval.Proof.Three.Same
import LateApproval.Proof.Three.Counts
import LateApproval.Proof.Signer
import MoulinTables.Proof.Tests.Form

/-! # Three rounds over the ideal steps, with no gate: the steps joined -/
noncomputable section
namespace LateApproval.Three
open Common Common.KeyOnly Finset Function Classical MoulinTables
open MoulinCores (bits smoothFactor)
open MoulinCores.Join
open MoulinTables.Join (odds_nonneg)

/-- The signer with rules is close to the simulator, at points that were not written. -/
theorem close (core : StepCore) (form : ThreeOk) {p : Profile} (ok : p.Ok) (N : Counts) (ball) (key : Key) (gb : GoodKey key → GoodBall key.2 ball) :
    Bounded (α := Prop × Bytes × High)
      ⟨_, detached (ruled p N) N.caps ball key, ((ruled p N).start, 0), fun r => r.1.1 ∧ (ruled p N).valid r.2.1 ∧ ¬ excused r.2.1 r.1.2.1 r.1.2.2⟩
      ⟨_, spared N.caps (sparer p N) ball key.pub, ((sparer p N).start, 0, []), fun r => r.1.1 ∧ r.1.2 ∉ r.2.2.2⟩
      (chain (⟨smoothFactor ^ N.tries, 1, 0⟩ :: stages .three N)) := by
  intro D
  have s := one_le_smoothFactor
  have r0 := rest_pos .three
  have b₁ := bits_pos 340; have b₂ := bits_pos Row.three.farBits; have b₃ := bits_pos 500
  by_cases good : GoodKey key
  · have e1 := (track p N ball key ok D).1 good
    have e2 := core (three p.seeds) p N ball key (lifted D) (form _ ok.sizes.2.1) good (gb good)
    have e3 := same (N := N) (ball := ball) (k := key.pub) ok.ranks good.2.1 D
    have n := odds_nonneg ⟨_, veiled (spare (F := Flagged p) Prod.snd N ball key.pub), some {}, Unwritten⟩ (lifted D)
    rw [chain, Real.rpow_one, add_zero]
    refine e1.trans (mul_le_mul_of_nonneg_left (e2.trans ?_) (by positivity))
    simp only [stages, chain, Real.rpow_one, one_mul, add_zero]
    gcongr
  · refine ((track p N ball key ok D).2 good).trans_le ?_
    have n := odds_nonneg (R := Ask.Shown (p := p))
      ⟨_, spared N.caps (sparer p N) ball key.pub, ((sparer p N).start, 0, []), fun r => r.1.1 ∧ r.1.2 ∉ r.2.2.2⟩ D
    simp only [stages, chain, Real.rpow_one, one_mul, add_zero]
    positivity
theorem toNma_ruled {p : Profile} (C C' : Finset p.Party) (Q m : ℕ) (N : Counts) (A : Adversary p (Bytes × Sig)) :
    toNmaStrict (caps m) (sparer p N) (Prod.fst <$> around C C' Q A) = forger C C' Q m A := by
  funext k
  have e₁ : sparse (caps m) (sparer p N) k.pk = sparse (caps m) (sparing p) k.pk := by funext y s; cases y <;> rfl
  have e : sparseHost (caps m) (sparer p N) k = sparseHost (caps m) (sparing p) k := by
    funext x s; cases x
    · rfl
    · rw [sparseHost, sparseHost, e₁]
  rw [forger, toNmaStrict, toNmaStrict, e]

/-- **The bound for released messages.** -/
theorem core_of (core : StepCore) (signer : StepSigner) (verdict : Verdict) (errors : KnownErrors) : Core := by
  intro p C C' Q A h m ok hC hf hQ calls
  obtain ⟨c1, c2⟩ := stepCounts p C C' Q _ A h m calls
  obtain ⟨fr, light⟩ := stepFresh p ⟨Q, 32 * m + 1⟩ ok
  have rule := ruled_le p C C' Q A m ok hC hf c2
  rw [← toNma_ruled C C' Q m ⟨Q, 32 * m + 1⟩]
  refine le_trans ?_ (signer (ruled p ⟨Q, 32 * m + 1⟩) (sparer p _) excused .three Q h m (Prod.fst <$> around C C' Q A) hQ rfl (caps_eq Q m ▸ fr) light.step
    calls_simulate (fun _ _ => trivial) (fun k x s hA => only_simulate ok.ranks _ k.pub hA x s)
    (fun ball k gb => caps_eq Q m ▸ close core (threeOk verdict errors) ok ⟨Q, 32 * m + 1⟩ ball k gb) (Law.calls_map.2 c1) (Law.calls_map.2 c2))
  rw [caps_eq Q m]; exact rule

end LateApproval.Three
