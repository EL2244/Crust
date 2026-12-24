import Graupel.Keygen.Joins.Witness.OneKeyMoving
import Graupel.Keygen.Joins.Witness.OneKeyReplay
import Graupel.Proof.Resharing.KeyHybrid
/-! # One KEM key: the controls, and all claims -/
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Keygen.Links.Joins.OneKey.Control
open Classical Function Common Common.Channels MoulinUnaided _root_.Graupel.Keygen.Joins
open scoped ENNReal

theorem replayed : Replayed := fun _ _ _ _ J _ P κ σ _ _ _ party G H w a p g => by
  intro F j c s
  refine ⟨?_, fun right => ⟨?_, ?_, fun x e => ?_⟩⟩
  · have found : Channels.slotOf (fun a => (w.2 a).1) j c none = some (Exists.choose (p := fun s => σ.host s = j ∧ (w.2 s).1 = c) ⟨a, rfl, rfl⟩) := by
      rw [Channels.slotOf, if_neg (by simp), dif_pos ⟨a, rfl, rfl⟩]
    show (PMF.pure _).bind (fun t : Unit × Kept J P κ σ => fixed g (Prod.fst <$> ((_ <$> ((_ <$> KeyChain.publicSide (joint party G H) t.2.1
      (.half j c (.inr p)) t.2.2) >>= _)) >>= _))) = _
    rw [PMF.pure_bind]
    simp only [KeyChain.publicSide, byOrigin, found, Option.elim, Suite.lookup]
    exact PMF.bind_pure _
  · show (PMF.pure _).bind (fun t : Unit × Kept J P κ σ => PMF.pure (H (κ.decaps (t.2.1.1 j).2 c) (p, j, c))) = _
    rw [PMF.pure_bind, right]; rfl
  · show (pure (H (κ.decaps (w.1 j).2 c) (p, j, c), (), w) : Prog Oracle Oracle.Ans _) = _
    rw [right]
  · show (pure (H (κ.decaps (w.1 j).2 c) (p, j, c), (), w) : Prog Oracle Oracle.Ans _) = _
    rw [right, e]
theorem card_key : (Fintype.card Key : ℝ≥0∞)⁻¹ = .ofReal (1 / 2 ^ 256) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  norm_num
theorem met : Met := fun _ _ _ _ J K₀ P κ σ _ _ _ party G H a y x e => by
  let E := Env.random Oracle.dist
  have real : E.law (sample (unif K₀) >>= fun k => pure (H k y = OnKem.half party G k (.inr (.inr x)))) True = 1 := by
    rw [Channels.law_sample]
    exact (mean_congr _ fun k _ => by rw [eq_true (e k), Env.law_pure]; simp).trans (mean_const ..)
  have random : E.law (sample (unif Key) >>= fun u => sample (unif Key) >>= fun v => pure (u = v)) True = .ofReal (1 / 2 ^ 256) := by
    rw [Channels.law_sample]
    refine (mean_congr _ fun u _ => ?_).trans (mean_const ..)
    rw [Channels.law_sample, ← card_key, ← unif_apply u]
    refine (mean_congr _ fun v _ => ?_).trans (mean_ind_eq ..)
    rw [Env.law_pure]; simp [ind, eq_comm]
  refine le_of_eq (congrArg₂ (· - ·) ?_ ?_).symm
  · refine (congrArg ENNReal.toReal (Eq.trans (congrArg (E.law · True) ?_) real)).trans ENNReal.toReal_one
    refine congrArg (Prog.draw _) (funext fun k => ?_)
    simp only [Prog.bind, Prog.serve, underKeys, Suite.lookup, comp, update_self]; rfl
  · refine (congrArg ENNReal.toReal (Eq.trans (congrArg (E.law · True) ?_) random)).trans (ENNReal.toReal_ofReal (by positivity))
    refine congrArg (Prog.draw _) (funext fun u => ?_)
    simp only [Prog.bind, Prog.serve, Common.keeps, comp]
    rw [@update_of_ne _ _ (Classical.decEq _) _ _ (by simp)]; rfl
end Graupel.Keygen.Links.Joins.OneKey.Control

namespace Graupel.Reshare.Joins.Moving.Control
open Classical Function Common _root_.Graupel.Reshare.Keys Common.Hop Graupel.Proof.Hops.Tool
open Common (avg)
theorem void : Void := fun L kem Z γ s z right apart => by
  intro B
  have keys {k : Pairs L (kem.showing γ)} (m : k ∈ (pairsLaw L (kem.showing γ)).support) :
      ∃ y ∈ kem.keygen.support, k s.1 s.2 = ((y.1, fun c => γ (kem.decaps y.2 c) c), y.2) :=
    ((PMF.mem_support_map_iff ..).1 (pairs_support m s)).imp fun _ u => ⟨u.1, u.2.symm⟩
  have real : (kems L (kem.showing γ) true).chance B = 1 := by
    rw [kems_chance]
    refine (congrArg ENNReal.toReal ((avg_eq_of fun k m => ?_).trans (avg_const _ 1))).trans ENNReal.toReal_one
    obtain ⟨y, hy, e⟩ := keys m
    refine (kemWin_enc ..).trans ((avg_eq_of fun u _ => (avg_eq_of fun w _ => ?_).trans (avg_const _ 1)).trans (avg_const _ 1))
    refine (wins_pure ..).trans ?_
    simp [e, right y hy u, indB]
  have ideal : (kems L (kem.showing γ) false).chance B ≤ 1 / 2 ^ 256 := by
    rw [kems_chance]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((avg_le_avg fun k m => ?_).trans_eq (avg_const ..))
    refine (kemWin_enc ..).trans_le ((avg_le_avg fun u _ => ?_).trans_eq (avg_const ..))
    obtain ⟨y, hy, e⟩ := keys m
    let c := (kem.encaps y.1 u).1
    refine (avg_le_avg (F' := fun w => ind (w = kem.decaps y.2 c)) fun w _ => (wins_pure ..).trans_le ?_).trans
      (le_of_eq ((mean_ind_eq ..).trans ((unif_apply _).trans Keygen.Links.Joins.OneKey.Control.card_key)))
    by_cases q : w = kem.decaps y.2 c
    · simp [q, ind, indB]; split_ifs <;> simp
    · have : γ (kem.decaps y.2 c) c z ≠ γ w c z := fun u => q (apart c u).symm
      simp [e, c, this, indB] at this ⊢
  linarith
end Graupel.Reshare.Joins.Moving.Control

namespace Graupel.Keygen.Joins.Control
theorem oneKeyWon : OneKeyWon := ⟨Links.Joins.OneKey.Control.lifts, Links.Joins.OneKey.Control.reached, Reshare.Joins.Moving.Control.won,
  Reshare.Joins.Moving.Control.reached, Reshare.Joins.Moving.Control.hosts, Reshare.Joins.Moving.Control.sidesWon⟩
theorem oneKeyControls : OneKeyControls :=
  ⟨Links.Joins.OneKey.Control.replayed, Links.Joins.OneKey.Control.met, Reshare.Joins.Moving.Control.inMove, Reshare.Joins.Moving.Control.void⟩
end Graupel.Keygen.Joins.Control
