import Seed.Witness.EpochRealFrame
import Seed.Witness.EpochRealForged
/-! # The epoch over the real layers can be played in the small world -/
noncomputable section
namespace Seed.Witness.EpochReal
open Classical Finset Common Seed.Keys Seed.Witness.Session Seed.EpochReal Seed.EpochReal.World
variable {C : Type} [Fintype C] (m : Timelock.Kem C) (Lb : Type) [Fintype Lb] (H H') (seeds : Bool)
attribute [local irreducible] play afterShow afterCorrupt afterErase
theorem one_in : (1 : Zp) ∈ pts 4 := by simpa using mem_pts 0 (show 0 < 4 by norm_num)
omit [Fintype C] in
theorem small_moves : Phase.Moves (plainKem Key) (⟨keysCore m, ∅, 0, pts 4⟩ : Phase.Game ..) := by
  have e : @SDiff.sdiff _ (@Finset.instSDiff Zp fun a b => propDecidable (a = b)) (pts 4) ∅ = pts 4 :=
    @sdiff_empty _ (_) _
  have c : #(pts 4) = 4 := card_pts (by norm_num)
  exact ⟨rfl, ⟨(by norm_num : 2 < 4).trans_eq (c.symm.trans (congrArg card e.symm)), Nat.zero_le _, Nat.succ_pos 2,
    (Nat.le_succ 3).trans_eq (c.symm.trans (congrArg card e.symm)), Epoch.zero_off⟩,
    fun M d i hi h => (Epoch.streamed m M d i hi h).2, fun _ _ => rfl, PhaseKem.pick_reads, fun _ =>
        PhaseKem.pick_reads,
    Phase.low_const _, e.le⟩
/-- The session runs on signed digests, the phase starts and runs on signed posts, a root of keys becomes final with the
flag true, and the challenge is answered exactly if the values give a key, on every draw. Anyone can sign in this world,
so the event alone does not show that the parties acted. -/
theorem small_whole (l : Lb) : play (w := small m Lb H H' True) seeds (opening procOf () none () fun r =>
    .ask (.start r ()) fun _ => batch 1 none () (pts 4) l) (fun b _ σ => (∃ t, (t, true) ∈ σ.2.keys.fixed) ∧
      ∃ a, σ.2.keys.secret = some (some a) ∧ (b = true ↔ (secret (Phase.valsOf a ()).1).isSome)) = 1 :=
  whole_run (small_able m Lb H H' True) (small_moves m) one_in (fun _ _ _ _ => rfl) l
/-- If the row's tail was shown, the start is refused. -/
theorem small_shown : play (w := small m Lb H H' True) seeds (afterShow procOf () () none ())
    (fun b _ _ => b = false) = 1 :=
  shown_refused () (small_able m Lb H H' True) none ()
/-- A party corrupted before its second erasure is read in the phase, and its phase key is shown. -/
theorem small_beside : play (w := small m Lb H H' True) seeds (afterCorrupt procOf () () 1 none ())
    (fun b _ σ => b = true ∧ 1 ∈ σ.2.keys.exposed) = 1 :=
  starts_beside () (small_able m Lb H H' True) none () one_in (fun _ _ _ _ => id) (by change 1 < 3; norm_num)
    Nat.one_pos Nat.one_pos
/-- A party corrupted after it is corrupt in the phase and not read, and its phase key stays hidden. -/
theorem small_erased : play (w := small m Lb H H' True) seeds (afterErase procOf () () 1 none ())
    (fun b _ σ => b = true ∧ 1 ∈ σ.2.keys.corrupt ∧ σ.2.keys.exposed = ∅) = 1 :=
  starts_erased () (small_able m Lb H H' True) none () one_in (fun _ _ _ _ => id) (by change 1 < 3; norm_num)
/-- If signatures under phase keys are not checked, the reduction for a phase key wins with chance 1. Anyone can sign in
the small world with the check too, so this shows that the reduction can win, and no more. -/
theorem small_forged : ∃ π 𝒜, (small m Lb H H' False).key.euf (toEuf seeds π 𝒜) = 1 :=
  ⟨_, _, forged (u := ()) none () (small_able m Lb H H' False) one_in fun _ _ _ => nofun⟩
/-- Control: if G gives the shared key 0, the adversary reads the bit on each draw on which the values give a key. -/
theorem small_reads (l : Lb) (hG : ∀ x y, (m.G x y).1 = 0) : play (w := small m Lb H H' True) seeds
    (opening procOf () none () fun r => .ask (.start r ()) fun _ => rooted 1 none () (pts 4) (unmask (fun _ => 0) l))
    (fun b e σ => ∃ a, σ.2.keys.secret = some (some a) ∧ ((secret (Phase.valsOf a ()).1).isSome → b = e.2.2.1)) = 1 :=
  reads_bit (small_able m Lb H H' True) (small_moves m) one_in (fun _ _ _ _ => rfl) (fun _ _ => (hG ..).symm) l
end Seed.Witness.EpochReal
