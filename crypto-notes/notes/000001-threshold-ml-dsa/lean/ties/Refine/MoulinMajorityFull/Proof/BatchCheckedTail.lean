import Refine.MoulinMajorityFull.Proof.BatchBareRounder
import Refine.MoulinMajorityFull.Proof.BatchCheckedFirst
import Refine.MoulinMajorityFull.Proof.BatchCheckedSeeds
import Refine.MoulinMajorityFull.Proof.BatchNew
import Refine.MoulinMajorityFull.Proof.CoordinatorLocal
import Refine.MoulinMajorityFull.Proof.DealTakeFinal
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.KeyOpenAt
import Refine.MoulinMajorityFull.Proof.KeyRunBase
import Refine.MoulinMajorityFull.Proof.KeyStaged
import Refine.MoulinMajorityFull.Proof.MovedEntry
import Refine.MoulinMajorityFull.Proof.OpenFit
import Refine.MoulinMajorityFull.Proof.OpenSpecEntry
import Refine.MoulinMajorityFull.Proof.PackedDealForm
import Refine.MoulinMajorityFull.Proof.QuorumOf
import Refine.MoulinMajorityFull.Proof.WireReaders
import Refine.MoulinMajorityFull.Proof.WireRounds
import MoulinMajority.Proof.PostPlan
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : Rust.Ext] {G : Setup}

theorem arcOf_congr {H H' : Here G} (ek : H'.keys = H.keys) (eu : H'.runs = H.runs)
    (er : H'.l.sid = H.l.sid) (et : H'.l.task = H.l.task) (es : H'.l.party = H.l.party) : arcOf H' = arcOf H := by
  funext o i j
  unfold arcOf arcOne Link.streamId
  rw [ek, eu, er, et, es]

omit X in
theorem reply_lateMid (K : Here G) (r : Broadcast G) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ K.past.length) :
    (lateMid r K).reply j = K.reply j := by
  unfold lateMid Here.reply
  simp only [List.reverse_cons]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]

structure CheckedFrame (H H6 : Here G) (x6 : link.Link) : Prop where
  (t : H6.l.task = H.l.task) (party : H6.l.party = H.l.party) (n : H6.l.n = 16) (attempts : H6.l.attempts = 0) (start : H6.l.start = 0)
  (bare : H6.bare = false) (keys : H6.keys = H.keys) (seeds : H6.seeds = H.seeds)
  (runs64 : ∀ j ∈ H6.l.task.partners H6.l.party, (H6.runs j).length = 64)
  (showLen : (H6.seeds.flatten ++ (H6.l.task.partners H6.l.party).flatMap H6.runs).length ≤ Usize.max)
  (short : ShortLine x6.line) (past : 4 ≤ H6.past.length)

theorem showArcs_tailOf (hG : G.Ok) (H' : Here G) (y : Landing G) (f : ℕ) (hf : f < 32) : ShowArcs (tailOf H' y []) f := by
  refine showArcs_of_named hG _ f hf fun j hj => ?_
  have hj' : j ∈ ((tailOf H' y []).l.task.partyList ++ (tailOf H' y []).l.task.receiverList).erase (tailOf H' y []).l.party := by
    have hnd := dealers_nodup (tailOf H' y []).l.task
    have hne : j ≠ (tailOf H' y []).l.party := fun e => by subst e; exact (hnd.not_mem_erase) hj
    have hjd : j ∈ (tailOf H' y []).l.task.dealers := List.mem_of_mem_erase hj
    refine (List.mem_erase_of_ne hne).2 (List.mem_append_left _ ?_)
    exact (Finset.mem_sort _).2 (dealers_subset (tailOf H' y []).l.task (List.mem_toFinset.2 hjd))
  have ea : arcOf (tailOf H' y []) = arcOf ({ H' with keys := keyedKeys H' y.x [], runs := keyedRuns H' (keyedKeys H' y.x []) } : Here G) :=
    arcOf_congr rfl rfl rfl rfl rfl
  rw [ea]
  simp only [tailOf] at hj' ⊢
  rw [lookup_map_self, if_pos hj']

theorem named_tailOf (H' : Here G) (y : Landing G) :
    ∀ j ∈ ((tailOf H' y []).l.task.partyList ++ (tailOf H' y []).l.task.receiverList).erase (tailOf H' y []).l.party,
      (tailOf H' y []).streams j = some (arcOf (tailOf H' y []) j (tailOf H' y []).l.party j,
        arcOf (tailOf H' y []) j j (tailOf H' y []).l.party) := by
  intro j hj'
  have ea : arcOf (tailOf H' y []) = arcOf ({ H' with keys := keyedKeys H' y.x [], runs := keyedRuns H' (keyedKeys H' y.x []) } : Here G) :=
    arcOf_congr rfl rfl rfl rfl rfl
  rw [ea]
  simp only [tailOf] at hj' ⊢
  rw [lookup_map_self, if_pos hj']

omit [Rust.Ext] in
theorem dealKeys_of_named {X : Rust.Ext} {H : Here G} (ht : H.l.task.Ok)
    (named : ∀ j ∈ (H.l.task.partyList ++ H.l.task.receiverList).erase H.l.party, H.streams j = some (arcOf H j H.l.party j, arcOf H j j H.l.party))
    (b : Bool) : DealKeys H b := by
  intro j m u hu n
  have hne : j ≠ H.l.party := ne_of_partner ht m
  have one (a c : Party G) (h : Bool) (w : String) (hw : (u = .point b ∧ w = "point") ∨ (u = .deal b ∧ w = "deal")) :
      arcOne H j a c u h = drawnOf h (X.gOf w (H.runs j :: le 2 (H.l.task.number a) :: le 2 (H.l.task.number c) :: dealMore b h)) := by
    have hin : (H.l.streamId a c u h).input = some (w, [le 2 (H.l.task.number a), le 2 (H.l.task.number c),
        text (if b then "kept" else "plain"), le 8 (modulus h)]) := by
      rw [Link.streamId, ← le_two_mod (H.l.task.number a), ← le_two_mod (H.l.task.number c)]
      rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hnl : u ≠ .online := by rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> nofun
    rw [arcOne, if_neg hnl, if_pos m, hin]; rfl
  have e : H.own.streams j = (arcOf H j H.l.party j, arcOf H j j H.l.party) := by simp [Here.own, named j (other_of_partner m)]
  have hw : (u = .point b ∧ (if u = .point b then "point" else "deal") = "point") ∨
      (u = .deal b ∧ (if u = .point b then "point" else "deal") = "deal") := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact .inl ⟨rfl, by simp⟩
    · exact .inr ⟨rfl, by simp⟩
  simp only
  rw [e]
  refine ⟨?_, ?_⟩
  · simp only [arcOf, one _ _ _ _ hw, runStream]; rfl
  · simp only [arcOf, one _ _ _ _ hw, runStream, if_neg hne]; rfl

theorem rounderStart_tailOf (hG : G.Ok) (H' : Here G) (y : Landing G) (hA : ArcsGood (tailOf H' y []))
    (hr : (tailOf H' y []).l.party ∈ (tailOf H' y []).l.task.rounders) (hK : (tailOf H' y []).l.task.attempts ≤ 32)
    (hseed : Audit.Seeded (tailOf H' y [])) (htOk : (tailOf H' y []).l.task.Ok)
    (hruns : ∀ j ∈ (tailOf H' y []).l.task.partners (tailOf H' y []).l.party, ((tailOf H' y []).runs j).length = 64) :
    RounderStart (tailOf H' y []) :=
  rounder_start hA hr hK hseed (fun _ m => List.mem_toFinset.1 (rounders_subset hG htOk m)) hruns (named_tailOf H' y)

end Refine.MoulinMajorityFull.Batch
