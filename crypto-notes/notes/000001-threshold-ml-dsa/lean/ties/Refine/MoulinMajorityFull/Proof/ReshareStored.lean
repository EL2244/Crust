import Refine.MoulinMajorityFull.Proof.ReshareFields
import Refine.MoulinMajorityFull.Proof.ReshareRounds
import Refine.MoulinMajorityFull.Proof.ReshareTrade
open MoulinMajority
open moulin_majority_full.resharing
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem reshare_round6 (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) :
    (Task.reshare S key ρ : MoulinMajority.Task G).rounds.getD 6 [] =
      [.echo "stored" (Task.reshare S key ρ : MoulinMajority.Task G).receiverList (Task.reshare S key ρ : MoulinMajority.Task G).receiverList] := by
  simp [Task.rounds]

omit X in
theorem stored_from_spec : stored ⦃ v => ∃ c, v.val = [c] ∧ c.from = .New ⦄ := by
  unfold stored rounds.between
  step*

theorem stored_reshare (hok : G.Ok) {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} {i : Party G} {keep : OutputShares} {x : link.Link}
    {H : Here G} (hx : LinkRel .committed x H) (hA : ReshareAt H S key ρ i 6) (hi : i ∈ (Task.reshare S key ρ : MoulinMajority.Task G).receivers)
    {v : alloc.vec.Vec wire.Field} (hv : stored = ok v) :
    LandsLate (partyRole X.K) keep (·.line) X.toTables
      (link.Link.Insts.Moulin_majority_fullPrepRunning.carry x v (vecOne (alloc.vec.Vec.new U8)))
      ({ echo := (Task.reshare S key ρ : MoulinMajority.Task G).receivers } : Outgoing G OutputShares) H x.line
      fun ld x' r l H' => LinkRel .committed x' H' ∧ x'.passed = x.passed ∧ x'.keys = x.keys ∧ H'.report = H.report ∧
        ReshareAt H' S key ρ i 7 ∧
        ∃ y H'', SendOut v ld H'' y ∧ HeadFrame H H'' false y ∧ r = y.r ∧ l = y.lst := by
  have ht : H.l.task = .reshare S key ρ := hA.task
  have hme : H.l.party = i := hA.me
  have hok' : (Task.reshare S key ρ : MoulinMajority.Task G).Ok := ht ▸ hA.ok
  have hnew : (Task.reshare S key ρ : MoulinMajority.Task G).receivers ≠ ∅ := fun h => hok'.2.2.2.2.2.ne_empty h
  have hs := reshare_stored_spec (G := G)
  rw [hv] at hs
  obtain ⟨c, hvc, hc⟩ := (spec_ok _).1 hs
  have hs2 := stored_from_spec
  rw [hv] at hs2
  obtain ⟨c2, hvc2, hfr⟩ := (spec_ok _).1 hs2
  rw [hvc] at hvc2
  cases hvc2
  have hfl : H.l.task.rounds.getD H.l.n [] = [.echo "stored" H.l.task.receiverList H.l.task.receiverList] := by
    rw [ht, hA.count]; exact reshare_round6 S key ρ
  have htt : H.l.task.attempts = 0 := by rw [ht]; rfl
  have hall : allParties H.l.task = H.l.task.partyList ++ H.l.task.receiverList := rfl
  have hin : H.l.party ∈ H.l.task.receiverList := by rw [hme, ht]; exact (Finset.mem_sort _).2 hi
  have hflight : LinkRoundK .committed v (vecOne (alloc.vec.Vec.new U8)) H
      (({ echo := (Task.reshare S key ρ : MoulinMajority.Task G).receivers } : Outgoing G OutputShares).body keep) (Task.reshare S key ρ : MoulinMajority.Task G).receivers false
      false .other := by
    rw [← ht]
    have htf := tradeFits_echo hA.attempts htt "stored" H.l.task.receiverList H.l.task.receiverList [] hfl hvc (.inr (.inr hfr))
      (Finset.sort_nodup _ _) (le_trans (by rw [hall]; simp) (allParties_length_le hok hA.ok)) (by decide) (by decide)
      hA.seeds hA.runs hA.part (fun j hj hne => hA.keys j (by rw [hall]; exact List.mem_append_right _ hj) hne)
      (by rw [hA.count]; omega)
    exact echoRound_gen hok hA.ok hA.np hA.small hA.attempts htt (by rw [hA.count]; omega) "stored" H.l.task.receiverList H.l.task.receiverList []
      (by decide) hfl hvc (fun kept => hc H.l.task H.l.n kept (by rw [ht]; exact hnew)) (by decide) hin
      (Finset.sort_nodup _ _) (le_trans (by rw [hall]; simp) (allParties_length_le hok hA.ok))
      (fun j hj _ => (Finset.mem_sort _).1 hj)
      (fun _ j hj hne => hA.keys j (by rw [hall]; exact List.mem_append_right _ hj) hne)
      (fun h => by simp at h) (fun _ => by funext k; simp only [cut]; split_ifs <;> rfl) (fun _ => by simp [MoulinMajority.pack, Rust.bytes, alloc.vec.Vec.new]) htf
  exact landsLate_reshare hok hx hA (by norm_num) _ hflight

end Refine.MoulinMajorityFull
