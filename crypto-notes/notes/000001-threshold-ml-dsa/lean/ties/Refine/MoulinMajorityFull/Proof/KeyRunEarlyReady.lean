import Refine.MoulinMajorityFull.Proof.BatchCheckedSeeds
import Refine.MoulinMajorityFull.Proof.KeyRunEarlyCommitTail
import Refine.MoulinMajorityFull.Proof.KeyRunEarlyLate
import Refine.MoulinMajorityFull.Proof.KeyRunEarlyMade
import Refine.MoulinMajorityFull.Proof.KeyRunEarlyPads
import Refine.MoulinMajorityFull.Proof.KeyRunEarlySid
import Refine.MoulinMajorityFull.Proof.KeyRunLate
import Refine.MoulinMajorityFull.Proof.OnlinePure
open Common _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Classical Shared.Games Moulin.Proof
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def passState (H : Here G) : Here G := { H with l := { H.l with runBelow := .inr 0 } }

theorem key_late_ready (hok : G.Ok) {ρ : ℕ} {j : Party G} {d : Duty G} {roster : key_share.Committee} {x7 : link.Link}
    {H5 H'' : Here G} {y7 : Landing G} {z7 : Bytes} {made : key.Made} {wide : secret.Secret (alloc.vec.Vec I128)}
    {out : Outputs Affine} {r : Broadcast G} {outs : key.Outputs} {pts : dealt.Points} {prog : program.Program} {o : PartyState G}
    (hL7 : LinkIs x7 H'' .committed) (hsh7 : ShortLine x7.line) (hbl7 : link.line.Line.bare x7.line = false)
    (hfr7 : HeadFrame H5 H'' false y7)
    (ht5 : H5.l.task = .keygen ρ) (hs5 : H5.l.party = j) (hn5 : H5.l.n = 22) (htr5 : H5.l.attempts = 0) (hb5 : H5.bare = false)
    (ho5 : H5.own = o) (hk5 : ∀ i ∈ (Task.keygen ρ : MoulinMajority.Task G).partyList.erase j, (H5.keys i).length = 64)
    (hsl5 : (H5.seeds.flatten ++ (H5.l.task.partners H5.l.party).flatMap H5.runs).length ≤ Usize.max)
    (hj : j ∈ (Task.keygen ρ : MoulinMajority.Task G).parties) (htok : (Task.keygen ρ : MoulinMajority.Task G).Ok) (hnp : NewPoints (Task.keygen ρ : MoulinMajority.Task G))
    (hsm : Small (Task.keygen ρ : MoulinMajority.Task G))
    (hmade : MadeIs made (keyKeep (.keygen ρ) j o out r 0 0)) (hA : Key.OutputsAt (.keygen ρ) j o out outs pts prog)
    (hlen7 : wide.val.length = 1301) (hwok7 : WideOk wide.val)
    (hwide7 : ∀ k, (tail22State X.toTables y7 H'' z7).wide k =
      ((movedWideAt wide.val k : Moulin.Fp), (movedWideAt wide.val k : Fq)))
    (hpassed : x7.passed.bv = LinkMath.bitOf true key.CHECKED.val)
    (hkeyRow : (bytes x7.keys.val.val).length = 64 * (allParties (Task.keygen ρ : MoulinMajority.Task G)).length)
    (hrid : SidKept (tail22State X.toTables y7 H'' z7))
    {H0 H1 : Here G} (hK1 : K1Frame H0 H1) (hFr : FrameOf H1 (tail22State X.toTables y7 H'' z7))
    (hr : bytes roster.val = d.committee) (hfits : CommitteeFits d.committee) (hpoint : d.point = G.point j)
    (horigin : d.origin = []) (hgap : Gapless G) (hlaid : Laid G ρ d.committee) :
    KeyLateReady ρ x7 (passState (tail22State X.toTables y7 H'' z7))
      (((Batch.keptOf (.keygen ρ) out r).out (passState (tail22State X.toTables y7 H'' z7)).l.party
          (passState (tail22State X.toTables y7 H'' z7)).own +
        Pi.single .pad (padOver (passState (tail22State X.toTables y7 H'' z7)).l.party
          (passState (tail22State X.toTables y7 H'' z7)).l.task.parties (passState (tail22State X.toTables y7 H'' z7)).own.streams .online)) +
        Pi.single .wideMask (passState (tail22State X.toTables y7 H'' z7)).wide) made wide ∧
    StoreFacts d roster x7 (passState (tail22State X.toTables y7 H'' z7)) := by
  have eT : (passState (tail22State X.toTables y7 H'' z7)).l.task = .keygen ρ := hfr7.t.trans ht5
  have eS : (passState (tail22State X.toTables y7 H'' z7)).l.party = j := hfr7.party.trans hs5
  have eN : (passState (tail22State X.toTables y7 H'' z7)).l.n = 23 := by
    show H''.l.n = 23; rw [hfr7.next, hfr7.n, hn5]
  have eB : (passState (tail22State X.toTables y7 H'' z7)).bare = false := hfr7.bare.trans hb5
  have eK : (passState (tail22State X.toTables y7 H'' z7)).keys = H5.keys := hfr7.keys
  have eO : (passState (tail22State X.toTables y7 H'' z7)).own = o := by
    rw [← ho5]
    show Here.own H'' = Here.own H5
    simp only [Here.own, hfr7.named, hfr7.received, hfr7.dither]
  have eKeep : ((Batch.keptOf (.keygen ρ) out r).out (passState (tail22State X.toTables y7 H'' z7)).l.party
      (passState (tail22State X.toTables y7 H'' z7)).own +
      Pi.single .pad (padOver (passState (tail22State X.toTables y7 H'' z7)).l.party
        (passState (tail22State X.toTables y7 H'' z7)).l.task.parties (passState (tail22State X.toTables y7 H'' z7)).own.streams .online)) +
      Pi.single .wideMask (passState (tail22State X.toTables y7 H'' z7)).wide =
      keyKeep (.keygen ρ) j o out r (padOver j (Task.keygen ρ : MoulinMajority.Task G).parties o.streams .online)
        (tail22State X.toTables y7 H'' z7).wide := by
    rw [eS, eO, eT]; rfl
  obtain ⟨hkp, hkw⟩ := keep_pad_wide (t := (Task.keygen ρ : MoulinMajority.Task G)) (i := j) (o := o) r
    (padOver j (Task.keygen ρ : MoulinMajority.Task G).parties o.streams .online) (tail22State X.toTables y7 H'' z7).wide hA
  have hLp : LinkIs x7 (passState (tail22State X.toTables y7 H'' z7)) .committed :=
    ⟨hL7.group, hL7.place, hL7.keys, hL7.sid, hL7.digest, hL7.round, hL7.runs, hL7.erased, hL7.early, hL7.seeds, hL7.mode,
      fun h => absurd h (by decide)⟩
  have hjr : G.committee j = ρ := by simpa [Task.parties, Setup.members] using hj
  obtain ⟨hpadP, hpadQ⟩ := key_pads_of_k1 hok hK1 (Hp := passState (tail22State X.toTables y7 H'' z7)) hFr hLp
    (by rw [eB]; simp) (by rw [eN]; omega) (by rw [eT]; exact htok) (by rw [eT]; exact hnp) (by rw [eT]; exact hsm)
    (by rw [eT, eS]; exact hj)
  rw [eS, eT, eO] at hpadP hpadQ
  rw [eKeep]
  refine ⟨⟨⟨hLp, by rw [eN]; omega, eB, hsh7⟩, hpassed, hbl7, by rw [eT]; exact hkeyRow,
    ⟨eT, eN, hfr7.attempts.trans htr5, eB, by rw [eT, eS]; exact hj, ?_, by rw [eT]; exact htok, by rw [eT]; exact hnp,
      by rw [eT]; exact hsm, ?_⟩,
    madeIs_keyKeep hmade, keep_om_cut r _ _ hA, hrid.2.2, hlen7, hwok7, fun k _ => by rw [hkw]; exact hwide7 k,
    by rw [hkp]; exact hpadP, by rw [hkp]; exact hpadQ,
    key_weightP hok hLp (by rw [eT]; exact htok) (by rw [eT]; exact hnp) (by rw [eT]; exact hsm),
    key_weightQ hok hLp (by rw [eT]; exact htok) (by rw [eT]; exact hnp) (by rw [eT]; exact hsm)⟩,
    ⟨hr, hfits, by rw [eS]; exact hpoint, horigin, hgap, ?_⟩⟩
  · intro i hi hne
    rw [eK]
    rw [eT] at hi
    rw [eS] at hne
    exact hk5 i ((olds_nodup _).mem_erase_iff.2 ⟨hne, hi⟩)
  · have e1 : (passState (tail22State X.toTables y7 H'' z7)).seeds = H5.seeds := hfr7.seeds
    have e2 : (passState (tail22State X.toTables y7 H'' z7)).runs = H5.runs := hfr7.runs
    rw [e1, e2, eT, eS]
    rw [ht5, hs5] at hsl5
    exact hsl5
  · rw [eS, hjr]
    have e := congrArg (fun l => l.getD 1 0) hlaid.1
    have e2 : (d.committee.take 3).getD 1 0 = d.committee.getD 1 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_take]
    have h1 : d.committee.getD 1 0 = Fin.ofNat 256 (G.members ρ).card := by rw [← e2]; exact e.trans (by simp)
    have hc := card_on_le hok ρ
    unfold committeeSize
    rw [h1]
    simp [Fin.ofNat, Nat.mod_eq_of_lt (show (G.members ρ).card < 256 by omega)]

end Refine.MoulinMajorityFull
