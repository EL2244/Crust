import Refine.MoulinMajorityFull.Proof.PartyPackedSound
import Refine.MoulinMajorityFull.Proof.PartySoundStartJoin
import Refine.MoulinMajorityFull.Proof.PartySoundStartKey
import Refine.MoulinMajorityFull.Proof.PartySoundStartReshare
open Refine.MoulinMajorityFull.SoundReady MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Classical

theorem partyQParts_sound (_hw : System.Platform.numBits = 64) (E : Tables → MoulinMajority.Rust.Ext)
    (_hE : ∀ g, (E g).toTables = g) (_laws : ∀ g, ring.HeldLaws (E g)) : (qParts E).Sound where
  carried := fun _ X _ _ _ hf hk hl hG hw' hseats hok hsm => SoundCarried.carried_iff (X := E X) hG hw' hf hk hl hseats hok hsm
  carriedPacked := fun _ X _ _ _ _ _ hf hk hp hl hG hw' hseats hk0 hok =>
    SoundCarried.carriedPacked_iff (X := E X) hG hw' hf hk hp hl hseats hk0 hok
  starts := by
    intro G X s box tk new place need dd ws j parts t keys hG hgap hkem hct henc hT hK htk hadm hts hok hpl hws hapart hrecs
      hmine h3 h4 h5
    show StartMeets (qParts E) X (Parts.run (E X) (dutyOf dd place need)) (needDuty t tk j need) t j parts
    by_cases hpk : packedTask dd = true
    · rw [if_pos hpk] at hadm
      have hY := _hE X
      have hL := _laws X
      have hops : (qParts E).ops X = Parts.ops (E X) := rfl
      have hready : ∀ {G' : Setup} (rb : batch.Ready) (H : Here G') keep (dL : Duty G') pool,
          (qParts E).readyIs X rb H keep dL pool = SoundReady.ReadyIs rb H keep pool := fun _ _ _ _ _ => rfl
      generalize E X = Y at hY hL hadm hops ⊢
      subst hY
      obtain ⟨-, nm, r, b, -, -, rfl, -⟩ := admitPacked_iff.1 hadm
      exact SoundStarts.starts_packed (q := { s.party with host := s.party.host.enter box }) _hw Y (qParts E) hops hready
        hG hL htk hpk hadm hts hok hpl hws hrecs fun e he h1 h2 => h3 r b (.inl rfl) e he h1 h2
    rw [if_neg hpk] at hadm
    have hY := _hE X
    have hL := _laws X
    have hops : (qParts E).ops X = Parts.ops (E X) := rfl
    have hready : ∀ {G' : Setup} (rb : batch.Ready) (H : Here G') keep (dL : Duty G') pool,
        (qParts E).readyIs X rb H keep dL pool = SoundReady.ReadyIs rb H keep pool := fun _ _ _ _ _ => rfl
    generalize E X = Y at hY hL hadm hops ⊢
    subst hY
    cases need with
    | key roster =>
      exact SoundStarts.starts_key (q := { s.party with host := s.party.host.enter box }) _hw Y (qParts E) hG hT.1 htk hadm
        hts hpl hws hapart hrecs hmine hkem hct henc hok hgap hL
    | batch r b =>
      exact SoundStarts.starts_batch (q := { s.party with host := s.party.host.enter box }) _hw Y (qParts E) hops hready hG hL
        htk hadm hts hok hpl hws hrecs fun e he h1 h2 => h3 r b (.inl rfl) e he h1 h2
    | reshare r b nr =>
      exact SoundStarts.starts_reshare (q := { s.party with host := s.party.host.enter box }) _hw Y (qParts E) hG hgap hkem hct
        henc hT.2 htk hadm hts hok hpl hws hapart hrecs (fun e he h1 h2 => h3 r b (.inr ⟨nr, rfl⟩) e he h1 h2) (h4 r b nr rfl)
    | join jq =>
      exact SoundStarts.starts_join (q := { s.party with host := s.party.host.enter box }) _hw Y (qParts E) hG hgap hkem hct
        henc hT.2 htk hadm hts hok hpl hws hapart hrecs (h5 jq rfl)
  phases := fun _ X _ _ _ _ _ _ _ _ _ _ hw hr ht hdec hcnt => phases_at hw E _hE X hr ht hdec hcnt
  onlineKeeps := fun _ X _ _ _ _ _ _ _ _ _ hr ht => onlineKeeps_of (E X) hr ht
end Refine.MoulinMajorityFull
