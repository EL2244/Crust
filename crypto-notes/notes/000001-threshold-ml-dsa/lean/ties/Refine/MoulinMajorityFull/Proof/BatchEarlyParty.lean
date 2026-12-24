import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyB3Law
import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyB4Law
import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyDealField
open Refine.MoulinMajorityFull.Batch.Party
open moulin_majority_full.link.Link.Insts
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

variable {H0 : Here G} (cls : params.Params) (hS : Start H0)
include hS

omit hS in
theorem party_hashes : ∀ x s, At H0 2 x s → ∃ o1 v3,
    Moulin_majority_fullBatchPreparing.openOpenerInst.prepRunningInst.link x = ok o1 ∧ batch.key_hashes_of o1 = ok v3 := by
  rintro x s ⟨⟨⟨hL, hn0, -, -⟩, ht, hi, -, hfit, -, -, hr64, -, -, -⟩, -, -, -, -⟩
  have hr : ∀ j ∈ s.l.task.partners s.l.party, (s.runs j).length = 64 := by rw [ht, hi]; exact hr64
  obtain ⟨v, e, -⟩ := spec_imp_exists (link.Link.key_hashes_spec (ht ▸ hfit) hL (by decide) hn0 hr)
  exact ⟨some x, v, rfl, by simpa [batch.key_hashes_of] using e⟩

theorem party_deal : DealLaw Moulin_majority_fullPrepRunning (·.line) (partyRole X.K) (At H0) H0.l.task H0.l.party H0.own none true
    nuOf := by
  exact party_deal_law hS

theorem party_shows : ShowLaw Moulin_majority_fullPrepRunning (·.line) (partyRole X.K) (At H0) H0.l.task H0.l.party true wordOf
    DyAt rOf := by
  exact party_shows_law hS

theorem partyEarlyLaws (hcls : ClassReads cls (G.params H0.l.task.committee)) :
    EarlyLaws Moulin_majority_fullBatchPreparing (·.line) (partyRole X.K) (MRel .shows H0.bare H0.l.task H0.l.party)
      (At H0) (Mid H0) H0.l.task H0.l.party H0.own cls none none true Party.sidOf nuOf DyAt rOf wordOf :=
  { rel := fun _ _ _ h => h.1
    relMid := fun _ _ _ h => h.1
    own := fun _ _ h => h.2.2.2.2.1 le_rfl
    ownPlain := fun h => absurd h (by decide)
    hashes := party_hashes
    fieldOf := party_fieldOf_law cls hcls hS
    entriesOf := party_entriesOf' cls hcls hS.k0
    deal := party_deal hS
    beside3 := party_b3_law hS cls hcls
    beside4 := party_b4_law hS cls hcls
    audit4 := party_audit4 H0 cls
    shows := party_shows hS
    quorum3 := fun x s h => ⟨x.quorum, rfl, h.2.1.t ▸ h.1.1.1.group⟩ }

end Refine.MoulinMajorityFull.Batch
