import LedgerRules.DesignEndTheorems
import LedgerRules.CoreLeakDrop
/-! Extract for the proof device, the refusing recursive design and the node. -/
namespace LedgerRules.Law
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Criterion.UnseenMerges LedgerRules.Priv LedgerRules.Sort LedgerRules.Priv.TallyMatch
variable {P : Par} {two : Bool} (d : Dials P two) (em R mde accts roles)
include d
/-- wherever the device has LawAt and the leak has Drop -/
theorem extract_node {B L} (h : LawAt (design P two R) mde B L accts roles) (k : Drop B L roles) :
    ExtractAt (design P two R) mde B L accts roles ∧ Both P two em R roles (ExtractAt · mde · L accts roles) B :=
  have an := @Bool.and_eq_true_iff; have r := law_rej d R em mde h
  ⟨extract_of h.1 k, extract_of r.1.1 (k.sub fun _ b => (an.1 b).1), extract_of r.2.1 (k.sub fun _ b => (an.1 (an.1 b).1).1)⟩
/-- at the allowed leakage: honest runs of Sort.exact_K without jobs, shown change, or a seed shown after a send -/
theorem extract_base [Lives P two R] (dc) : let g := dialOf P two R; let B x := inPool g x && corBase g dc x && plain0 g dc x && AllowedLeakage.rounded dc x && RepeatShowDrop.still RepeatShowDrop.onD dc x.reverse
    ExtractAt (design P two R) mde B (leakBaseD dc) accts roles ∧ Both P two em R roles (ExtractAt · mde · (leakBaseD dc) accts roles) B := by
  intro g B
  have h := (exact_K d R mde dc (B := B) fun x h => by simp only [B, Bool.and_eq_true] at h; exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩).1
  exact extract_node d em R mde accts roles ⟨h.1.1 _ _, h.1.2 _ _⟩ ((RepeatShowDrop.drop_0 dc roles).sub fun _ b => (Bool.and_eq_true_iff.1 b).2)
/-- at the design's leak: honest runs without shown change or a seed shown after a send -/
theorem extract_K [Lives P two R] : let g := dialOf P two R; let B x := inPool g x && OwnLeakDrop.still g x.reverse
    ExtractAt (design P two R) mde B (leakK g) accts roles ∧ Both P two em R roles (ExtractAt · mde · (leakK g) accts roles) B := by
  intro g B
  have h := (((twins_Q R d.ok d.vt d.lag d.win mde).sub (B := B) fun _ h => (Bool.and_eq_true_iff.1 h).1).three (dial_ok d.ok d.vt R) ⟨rfl, rfl, fun _ => rfl⟩ {}).1
  exact extract_node d em R mde accts roles ⟨h.1.1 _ _, h.1.2 _ _⟩ ((OwnLeakDrop.drop_K g roles).sub fun _ b => (Bool.and_eq_true_iff.1 b).2)
end LedgerRules.Law
#print axioms LedgerRules.Law.extract_K
#print axioms LedgerRules.Law.extract_base
