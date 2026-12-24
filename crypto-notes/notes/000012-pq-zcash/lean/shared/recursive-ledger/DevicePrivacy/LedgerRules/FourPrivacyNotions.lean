import DevicePrivacy.LedgerRules.PrivacyStaticHalf
import DevicePrivacy.LedgerRules.PlainRunForms
import DevicePrivacy.LedgerRules.PrivacyDistinctNames
import DevicePrivacy.LedgerRules.PublicCorrespondence
import DevicePrivacy.LedgerRules.PrivacyOrderOblivious
import DevicePrivacy.LedgerRules.AdmissibilityClause
import DevicePrivacy.LedgerRules.PrivacyUniqueFrame
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! The recursive design with own = false meets the four privacy notions on the machine, hostile moves included; so it does on the wide class. -/
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits
variable {P : Par} {two : Bool} (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (ow : P.own = false) (R : Nat)
include hP hv hl ow
theorem parts_K : Parts P two R where
  one _ _ _ g r := let ⟨F, S, M⟩ := forms_K hP ow g; ⟨F, table_design (Bool.and_eq_true_iff.1 g).2 r hP (by rw [hv]; rfl) hl F S M⟩
  pub _ _ p q g g' := pub_K hP.on hv p q (plain_disk (Bool.and_eq_true_iff.1 g).2) (plain_disk (Bool.and_eq_true_iff.1 g').2)
variable {accts : List Acct} {C : List Role} {B : List Ev → Bool}
theorem unique_wide (m : ∀ x, B x = true → inPlain x = true ∧ rigid C x.reverse = true) : UniqueAt (designQ P two R) .fresh B accts C := fun p r g _ =>
  RigidEntries.unique_K hP hv hl ow p r (wide_good m g).1 (wide_good m g).2
theorem law_wide {L : Leak} (m : ∀ x, B x = true → inPlain x = true ∧ rigid C x.reverse = true) (e : ∀ x, B x = true → L C x = shapeM C x) :
    PrivAt (designQ P two R) .fresh B L accts C ∧ CountAt (designQ P two R) .fresh B L accts C :=
  have h := privAt_of (rerun_K hP hv hl R).at (admit_K hv) ((static_wide (parts_K hP hv hl ow R) m).congr e) fun x h => plain_disk (m x h).1
  ⟨h, (unique_wide hP hv hl ow R m).count (privX_of (rerun_K hP hv hl R).at ((static_wide (parts_K hP hv hl ow R) m).congr e) fun x h => plain_disk (m x h).1)⟩
/-- Wide runs: merges, lifts and cuts of packs that the coalition has seen, forks, anchors at any depth, hostile moves -/
theorem wide_K (m : ∀ x, B x = true → inPlain x = true ∧ rigid C x.reverse = true) :
    PrivAt (designQ P two R) .fresh B shapeM accts C ∧ CountAt (designQ P two R) .fresh B shapeM accts C := law_wide hP hv hl ow R m fun _ _ => rfl
/-- without strangers: the fixed shape, every coalition (forks and deep anchors stay in) -/
theorem count_K (m : ∀ x, B x = true → inPlain x = true ∧ noAgg x = true ∧ lone x = true) : PrivOn (designQ P two R) .fresh B shape ∧ Count (designQ P two R) .fresh B shape :=
  have h := fun a C => law_wide hP hv hl ow R (accts := a) (C := C) (L := shape) (fun x b => ⟨(m x b).1, noAgg_rigid (m x b).1 (m x b).2.1 (m x b).2.2⟩) fun x b => shape_eq C x (m x b).2.1
  ⟨fun a C => (h a C).1, fun a C => (h a C).2⟩
end DevicePrivacy.LedgerRules.Criterion
#print axioms LedgerRules.Criterion.wide_K
#print axioms LedgerRules.Criterion.count_K
