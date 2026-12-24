import LedgerRules.SortRefusingCore
import LedgerRules.HonestWideRuns
/-! The four notions. On taken alone the design loses them (it refuses a payment without ground that the tally takes);
    they hold on the runs in which the design takes every honest step (okAll), at one stamp an honest block. -/
namespace LedgerRules.Sort
open LedgerRules.ChainCircuits LedgerRules.Criterion
def Four (D : Design) (a : List Ev → Bool) : Prop := LInd D a ∧ NotePriv D a ∧ NotePrivOOB D a ∧ SpendUnlink D a
theorem keeps_of : ∀ {l : List Ev}, noAgg l = true → Cut.keeps (l.map Cut.sgE) = true
  | [], _ => rfl
  | e :: l, h => by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
    rw [List.map_cons]; unfold Cut.keeps; rw [keeps_of b]
    cases e <;> first | rfl | (cases a; done) | (simp only [Cut.sgE]; split <;> first | rfl | (rename_i q; split at q <;> cases q))
theorem cook_no {em} {B : List Ev → Bool} (n : ∀ x, B x = true → noAgg x = true) : cook em B = B := funext fun x => by
  cases z : B x; simp only [cook, z, Bool.false_and]
  simp only [cook, z, UnseenMerges.RefuseUnsorted.uncut, keeps_of (l := x.reverse) (List.all_reverse.trans (n x z)), Bool.or_true, Bool.and_self]
theorem notions {P two} (d : Dials P two) (R em) (ow : P.own = false) (adm : List Ev → Bool) : let a x := adm x && lone x && okAll x
    Four (designS P two R) a ∧ Four (designV P two R em) a := by
  intro a
  have f : ∀ B : List Ev → Bool, (∀ x, B x = true → okAll x = true → plain allowAll x = true) →
      PrivOn (designS P two R) .fresh (fun x => a x && B x) shape ∧ PrivOn (designV P two R em) .fresh (fun x => a x && B x) shape := fun B m => by
    have w : ∀ x, (a x && B x) = true → inPlain x = true ∧ noAgg x = true ∧ lone x = true := fun x h => by
      simp only [a, Bool.and_eq_true] at h; exact ⟨(plain_wide (m x h.2 h.1.2) h.1.2).1, (plain_wide (m x h.2 h.1.2) h.1.2).2, h.1.1.2⟩
    have h := count_K d.ok d.vt d.lag ow R w
    have e : cook em (fun x => a x && B x) = fun x => a x && B x := cook_no fun x z => (w x z).2.1
    exact ⟨fun c C => (law_at d R .fresh ⟨h.1 c C, h.2 c C⟩).1, fun c C => e ▸ (law_rej d R em .fresh ⟨h.1 c C, h.2 c C⟩).1.1⟩
  have f1 := f inLInd fun _ h _ => plain_mono (fun _ _ => hostile_all) h; have f2 := f inNotePriv fun _ h _ => plain_mono (f := fun _ => false) (fun _ _ => nofun) h
  have f3 := f inNoteOOB fun _ h _ => oob_plain h; have f4 := f inUnlink fun _ => unlink_plain
  exact ⟨⟨f1.1, f2.1, f3.1, f4.1⟩, f1.2, f2.2, f3.2, f4.2⟩
/-- on taken itself, no verdict of the core asked: honest runs that fit the design (fits: ground, window, room; no hostile move or read) -/
theorem notions_fit {P two} (d : Dials P two) (R em) [Lives P two R] (ow : P.own = false) (dc) (al : Ev → Bool) (m : ∀ e, al e = true → allowAll e = true) :
    let B x := (taken dc x && Priv.TallyMatch.fits (dialOf P two R) dc x && lone x) && plain al x
    (PrivOn (designS P two R) .fresh B shape ∧ Count (designS P two R) .fresh B shape) ∧ PrivOn (designV P two R em) .fresh B shape ∧ Count (designV P two R em) .fresh B shape := by
  intro B
  have h := fit_K d.ok d.vt d.lag d.win ow R (B := B) fun x b => by
    simp only [B, Bool.and_eq_true] at b; exact ⟨plain_mono (fun e _ => m e) b.2, b.1.1.1, b.1.1.2, b.1.2⟩
  have e : cook em B = B := cook_no fun x b => List.all_eq_true.2 fun e u => by
    have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 (plain_mono (fun e _ => m e) (Bool.and_eq_true_iff.1 b).2)).2 e u
    cases e <;> first | rfl | cases this
  exact ⟨⟨fun c C => (law_at d R .fresh ⟨h.1 c C, h.2 c C⟩).1, fun c C => (law_at d R .fresh ⟨h.1 c C, h.2 c C⟩).2⟩,
    fun c C => e ▸ (law_rej d R em .fresh ⟨h.1 c C, h.2 c C⟩).1.1, fun c C => e ▸ (law_rej d R em .fresh ⟨h.1 c C, h.2 c C⟩).1.2⟩
end LedgerRules.Sort
#print axioms LedgerRules.Sort.notions
#print axioms LedgerRules.Sort.notions_fit
