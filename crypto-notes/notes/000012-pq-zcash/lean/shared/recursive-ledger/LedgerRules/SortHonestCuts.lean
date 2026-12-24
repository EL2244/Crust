import LedgerRules.SortNodePool
import DevicePrivacy.LedgerRules.EmptyStampOblivious
/-! The byte node refuses empty stamps (em = true). UnseenMerges.RefuseUnsorted.uncut, and so cook, Nodes and Cores, admit the honest cuts that keep a payment
    (read off the requests): the first pack holds a plan that no removed pack may hold, and no removed pack holds an offer. -/
namespace LedgerRules.Sort
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Criterion.UnseenMerges
theorem cook_true (B) : cook true B = fun x => B x && Cut.keeps (x.reverse.map Cut.sgE) := rfl
/-- the class with no cut is inside -/
theorem keeps_of_none : ∀ {l : List Cut.Sg}, (∀ a, .agg .cut a ∉ l) → Cut.keeps l = true
  | [], _ => rfl
  | _ :: _, h => Bool.and_eq_true_iff.2 ⟨by split; exact absurd (.head _) (h _); rfl, keeps_of_none fun a m => h a (.tail _ m)⟩
/-- OblAtO and AdmitAt for the node with parts shown, em on or off -/
theorem open_cut {P two} (d : Dials P two) (R em a C) : let D := node P (hGap P two R) em none   -- OblAtO (all orders) and AdmitAt, written out
    (∀ p q : Play D a C, p.good .fresh (cook em noDisk) = true → p.act = q.act → p.seen 1 = q.seen 1 → OEq p.lt q.lt (p.seen 1) (q.seen 1) →
      p.x = q.x ∧ p.w.view.map (·.wire Term.lt) = q.w.view.map (·.wire Term.lt)) ∧
    ∀ p q : Play D a C, cook em noDisk p.x = true → cook em noDisk q.x = true → RefuseUnsorted.BAt p q := by
  have s := DevicePrivacy.LedgerRules.Criterion.UnseenMerges.RefuseUnsorted.sim (R := R) (em := em) d.ok d.vt d.lag
  rw [DevicePrivacy.LedgerRules.Criterion.UnseenMerges.RefuseUnsorted.designU_eq]
  refine ⟨fun p q g => DevicePrivacy.LedgerRules.Criterion.UnseenMerges.RefuseUnsorted.obl_C s (DevicePrivacy.LedgerRules.Criterion.oblivious_K d.ok d.vt d.lag R) p q (good_and.1 g).1 (good_and.1 g).2, fun p q n n' => ?_⟩
  obtain ⟨n, o⟩ := Bool.and_eq_true_iff.1 n; obtain ⟨n', o'⟩ := Bool.and_eq_true_iff.1 n'
  obtain ⟨u, x⟩ := (s a C).1 p o; obtain ⟨v, y⟩ := (s a C).1 q o'
  exact DevicePrivacy.LedgerRules.Criterion.UnseenMerges.RefuseUnsorted.b_tr x y (DevicePrivacy.LedgerRules.Criterion.admit_K d.vt a C u v (x.ev.1 ▸ n) (y.ev.1 ▸ n'))
end LedgerRules.Sort
#print axioms LedgerRules.Sort.open_cut
#print axioms LedgerRules.Sort.four_node
#print axioms LedgerRules.Sort.passive_rej
#print axioms LedgerRules.Cut.cut_ne
