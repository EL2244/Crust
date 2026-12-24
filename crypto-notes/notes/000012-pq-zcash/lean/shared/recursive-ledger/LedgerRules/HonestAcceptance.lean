import LedgerRules.PlainRunWords
import LedgerRules.CorrespondenceClass
/-! plain gives no verdicts. kTakes: the design's own ledger, which reads requests, names and the public chain, refuses no honest step. -/
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.Criterion
def kTakes (g : CoreLeakView.Dial) (x : List Ev) : Bool := (CoreLeakView.run g x).ok.all (· != some false)
def okE : Ev → Bool
  | .plan _ _ _ _ _ _ _ _ _ _ _ _ _ c | .join _ _ _ _ c | .press _ _ c | .prove _ _ _ _ _ _ _ c | .agg _ _ _ _ _ c
  | .ask _ _ _ _ _ _ c | .block _ _ _ _ _ true c | .credit _ _ _ c => c | _ => true
theorem ok_len {g} : ∀ l : List Ev, (CoreLeakView.run g l.reverse).ok.length = l.length := fun l => by
    induction l with
    | nil => rfl
    | cons e l ih =>
      obtain ⟨_, _, _, _, q, _⟩ := step_h g (CoreLeakView.run g l.reverse) e
      rw [show CoreLeakView.run g (e :: l).reverse = CoreLeakView.lowerEv g (CoreLeakView.run g l.reverse) e by simp [CoreLeakView.run], q, List.length_cons, ih]; rfl
theorem oks_of {g x} (a : CoreLeakView.agrees g x = true) (t : kTakes g x = true) : ∀ e ∈ x, okE e = true := fun e m => by
  obtain ⟨i, m⟩ := List.getElem?_of_mem m
  have n := ok_len (g := g) x.reverse; rw [List.reverse_reverse, List.length_reverse] at n
  have k := List.getElem?_eq_getElem (l := (CoreLeakView.run g x).ok.reverse) (by rw [List.length_reverse, n]; exact (List.getElem?_eq_some_iff.1 m).1)
  have a := List.all_eq_true.1 a _ (List.mem_of_getElem? (List.getElem?_zip_eq_some (z := (e, _)).2 ⟨m, k⟩))
  have t := List.all_eq_true.1 t _ (List.mem_reverse.1 (List.mem_of_getElem? k))
  generalize (CoreLeakView.run g x).ok.reverse[i]'_ = v at a t
  unfold okE; split <;> first | rfl | (cases of_decide_eq_true a; simpa using t)
/-- with the verdicts back, a plain run is wide -/
theorem wide_of {al x} (p : plain al x = true) (o : ∀ e ∈ x, okE e = true) : wide (fun e => okE e && al e) x = true := by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 p
  refine Bool.and_eq_true_iff.2 ⟨a, List.all_eq_true.2 fun e m => ?_⟩
  have b := List.all_eq_true.1 b e m; have o := o e m
  clear a p m
  cases e with
  | block _ _ _ _ _ h => cases h; exact (Bool.and_eq_true_iff.1 b).2; exact o
  | plan | join | press => cases (show _ = true from o); exact b
  | prove => cases (show _ = true from o); exact (Bool.and_eq_true_iff.1 b).2
  | agg | credit => exact o
  | ask => exact Bool.and_eq_true_iff.2 ⟨o, b⟩
  | _ => exact b
end LedgerRules.Priv.TallyMatch
