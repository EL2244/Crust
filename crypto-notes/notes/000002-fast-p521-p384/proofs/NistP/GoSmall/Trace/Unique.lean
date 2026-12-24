import NistP.GoSmall.Check.SsaRun
/-! # A run that is followed to the end has one tree -/
namespace NistP.GoSmall.Trace

/-- STATUS: a run that is read to the end has one tree, so the tree of which a statement says how it treats secrets is the tree whose result it names. -/
theorem Ssa.Follows.unique {P s t t'} (h : Follows P none s t) (h' : Follows P none s t') : t = t' := by
  generalize hd : none = d at h
  generalize hd' : none = d' at h'
  induction h generalizing d' t' with
  | go e _ ih => cases h' with
    | go e' k => cases e.symm.trans e'; exact ih hd _ hd' k
    | ask e' | ret e' | more e' => cases e.symm.trans e'
    | cut => cases hd'
  | @ask d _ _ _ _ _ _ _ e _ _ iy in' => cases h' with
    | @ask d' _ _ _ _ _ _ _ e' y n =>
      cases e.symm.trans e'
      cases d; cases d'
      · rw [iy rfl _ rfl y, in' rfl _ rfl n]
      · cases hd'
      · cases hd
    | go e' | ret e' | more e' => cases e.symm.trans e'
    | cut => cases hd'
  | ret e => cases h' with
    | ret e' => cases e.symm.trans e'; rfl
    | go e' | ask e' | more e' => cases e.symm.trans e'
    | cut => cases hd'
  | more e => cases h' with
    | more | cut => rfl
    | go e' | ask e' | ret e' => cases e.symm.trans e'
  | cut => cases hd

end NistP.GoSmall.Trace
