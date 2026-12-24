import NistP.GoSmall.Trace.Meaning
import NistP.GoSmall.Check.SsaRun
/-! # How far a run is followed does not matter -/
namespace NistP.GoSmall.Trace
variable {p : ℕ} {I : Impl p}

/-- STATUS: two trees of one entry give the same result wherever both give one. -/
theorem Ssa.Follows.same {P d d' s t t'} (h : Follows P d s t) (h' : Follows P d' s t') (Φ : Call → St I → Option (St I)) (x r r') :
    eval Φ t x = some r → eval Φ t' x = some r' → r = r' := by
  induction h generalizing d' t' x with
  | go e _ ih => cases h' with
    | go e' k => cases e.symm.trans e'; exact ih k x
    | ask e' => cases e.symm.trans e'
    | ret e' => cases e.symm.trans e'
    | more | cut => intro _ h; cases h
  | ask e _ _ iy in' => cases h' with
    | go e' => cases e.symm.trans e'
    | ask e' y n =>
      cases e.symm.trans e'
      simp only [eval, Option.bind_eq_some_iff]
      rintro ⟨u, a, b⟩ ⟨u', a', b'⟩
      cases a.symm.trans a'
      split at b <;> rename_i c <;> simp only [c, if_true, if_false, Bool.false_eq_true] at b'
      exacts [iy y u b b', in' n u b b']
    | ret e' => cases e.symm.trans e'
    | more | cut => intro _ h; cases h
  | ret e => cases h' with
    | go e' => cases e.symm.trans e'
    | ask e' => cases e.symm.trans e'
    | ret e' => cases e.symm.trans e'; intro a b; exact Option.some.inj (a.symm.trans b)
    | more | cut => intro _ h; cases h
  | more | cut => intro h; cases h

end NistP.GoSmall.Trace
