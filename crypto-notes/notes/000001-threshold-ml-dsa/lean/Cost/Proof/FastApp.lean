import Cost.Proof.FastNttCode
/-! # The steps of A v, under one name -/
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Cost.Steps
open Classical Common Val
open Data (code)
/-- The steps that A v takes. -/
abbrev appSteps : ℕ := 304000000
theorem app_made : Made 4000 fun c => ∀ (E : Library) (A : Mat) (x : Vec 5 Fq) (u w : Val) [Has mat A u] [Has (vec 5) x w],
    Ev E (pair u w) (A.app x) (vec 6) c appSteps :=
  ⟨_, fun E A x u w p p' => Fast.app_fast.spec E A x u w p.out p'.out, Sized.out⟩
instance (priority := 1100) {E v c c' m m' A x r r'} [h : Ev E v A r c m] [h' : Ev E v x r' c' m'] [s : Sub r mat] [s' : Sub r' (vec 5)] :
    Ev E v (Mat.app A x) (vec 6) (.comp app_made.code (.pair c c')) (m + m' + 1 + appSteps + 1) :=
  (h.two h').comp fun _ ⟨u, u', e, p, p'⟩ => by
    subst e; have : Has mat A u := ⟨s.out _ _ p⟩; have : Has (vec 5) x u' := ⟨s'.out _ _ p'⟩
    exact app_made.spec E A x u u'
end Cost.Steps
