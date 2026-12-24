import Sylvanite.Spec.Final.Crowd
import Sylvanite.Spec.Final.Defined
import Sylvanite.Spec.Final.QClaimsSearch
import Sylvanite.Spec.Traced.Views
/-! Single clauses of the games, on small inputs: each fails if the clause is narrowed. -/
namespace Sylvanite.Witness.Clauses
open Final Scheme Model

/-- Two loads of one key may be the sides of a challenge. -/
theorem fair_two_loads (r : Final.Bytes) (x) : Fair [some r, some r] 0 1 x x := ⟨rfl, rfl, rfl⟩

/-- A refused Value or Start on a live key and admissible arguments is a failure. -/
theorem refusal_fails {Q R Leak} (S : Scheme Q R Leak) (t x xs) :
    S.Fails (fun _ _ => True) {live := [true]} (.value 0 t x) ([], none) ∧
    S.Fails (fun _ _ => True) {live := [true]} (.start 0 t xs) ([], none) := by simp [Fails]

/-- Another client's Finalize runs, whatever the count of its errors. -/
theorem others_finalize {Q R Leak} (M : Model Q R) (S : Scheme Q R Leak) (q s) :
    (M.among S).step (.inl (.inr q)) s =
      ((S.clients ⊤ q s.1).run (fun q => M.step (.inr q)) s.2).map fun o => (o.1.1, o.1.2, o.2) := rfl
theorem no_limit {Q R Leak} (S : Scheme Q R Leak) (a st r n) (y : List Final.Bytes) (l : Leak)
    (h : S.finalize st r = pure ((l, some y), st)) :
    (·.1) <$> S.clients ⊤ (.finish 0 r) {sessions := [some (a, st)], rejected := n} = pure ([l], some y) := by
  simp [clients, h]; rfl

/-- A forgery under one key counts after another key is corrupt. -/
theorem forgery_beside_corrupt {Q R Leak} (S : Scheme Q R Leak) (t x y) : S.OneMore { corrupt := [1] } (0, t, [(x, y)]) := by
  simp [OneMore]

/-- The condition on password laws excludes no call but an enrolment. -/
theorem loose_only_enrol (g p) (q : Pw) (h : ∀ D, q ≠ .enrol D) : Pw.wLoose g p q = 0 := by
  cases q <;> first | rfl | exact absurd rfl (h _)

open sylvanite_core Leak in
/-- The view of a session shows the length of the blinds, not their values; `key_hidden` says so of a server's secret key. -/
theorem blinds_hidden (s : api.Session) (b) (h : lenV b = lenV s.st.blind) :
    shapeSession { s with st := { s.st with blind := b } } = shapeSession s := by simp [shapeSession, h]
open sylvanite_core Leak in
theorem key_hidden (s : api.Server) (t) (h : lenV t = lenV s.key.st) :
    shapeServer { s with key := { s.key with st := t } } = shapeServer s := by simp [shapeServer, h]

end Sylvanite.Witness.Clauses
