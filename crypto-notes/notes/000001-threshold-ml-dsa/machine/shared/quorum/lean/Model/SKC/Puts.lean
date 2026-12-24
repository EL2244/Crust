import Model.RO.RParty
import Model.SK.All
/-! Steps of a phase and calls of a dispute change one process at most. -/
namespace E2E.SKC
open MM Classical Skel E2E E2E.RO E2E.SK
variable {K : Kem1} {U : Setup} {cap : Caps} {E : Env} {s : RWorld K} {h : Nat} {P : RProc K} {p : RWorld K → Prop}

abbrev PK (p : RWorld K → Prop) (T : RP K) : Prop := All (fun r => p r.2) T
theorem pk_ite {c : Prop} [Decidable c] {a b : RP K} (ha : PK p a) (hb : PK p b) : PK p (if c then a else b) := by split <;> assumption
theorem pk_map {α : Type} (X : BP K α) {f : α → RAns K × RWorld K} (hf : ∀ x, p (f x).2) : PK p (X.map f) := All.bind' _ hf
theorem pk_in (e : p s) {t f} (hf : ∀ P rid cs k φ, PK p (f P rid cs k φ)) : PK p (inPhase s h t f) := by
  unfold inPhase; split
  · split
    · exact pk_ite e (hf ..)
    · exact e
  · exact e
variable (np : Nat) (named : Bool) (e : p s)
include e
theorem pk_unseal (t tags) : PK p (rstep U cap E np named s (.unseal h t tags)) :=
  pk_in e fun _ _ _ _ _ => pk_ite e (All.bind' _ fun _ => pk_ite e (pk_map _ fun _ => e))
theorem pk_check (t j ys) : PK p (rstep U cap E np named s (.check h t j ys)) :=
  pk_in e fun _ _ _ _ _ => pk_ite e (pk_map _ fun _ => e)
theorem pk_hear (a nm x) : PK p (rstep U cap E np named s (.hear a nm x)) := pk_map _ fun _ => e
variable (g : ∀ Q, p (s.put h Q))
include g
theorem pk_free (t j b x) : PK p (rstep U cap E np named s (.free h t j b x)) :=
  pk_in e fun _ _ _ _ _ => pk_ite (g _) (pk_ite e (pk_ite (pk_map _ fun _ => g _) (g _)))
theorem pk_phase (t x sum lk) : PK p (rstep U cap E np named s (.phase h t x sum lk)) := by
  refine pk_in e fun P _ cs k φ => ?_
  unfold ronline
  refine pk_ite (All.bind' _ fun _ => pk_ite e (All.bind' _ fun _ => pk_ite e (All.bind' _ fun o => ?_)))
    (pk_ite (All.bind' _ fun _ => pk_ite e (pk_map _ fun _ => g _)) e)
  cases o with
  | none => exact e
  | some L => exact All.bind' _ fun _ => pk_map _ fun _ => g _

end E2E.SKC
