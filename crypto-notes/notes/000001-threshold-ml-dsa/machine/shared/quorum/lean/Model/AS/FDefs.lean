import Model.AS.PDefs
/-! What the fits of a phase need of the vault. -/
namespace E2E.AS
open MM Fields Classical Skel E2E.AL E2E.AD E2E.AD.UB E2E.AB

/-- Outputs and loaded shares of a batch lie on polynomials of degree f. -/
def BatFit (h : VH) (g : S1) : Prop := ∀ (n : Nat) r n0, g.runs[n]? = some r → r.1.R.kind = .batch → r.1.cs.isSome → h.Root n n0 →
  (∃ a, FitS r.1.R.f olds r.2.O a) ∧ ∃ K ka, FitS r.1.R.f olds K ka ∧ ∀ i p, h.Joined n i (some p) → (g.v.key n i).sec = K i
def StVF : Prop := ∀ (E : Env) (nC : Nat) (cap : Caps), ∃ I : VHA × S1 → Prop, I ([], {}) ∧ Keeps (gv E nC cap) I ∧
  ∀ s, I s → Base .one E nC cap s.1 s.2 ∧ BatFit (flat s.1) s.2

end E2E.AS
