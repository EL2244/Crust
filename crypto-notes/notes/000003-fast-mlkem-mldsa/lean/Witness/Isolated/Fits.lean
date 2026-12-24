import Witness.Isolated.Runs
/-! # A test for calls that a signature does not admit -/
namespace PQ.Isolated
open NistP.Edge

variable {g : Sig} {μ : Meaning} {m : Mem} {args : List Val} {ins : List Bytes}

instance : Denied (g.Fits m args) where
  test := ((g.params.zip args).mapM fun x : Param × Val => x.1.areas m x.2).all fun l => l.flatten.any fun a => !m.ok a.at' a.size a.align
  sound h := fun ⟨_, l, e, k, _⟩ => by
    rw [e, Option.all_some, List.any_eq_true] at h
    obtain ⟨a, ha, h⟩ := h
    simp [show m.ok a.at' a.size a.align = true from (k a ha).1] at h

instance {P} [∀ i, Denied (μ.pre i)] : Denied (μ.Admits P m args ins) := by delta Meaning.Admits; infer_instance

end PQ.Isolated
