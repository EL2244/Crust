import Rime.Counted.Proof.Library.Field.Irreducible
noncomputable section
namespace Rime.Counted.Library.Named
open Classical Finset Polynomial
open Common (q Fq)

instance : Fact (Irreducible (X ^ 8 - C 5 : Fq[X])) := ⟨five_irreducible⟩

end Rime.Counted.Library.Named
