import Seed.OwnKeys.Proof.Read
import Seed.OwnKeys.Proof.Late
import Seed.OwnKeys.Proof.Hidden
import Seed.OwnKeys.Proof.Search
import Seed.OwnKeys.Witness.Real
/-! # The own-key timelock: top theorems -/
namespace Seed.OwnKeys
variable {N : ℕ} {F V W L Lb Sd EK DK C : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
  (x : Fin N → F) (k : Kem Sd W EK DK C W) (H : Hashes N V W L Lb Sd C) (tb : Table N W EK) (l : Lb)
theorem one_verdict : OneVerdict x k H tb l := oneVerdict x k H tb l
theorem deciding : Decides x k H tb l := decides x k H tb l
theorem opening : Opens x k H tb l := opens x k H tb l
theorem miss_fails : MissFails x k H tb l := missFails x k H tb l
theorem secrecy [Fintype V] [Fintype W] [Fintype L] [Fintype Lb] [Fintype Sd] [Fintype C] [Nonempty L] [Nonempty Sd] :
    Hidden (N := N) (V := V) (L := L) (Lb := Lb) x k := hidden x k
theorem salted_search [Fintype V] [Fintype W] [Fintype Sd] [Nonempty Sd] :
    Search.Bound (N := N) (V := V) k := Search.bound k
theorem late_order : Late.Order := Late.order
theorem late_shut : Late.Shut := Late.shut
theorem late_count : Late.Count := Late.count
end Seed.OwnKeys
