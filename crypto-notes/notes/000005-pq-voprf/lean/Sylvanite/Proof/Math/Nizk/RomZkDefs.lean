import Sylvanite.Spec.Math.Nizk.RomZkDefs
import Sylvanite.Proof.Math.Nizk.Defs
import Sylvanite.Proof.Math.Privacy.Close
/-!
Programs whose queries have distinct slots, and finite spaces of tapes holding one uniform answer per slot, for the
zero-knowledge simulator in the random-oracle model.
-/
open ENNReal
namespace Sylvanite

namespace Comp
variable {Q : Type} {R : Q → Type} {α S : Type}

/-- The program tosses no coins, and its queries have distinct slots, all in `A`. -/
inductive Slots (slot : Q → S) : Comp Q R α → Set S → Prop
  | pure (a A) : Slots slot (pure a) A
  | query (q k A) : slot q ∈ A → (∀ r, Slots slot (k r) (A \ {slot q})) → Slots slot (query q k) A

end Comp

/-- A finite space of tapes that holds one uniform answer for each slot in `A`. -/
structure TapeLaw {Q : Type} (R : Q → Type) [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
    {S : Type} (slot : Q → S) (A : Set S) (T : Type) [Fintype T] [Nonempty T] where
  ans : T → ∀ q, R q
  upd : T → ∀ q, R q → T
  ans_same : ∀ t q r, slot q ∈ A → ans (upd t q r) q = r
  ans_other : ∀ t q r q', slot q' ≠ slot q → ans (upd t q r) q' = ans t q'
  resample : ∀ q, slot q ∈ A →
    ((unif R q).bind fun r => (Nizk.U T).map fun t => upd t q r) = Nizk.U T

end Sylvanite
