import Graupel.Adaptive.Keygen.FromKem
import Graupel.Adaptive.Keygen.MessagesBack
import Graupel.Adaptive.Keygen.RoundsUnderKeys
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Keyed
/-! # Graupel with no dealer under adaptive corruption, under keys: the guess leaves the term on key-only forgery -/
namespace Graupel.Adaptive.Keygen.KeysBack
open KeyedBack
theorem unforgeable : KeyedBack.WayBack := with_of RoundsUnderKeys.hides RoundsUnderKeys.costs MessagesBack.unforgeable
theorem from_standard : KeyedBack.FromStandard := fun x u =>
  ⟨fun y v => with_of RoundsUnderKeys.hides RoundsUnderKeys.costs ((MessagesBack.from_standard x u).1 y v),
    fun p pre S a b => with_of RoundsUnderKeys.hides RoundsUnderKeys.costs ((MessagesBack.from_standard x u).2 p pre S a b)⟩
theorem from_kem : KeyedBack.FromKem := made_of Graupel.Adaptive.Keygen.FromKem.makes Graupel.Adaptive.Keygen.FromKem.costs unforgeable
theorem from_kem_standard : KeyedBack.FromKemStandard := fun x u =>
  ⟨fun y v => made_of Graupel.Adaptive.Keygen.FromKem.makes Graupel.Adaptive.Keygen.FromKem.costs ((from_standard x u).1 y v),
    fun p pre S a b => made_of Graupel.Adaptive.Keygen.FromKem.makes Graupel.Adaptive.Keygen.FromKem.costs ((from_standard x u).2 p pre S a b)⟩
end Graupel.Adaptive.Keygen.KeysBack
