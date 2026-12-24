import MoulinUnaided.Proof.Adaptive.Top
import MoulinUnaided.Proof.Adaptive.Composed
import MoulinUnaided.Proof.Core.All

namespace MoulinUnaided.Adaptive

theorem to_core : ToCore := toCore_holds

theorem signing : Signing := signing_of Core.simulated

theorem cheap : Cheap := cheap_holds

theorem composes : Composes := composes_of signing

theorem small : Small := small_holds

end MoulinUnaided.Adaptive
