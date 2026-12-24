import MoulinHelped.Adaptive.Counted.Witness.UnreadLate
import MoulinHelped.Adaptive.Counted.Witness.UnreadPacked
import MoulinHelped.Adaptive.Counted.Witness.UnreadPlain
/-! # The steps read trimmed replies alike -/
namespace MoulinHelped.Adaptive.Counted.Witness
theorem unread : Front.Unread := fun _ t i hG ht =>
  ⟨if hk : t.slots = 0 then alike_plain hG ht i hk else alike_packed hG ht hk i, alike_keygenFinish hG ht i, fun key word _ => alike_openMaskedKey hG ht i key word,
    fun p _ m h => ⟨alike_signing hG ht i p m h, alike_fastSigning hG ht i p m h⟩, alike_resharing hG ht i⟩
end MoulinHelped.Adaptive.Counted.Witness
