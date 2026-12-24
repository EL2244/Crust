import MoulinMajority.Adaptive.Counted.Witness.UnreadLate
import MoulinMajority.Adaptive.Counted.Witness.UnreadPacked
import MoulinMajority.Adaptive.Counted.Witness.UnreadPlain
/-! # The steps read trimmed replies alike -/
namespace MoulinMajority.Adaptive.Counted.Witness
theorem unread : Front.Unread := fun _ t i hG ht =>
  ⟨if hk : t.slots = 0 then alike_plain hG ht i hk else alike_packed hG ht hk i, alike_keygenFinish hG ht i, fun key word _ => alike_openMaskedKey hG ht i key word,
    fun p _ m => alike_signing hG ht i p m, fun key _ no => alike_resharing hG ht i key no⟩
end MoulinMajority.Adaptive.Counted.Witness
