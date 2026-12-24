import Sylvanite.Proof.Math.Protocol.HeadlineNum
import Sylvanite.Proof.Math.Protocol.Bytes.Watch
/-! Injectivity of the public-key and request encodings of the codec built from the constants. -/
open ENNReal Function
set_option linter.unusedSectionVars false
namespace Sylvanite
/-! ### Injectivity of the codecs -/

namespace Consts
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {wcl wpk}

theorem codec_pk_inj (hq : P.q ≤ 2 ^ C.qb) (h : Injective wpk) : Injective (C.codec N wcl wpk).pk := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ e
  obtain ⟨h1, h2⟩ := List.append_inj (Hash.bytes_injective (List.append_cancel_left e))
    (C.length_bodyWords _ _)
  exact Prod.ext (C.bodyWords_injective hq h1) (h h2)

theorem codec_req_inj (h : Injective wcl) : Injective (C.codec N wcl wpk).req := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ e
  obtain ⟨h1, h2⟩ := List.append_inj e ((Params.Ct.length_enc _).trans (Params.Ct.length_enc _).symm)
  rw [show a = a' from Params.Ct.enc_injective h1, show b = b' from h (Hash.bytes_injective h2)]

end Consts

end Sylvanite
