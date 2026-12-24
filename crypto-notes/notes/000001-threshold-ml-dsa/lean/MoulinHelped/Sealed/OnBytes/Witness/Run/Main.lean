import MoulinHelped.Sealed.OnBytes.Witness.RunAll
import MoulinHelped.Sealed.OnBytes.Witness.Met
/-! # The run on bytes -/
namespace MoulinHelped.Sealed.OnBytes.Witness
theorem signs : Signs :=
  let ⟨y, apart⟩ := apart_bytes
  let ⟨N, o, key, task, B, W, r, _, a, b, h⟩ := Run.signs_at y fun N _ e => apart _ N MoulinHelped.ByteMove.Two.trio_ok e
  ⟨N, o, key, task, B, W, r, a.1, b, ⟨⟨2, by decide⟩, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, by rw [Run.signers_eq]; decide⟩⟩, a.2,
    fun o' al => let ⟨y, m, c, d, e, f, g, _⟩ := (h o' al).1; ⟨y, m, c, d, e, f, g⟩⟩
end MoulinHelped.Sealed.OnBytes.Witness
