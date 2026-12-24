import Rime.Estimates.Proof.HashBytes.Code
import Rime.Proof.Encoding.OneParts
noncomputable section
namespace Rime.Estimates.Encoding
open Function Shared.Games Finset
export Rime.Encoding (wrapBytes bytes_length bytes_inj le16_length le16_inj le64_length le64_inj flat_len flat_inj each_eq each_len framed_inj frame_eq frame_head frame_parts setNo_map digs_inj digs_len flatKeys_inj wide_len wide_inj wraps_inj members_inj params_inj ids_len ids_inj public_inj)
theorem setNo_inj {n : ℕ} (hn : n ≤ 10) {S S' : Finset (Fin n)} (e : le16 (setNo S) = le16 (setNo S')) : S = S' := by
  have lt (S : Finset (Fin n)) : setNo S < 2 ^ 16 := by
    rw [setNo_map]; exact Nat.geomSum_lt le_rfl fun k hk => by obtain ⟨i, -, rfl⟩ := mem_map.1 hk; have := i.2; simp; omega
  have := le16_inj (lt S) (lt S') e
  rw [setNo_map, setNo_map] at this
  exact map_injective _ (geomSum_injective le_rfl this)
theorem party_inj {G : Setting} (hn : G.n ≤ 10) {i j : Party G} (e : le16 (number i) = le16 (number j)) : i = j := by
  have := le16_inj (by unfold number; have := i.2; omega) (by unfold number; have := j.2; omega) e
  exact Fin.ext (by unfold number at this; omega)
end Rime.Estimates.Encoding
