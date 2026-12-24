import NilasRoot.Statement.X509
import Standards.X690
/-! The writer's elements are those of the Distinguished Encoding Rules in note 000014, and the reader cuts as its `split` does. -/
namespace NilasRoot.X509
open Common

abbrev octets (x : Bytes) : Standards.Bytes := x.map (BitVec.ofFin (w := 8))

theorem tlv_der (tag : Fin 256) {v : Bytes} (h : v.length < 65536) :
    Standards.X690.encoding (.ofFin tag) (octets v) = some (octets (tlv tag v)) := by
  have b (n : ℕ) : BitVec.ofNat 8 n = .ofFin (byte n) := rfl
  simp only [Standards.X690.encoding, Standards.X690.lengthOctets, List.length_map, tlv]
  generalize v.length = n at h
  by_cases c : 256 ≤ n
  · have u : Standards.X690.unsigned n = [.ofNat 8 (n / 256), .ofNat 8 n] := by
      rw [Standards.X690.unsigned, if_neg (by omega), Standards.X690.unsigned, if_pos (by omega)]; rfl
    simp [u, c, b, show ¬ n ≤ 127 by omega]; decide
  · have u : Standards.X690.unsigned n = [.ofNat 8 n] := by rw [Standards.X690.unsigned, if_pos (by omega)]
    by_cases d : 128 ≤ n
    · simp [u, c, d, b, show ¬ n ≤ 127 by omega]; decide
    · simp [c, d, b, show n ≤ 127 by omega]

theorem element_der {tag t : Fin 256} {x v r : Bytes} (h : element tag (t :: x) = some (v, r)) :
    t = tag ∧ Standards.X690.split (octets x) = some (octets v, octets r) := by
  simp only [element, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨⟨n, y⟩, e, ⟨rfl, -⟩, rfl, rfl⟩ := h
  refine ⟨rfl, ?_⟩
  have lt (a : Fin 256) : (BitVec.ofFin (w := 8) a < 0x80) = (a < 0x80) := rfl
  rcases x with _ | ⟨a, x⟩
  · cases e
  simp only [length] at e
  simp only [octets, List.map_cons, Standards.X690.split, lt, List.splitAt_eq, List.map_take, List.map_drop]
  split at e
  next c => cases e; rw [if_pos c]; rfl
  next c =>
    rw [if_neg c]
    split at e
    · split at e
      next d => cases e; subst d; simp [Standards.natOfBytesBE, Standards.natOfBytesLE]
      next =>
        split at e
        · split at e
          next d => cases e; subst d; simp [Standards.natOfBytesBE, Standards.natOfBytesLE, Nat.add_comm]
          next => cases e
        · cases e
    · cases e

end NilasRoot.X509
