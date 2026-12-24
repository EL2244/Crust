import Refine.GlazeLasting.Statement.Ring
/-! # The laws on ring.rs, as steps -/
namespace Refine.GlazeLasting.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting
open MoulinUnaided.Wire (Holding)
section
variable [S : Slots]
@[step] theorem slots_spec (x : Slice I64) (h : 256 ∣ x.length) : ring.slots x ⦃ r => Holding r.val (slotsOf (x.val.map fun a => (a.val : Moulin.Fp))) ⦄ := S.slots x h
@[step] theorem from_slots_spec (w : Slice U64) {v} (h : Holding w.val v) (hn : 256 ∣ v.length) : ring.from_slots w ⦃ r => Holding r.val (unslot v) ⦄ :=
  S.fromSlots w v h hn
@[step] theorem functional_spec (w : Slice U64) {v} (h : Holding w.val v) (hn : 256 ∣ v.length) (hs : v.length ≤ 2 ^ 24) :
    ring.functional w ⦃ r => r.val.map (·.val) = functional v ⦄ := S.functional w v h hn hs
@[step] theorem top_bits_spec (x) {v} (bits : U32) (h : IsZ x v) (hb : bits.val ≤ 52) : ring.top_bits x bits ⦃ r => r.val = topBits v bits.val ⦄ :=
  S.topBits x v bits h hb
@[step] theorem decode_spec (s : Slice U64) (bits : U32) (h : 256 ∣ s.length) (h1 : 9 ≤ bits.val) (h2 : bits.val ≤ 64) :
    ring.decode s bits ⦃ r => Holding r.val (decode (nats s.val) bits.val) ⦄ := S.decode s bits h h1 h2
end
variable {O : Fns} [L : Laws O]
@[step] theorem forward_spec (x : Slice zq.Zq) {v} (h : AreZ x.val v) (hn : 256 ∣ v.length) (hs : v.length ≤ 2 ^ 24) :
    ring.forward x ⦃ r => AreZ r.val (O.forward v) ∧ r.length = v.length ⦄ := L.forward x v h hn hs
@[step] theorem backward_spec (x : Slice zq.Zq) {v} (h : AreZ x.val v) (hn : 256 ∣ v.length) (hs : v.length ≤ 2 ^ 24) :
    ring.backward x ⦃ r => AreZ r.val (O.backward v) ∧ r.length = v.length ⦄ := L.backward x v h hn hs
@[step] theorem inner_spec (V) {k A} (x : Slice zq.Zq) {v} (hV : IsVectors V k A) (h : AreZ x.val v) (hn : v.length = 256 * k) :
    V.inner x ⦃ r => AreZ r.val (O.inner k A v) ∧ r.val.length = 256 * A.length ⦄ := L.inner V k A x v hV h hn
@[step] theorem quadratic_spec (V) {k A} (x : Slice zq.Zq) {v} (hV : IsVectors V k A) (h : AreZ x.val v) (hn : v.length = 256 * (k * (k + 1) / 2)) :
    V.quadratic x ⦃ r => AreZ r.val (O.quadratic k A v) ∧ r.val.length = 256 * A.length ⦄ := L.quadratic V k A x v hV h hn
@[step] theorem adjoint_spec (V) {k A} (x : Slice zq.Zq) {v} (hV : IsVectors V k A) (h : AreZ x.val v) (hn : v.length = 256 * A.length) :
    V.adjoint x ⦃ r => AreZ r.val (O.adjoint k A v) ∧ r.val.length = 256 * k ⦄ := L.adjoint V k A x v hV h hn

theorem each_length {α : Type} (n : ℕ) (f : ℕ → ℕ → α) : (each n f).length = n := by simp [each]
theorem slotsOf_length (x) : (slotsOf x).length = x.length := each_length ..
theorem unslot_length (x) : (unslot x).length = x.length := each_length ..
theorem functional_length (x) : (functional x).length = x.length := each_length ..
theorem decode_length (x b) : (decode x b).length = x.length := by simp [decode, slotsOf_length]
theorem topBits_lt (x b) : topBits x b < 2 ^ b := Nat.mod_lt _ (by positivity)
/-- The entries of phi are centred. -/
theorem functional_small (w) : ∀ a ∈ functional w, 2 * |a| ≤ Moulin.P := by
  intro a ha
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 ha
  have := ZMod.natAbs_valMinAbs_le (n := Moulin.P) (∑ j ∈ Finset.range 256, w[256 * (k / 256) + j]! * Moulin.Proof.psi ^ ((2 * j + 1) * (k % 256)))
  rw [Int.abs_eq_natAbs]; dsimp only; omega
end Refine.GlazeLasting.Ring
