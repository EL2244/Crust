import Aggregate.Kernel.Proof.Lists
import Aggregate.Outer.Proof.Fields.Points
/-! # Dumps: a small one read, and the empty one refused -/

namespace Aggregate.Kernel.Witness

open Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Kernel

/-- Two lines of three bytes and one byte, and two lines of five and four words. -/
def small : Dump where
  trw _ := [0x1005452, 0x1ff]
  place _ := [0x100000000000000020000000000000007000000010000000000000000000000000000000000000001,
    0x10000000000000009000000000000000000000000000000000000000000000000]

theorem small_read : small.list 0 = [0, 0x54, 0x52, 0xff] ∧ small.placement 0 = ⟨#[7, 2 ^ 32], #[], #[9], #[], #[], #[]⟩ := by
  constructor
  · rw [Dump.list, small, Files.spell_cons (k := 3) (by decide) (by decide), Files.spell_cons (k := 1) (by decide) (by decide)]
    decide
  · rw [Dump.placement, small]
    dsimp only
    rw [Files.spell_cons (k := 5) (by decide) (by decide +kernel), Files.spell_cons (k := 4) (by decide) (by decide +kernel)]
    rfl

def empty : Dump := ⟨fun _ => [], fun _ => []⟩

/-- Keys that differ. -/
def key (c : Fin 256) (_ : Fin 7) : Fin (2 ^ 64) := ⟨c.val, c.isLt.trans (by decide)⟩

theorem key_apart {a b : ℕ} (ha : a < 256) (hb : b < 256)
    (e : Fields.word (key (Fin.ofNat _ a) 0).val = Fields.word (key (Fin.ofNat _ b) 0).val) : a = b := by
  have := Fields.word_injOn (Fin.isLt _) (Fin.isLt _) e
  simpa [key, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

/-- Each claim fails on the empty dump, and so does the part of the claim on the ring digest that serves the form near category 3. -/
def EmptyFails : Prop := ¬ empty.PassesModule ∧ ¬ empty.PassesRing ∧ ¬ empty.PassesUnregistered ∧ ¬ empty.PassesTree ∧
  ¬ ∀ F₀, Set.InjOn (High.names F₀) {b | b ∈ High.bytes} → High.Premises F₀ empty.listOf empty.placementOf

theorem empty_fails : EmptyFails := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact Bool.noConfusion (h.1 16 (by decide)).1
  · exact Bool.noConfusion (h.1 17 (by decide)).1
  · have lt : ∀ b ∈ Pinned.Any.bytes, b < 256 := by decide
    exact Bool.noConfusion ((h key fun a ha b hb e => key_apart (lt a ha) (lt b hb) (congrFun e 0)).2.1 13 (by decide)).1
  · exact Bool.noConfusion (h.1 ⟨8, 8⟩ List.mem_cons_self).1
  · have lt : ∀ b ∈ High.bytes, b < 256 := by decide
    exact Bool.noConfusion ((h ⟨fun _ _ _ _ => 0, key, 0⟩ fun a ha b hb e => key_apart (lt a ha) (lt b hb) (congrFun e 0)).2 61 (by decide)).1

end Aggregate.Kernel.Witness
