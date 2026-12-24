import Refine.GlazeLasting.Statement.SetupTransfers
/-! # The text of links and transfers accepts and refuses -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Rust
open Common (Bytes)

theorem xor_twice (m p : Bytes) (h : p.length = m.length) : MoulinUnaided.Wire.xor (MoulinUnaided.Wire.xor m p) p = m := by
  refine List.ext_getElem (by simp [MoulinUnaided.Wire.xor, h]) fun i h1 h2 => Fin.ext ?_
  have a := m[i].2; have b := (p[i]'(h ▸ h2)).2
  have := Nat.xor_lt_two_pow (n := 8) a b
  simp only [MoulinUnaided.Wire.xor, List.getElem_zipWith, Fin.ofNat]
  rw [Nat.mod_eq_of_lt this, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.mod_eq_of_lt a]
/-- The partner opens what a member seals, if both hold one key. -/
theorem opens_sealed (π π' : Pairs) (sid dg m : Bytes) (o o' r : ℕ) (key : π'.keys[o']! = π.keys[o]!) (a : π'.set[o']! = π.party) (b : π'.party = π.set[o]!) :
    unsealed π' sid dg o' r (sealed π sid dg o r m) = some m := by
  have len (i h x) : (padded π sid o r i h x).length = x.length := by simp [padded, MoulinUnaided.Wire.xor, Mldsa.read]
  have tag (x) : (linkTag π sid dg o r π.party π.set[o]! x).length = 32 := by simp [linkTag, Mldsa.read]
  have t (x) : linkTag π' sid dg o' r π.party π.set[o]! x = linkTag π sid dg o r π.party π.set[o]! x := by simp only [linkTag, Pairs.stream, key]
  have p (x) : padded π' sid o' r π.party π.set[o]! x = padded π sid o r π.party π.set[o]! x := by simp only [padded, Pairs.stream, key]
  simp only [unsealed, sealed, a, b, List.length_append, tag, Nat.add_sub_cancel, List.take_left', List.drop_left', t, p, Nat.le_add_left, and_self, if_true]
  rw [padded, len, padded, xor_twice _ _ (by simp [Mldsa.read])]
/-- A holder passes turn 0 on values of their lengths, and a second call of that turn ends the pair. -/
theorem first_turn (O key sid) (z a : List Glaze.F) (hz : z.length = 1080) (ha : a.length = 216) :
    let x := (End.start sid 0 1 z a).turn O key 0 []
    (∃ y, x.1 = .ok y) ∧ (x.2.turn O key 0 []).1 = .error .State := by
  have g : ¬ Grows 0 1 := by simp [Grows]
  simp [End.turn, End.start, End.step, due, need, g, hz, ha, bind, Except.bind, pure, Except.pure]

end Refine.GlazeLasting.Setup
