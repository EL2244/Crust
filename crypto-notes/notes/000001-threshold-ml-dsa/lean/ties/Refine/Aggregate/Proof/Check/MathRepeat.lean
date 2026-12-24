import Refine.Aggregate.Proof.Check.MathOpen

open Aggregate.Iop Aggregate.Iop.Entries Aggregate.Iop.KeyLists

namespace Refine.Aggregate.Math.Check

def addrWord (t : Bytes) : Word := (Aggregate.Reader.wordsOf t).getD 0 0

theorem addrWord_eq_iff (pk pk' : Bytes) :
    addrWord (tr pk) = addrWord (tr pk') ↔ addr pk = addr pk' := by
  constructor
  · intro h
    funext i
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro z
    by_cases hz : z < 8
    · have a := testBit_wordsOf (tr pk) 0 (8 * i + z)
      have b := testBit_wordsOf (tr pk') 0 (8 * i + z)
      rw [addrWord, addrWord] at h
      rw [h, b, show 8 * 0 + (8 * i.val + z) / 8 = i by omega,
        show (8 * i.val + z) % 8 = z by omega] at a
      simpa [addr, show 8 * i.val + z < 64 by omega] using a.symm
    · have p : 256 ≤ 2 ^ z := Nat.pow_le_pow_right (n := 2) (by norm_num) (not_lt.1 hz)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (Fin.isLt _) p),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (Fin.isLt _) p)]
  · intro h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    rw [addrWord, addrWord, testBit_wordsOf, testBit_wordsOf]
    by_cases hj : j < 64
    · have := congrFun h ⟨j / 8, by omega⟩
      simp only [addr] at this
      rw [show 8 * 0 + j / 8 = j / 8 by omega, this]
    · simp [hj]

theorem nodup_addr (keys : List Bytes) :
    ((keys.map tr).map addrWord).Nodup ↔ (keys.map addr).Nodup := by
  rw [List.map_map, List.Nodup, List.Nodup, List.pairwise_map, List.pairwise_map]
  exact List.Pairwise.iff fun a b => not_congr (addrWord_eq_iff a b)

theorem refuses_iff {l : Lst} (hw : ∀ x ∈ l, x.2 ≠ 0) (hk : ∀ x ∈ l, x.1.length = 1952) :
    Refuses l ↔ l = [] ∨ 16320 < l.length ∨ ¬ ((l.map Prod.fst).map tr).Nodup ∨
      2 ^ 64 ≤ (l.map Prod.snd).sum ∨ ¬ (((l.map Prod.fst).map tr).map addrWord).Nodup := by
  have a : ¬ ∃ x ∈ l, x.2 = 0 := fun ⟨x, h, e⟩ => hw x h e
  have b : ¬ ∃ x ∈ l, x.1.length ≠ 1952 := fun ⟨x, h, e⟩ => e (hk x h)
  have c : (((l.map Prod.fst).map tr).map addrWord).Nodup → ((l.map Prod.fst).map tr).Nodup :=
    List.Nodup.of_map _
  have d : ((l.map Prod.fst).map tr).Nodup → (l.map Prod.fst).Nodup := List.Nodup.of_map _
  rw [Refuses, ← nodup_addr]
  tauto

end Refine.Aggregate.Math.Check
