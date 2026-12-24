import Model.LC.CoinC
/-! The values of a coin: if the bits are bits and all products hold, the last round gives the bit, noise plus mask, and the cells. -/
namespace MM.Index
open Lean.Grind MM CF
open Sig.Circ (numN drop numN_succ numN_lt numN_split numN_congr testBit_numN)
open Lighter (row44p above)
attribute [local instance] Semiring.natCast Ring.intCast
variable {F : Type} [Field F]

variable {β : Nat → Bool} {ev : Ref → F}
theorem ite_cast (p : Prop) [Decidable p] : (if p then (1 : F) else 0) = (((if p then 1 else 0 : Nat) : Int) : F) := by
  split
  · exact Ring.intCast_one.symm
  · exact Ring.intCast_zero.symm
theorem side_parts (β : Nat → Bool) (s : Nat) : sideW β s / 2 ^ 42 = flip s 256 (numN (drop 42 β) 8) ∧ sideW β s % 2 ^ 42 = numN (sideB s β) 42 ∧
    flip s 256 (numN (drop 42 β) 8) < 256 := by
  have a := numN_parts (sideB s β) 42 8
  have b : numN (drop 42 (sideB s β)) 8 = flip s 256 (numN (drop 42 β) 8) := numN_side s (drop 42 β) 8
  have c : numN (sideB s β) (42 + 8) = sideW β s := numN_side s β 50
  rw [c, b] at a
  exact ⟨a.1, a.2, b ▸ numN_lt _ 8⟩
theorem Env.ohU (e : Env β ev) (b : Nat) (hb : b < 256) : evalC ev (oh 8 Index.mU b) = if numN (drop 42 β) 8 = b then 1 else 0 := e.mU.oh hb

theorem Env.countU (e : Env β ev) {s : Nat} (hs : s < 2) :
    evalC ev (nU s) + val ev (u10 s).2 = (((above row44p.F (sideW β s) : Nat) : Int) : F) := by
  obtain ⟨p1, p2, p3⟩ := side_parts β s
  have t := tabF _ p3
  have a := at8 s hs
  have lt : numN (drop 42 β) 8 < 256 := numN_lt _ 8
  have v : val ev (u10 s).2 = if numN (sideB s β) 42 % 64 ^ 7 < cut row44p.F 42 (flip s 256 (numN (drop 42 β) 8)) % 64 ^ 7 then 1 else 0 := by
    rw [u10, val_pairUp _ _ _ (e.holds (by omega) (by omega) a.2.2.1), u9, val_pairUp _ _ _ (e.holds (by omega) (by omega) a.2.1.1),
      (shapes s hs).2.2.2.1]
    refine val_digits (by omega) _ 7 fun d hd => ?_
    have dg : numN (sideB s β) 42 / 64 ^ d % 64 = flip s 64 (numN (drop (6 * d) β) 6) := by
      rw [show (64 : Nat) ^ d = 2 ^ (6 * d) by rw [Nat.pow_mul], show 64 = 2 ^ 6 from rfl, numN_cut _ (by omega)]
      exact numN_side s (drop (6 * d) β) 6
    have l6 : numN (drop (6 * d) β) 6 < 64 := numN_lt _ 6
    have c := val_cmpP (ev := ev) (w := wU s d) (d := fun v => oh 6 (Index.mD d) (flip s 64 v)) (x := flip s 64 (numN (drop (6 * d) β) 6))
      (Nat.mod_lt (cut row44p.F 42 (flip s 256 (numN (drop 42 β) 8)) / 64 ^ d) (show 0 < 64 by omega))
      (fun v _ => (evalC_wU ev s d v).trans (lsum_when lt _ e.ohU)) fun v hv => by
        rw [(e.mD hd).oh (by unfold flip; split <;> omega)]
        have : numN (drop (6 * d) β) 6 = flip s 64 v ↔ flip s 64 (numN (drop (6 * d) β) 6) = v := by unfold flip; split <;> omega
        simp only [this]
    have pr : ∀ x, x < 2 → ev ⟨8, 14 * s + 2 * (6 - d) + x⟩ = evalP ev (cmpP 64 (wU s d) (fun v => oh 6 (Index.mD d) (flip s 64 v)) x) :=
      fun x hx => by
        rw [e.prod 8 _ (by omega) (by omega) (by simp only [per]; omega), prog, if_neg (by omega), if_pos ⟨rfl, by omega⟩,
          show (14 * s + 2 * (6 - d) + x) / 14 = s by omega, show 6 - (14 * s + 2 * (6 - d) + x) % 14 / 2 = d by omega,
          show (14 * s + 2 * (6 - d) + x) % 2 = x by omega]
    rw [dg, evalC_ref, evalC_ref]
    exact ⟨(pr 0 (by omega)).trans c.1, (pr 1 (by omega)).trans c.2⟩
  have l : numN (sideB s β) 42 < 64 ^ 7 := numN_lt _ 42
  rw [v, Nat.mod_eq_of_lt l, Nat.mod_eq_of_lt t.2.1, evalC_nU, lsum_pick lt _ e.ohU, above_split _ 42 _ (p1 ▸ t.1), p1, p2, Int.natCast_add,
    Ring.intCast_add, ite_cast]

theorem Env.countA (e : Env β ev) {s : Nat} (hs : s < 2) :
    evalC ev (nA s) + val ev (a10 s).2 = (((above row44p.A (wordA β s) : Nat) : Int) : F) := by
  have p := numN_parts (drop (oA s) β) 46 4
  have p1 : wordA β s / 2 ^ 46 = numN (drop (oA s + 46) β) 4 := p.1.trans (numN_congr fun k _ => congrArg β (by omega))
  have low : numN (lowA β s) 48 = wordA β s % 2 ^ 46 := by
    rw [numN_succ, numN_succ, show lowA β s 47 = false from rfl, show lowA β s 46 = false from rfl]
    exact (numN_congr fun k hk => if_pos hk).trans p.2.symm
  have lt : numN (drop (oA s + 46) β) 4 < 16 := numN_lt _ 4
  have t := tabA.2 _ lt
  have a := at8 s hs
  have oa : ∀ b, b < 16 → evalC ev (oh 4 (Index.mA s) b) = if numN (drop (oA s + 46) β) 4 = b then 1 else 0 := fun b hb => (e.mA hs).oh hb
  have v : val ev (a10 s).2 = if numN (lowA β s) 48 % 8 ^ 16 < cut row44p.A 46 (numN (drop (oA s + 46) β) 4) % 8 ^ 16 then 1 else 0 := by
    rw [a10, val_pairUp _ _ _ (e.holds (by omega) (by omega) a.2.2.2.1), a9, val_pairUp _ _ _ (e.holds (by omega) (by omega) a.2.1.2.1),
      a8, val_pairUp _ _ _ (e.holds (by omega) (by omega) a.1.1), (shapes s hs).2.2.2.2]
    refine val_digits (by omega) _ 16 fun d hd => ?_
    have dg : numN (lowA β s) 48 / 8 ^ d % 8 = numN (drop (3 * d) (lowA β s)) 3 := by
      rw [show (8 : Nat) ^ d = 2 ^ (3 * d) by rw [Nat.pow_mul], show 8 = 2 ^ 3 from rfl, numN_cut _ (by omega)]
    have c := val_cmpP (ev := ev) (w := wA s d) (d := oh 3 (Index.mE s d)) (x := numN (drop (3 * d) (lowA β s)) 3)
      (Nat.mod_lt (cut row44p.A 46 (numN (drop (oA s + 46) β) 4) / 8 ^ d) (show 0 < 8 by omega))
      (fun v _ => (evalC_wA ev s d v).trans (lsum_when lt _ oa)) fun v hv => (e.mE hs hd).oh hv
    have pr : ∀ x, x < 2 → ev ⟨7, 32 * s + 2 * (15 - d) + x⟩ = evalP ev (cmpP 8 (wA s d) (oh 3 (Index.mE s d)) x) := fun x hx => by
      rw [e.prod 7 _ (by omega) (by omega) (by simp only [per]; omega), prog, if_pos ⟨rfl, by omega⟩,
        show (32 * s + 2 * (15 - d) + x) / 32 = s by omega, show 15 - (32 * s + 2 * (15 - d) + x) % 32 / 2 = d by omega,
        show (32 * s + 2 * (15 - d) + x) % 2 = x by omega]
    rw [dg, evalC_ref, evalC_ref]
    exact ⟨(pr 0 (by omega)).trans c.1, (pr 1 (by omega)).trans c.2⟩
  have l : numN (lowA β s) 48 < 8 ^ 16 := numN_lt _ 48
  rw [v, Nat.mod_eq_of_lt l, Nat.mod_eq_of_lt t.2, evalC_nA, lsum_pick lt _ oa, above_split _ 46 _ (p1 ▸ t.1), p1, low, Int.natCast_add,
    Ring.intCast_add, ite_cast]

theorem Env.last_bit (e : Env β ev) {s : Nat} (hs : s < 2) :
    evalP ev (final s 0).1 + evalC ev (final s 0).2 = if wordR β s < 16291530649 then 1 else 0 := by
  have a := at8 s hs
  have v : val ev (r10 s).2 = if wordR β s % 4 ^ 17 < P % 4 ^ 17 then 1 else 0 := by
    rw [r10, val_pairUp _ _ _ (e.holds (by omega) (by omega) a.2.2.2.2), r9, val_pairUp _ _ _ (e.holds (by omega) (by omega) a.2.1.2.2),
      r8, val_pairUp _ _ _ (e.holds (by omega) (by omega) a.1.2), r7, val_pairUp _ _ _ (e.holds (by omega) (by omega) (at7.2.2 s hs).1),
      r6, val_pairUp _ _ _ (e.holds (by omega) (by omega) (at6.2.2.2 s hs).2.2.1), segsR]
    refine val_digits (by omega) _ 17 fun d hd => ?_
    have dg : wordR β s / 4 ^ d % 4 = numN (drop (oR s + 2 * d) β) 2 := by
      rw [wordR, show (4 : Nat) ^ d = 2 ^ (2 * d) by rw [Nat.pow_mul], show 4 = 2 ^ 2 from rfl, numN_cut _ (by omega)]
      exact numN_congr fun k _ => congrArg β (by omega)
    rw [dg, val_dig (e.rPair hs hd), val_dig (e.rPair hs hd)]
    constructor <;> split <;> first | exact Ring.intCast_one | exact Ring.intCast_zero
  have l : wordR β s < 4 ^ 17 := numN_lt _ 34
  rw [Nat.mod_eq_of_lt l, show P % 4 ^ 17 = 16291530649 by decide, (shapes s hs).1] at v
  rw [← v]
  simp only [final, if_true, evalP, lsum_nil, val, List.foldr]; grind

theorem Env.last_keep (e : Env β ev) {s : Nat} (hs : s < 2) : evalP ev (final s 1).1 + evalC ev (final s 1).2
    = ((2 ^ 27 * ((above row44p.F (sideW β s) : Int) - 1) + fineW β s + wordR β s : Int) : F) := by
  have u := e.countU hs
  have a := e.countA hs
  rw [(shapes s hs).2.1] at u
  rw [(shapes s hs).2.2.1] at a
  have r : evalC ev (sum (List.range 34) fun t => smul (2 ^ t) (Index.bit (oR s + t))) = ((wordR β s : Int) : F) := by
    rw [evalC_sum, wordR, ← lsum_bits]
    exact lsum_congr fun t ht => by rw [evalC_smul, e.bit' (by have := List.mem_range.1 ht; unfold oR oA; omega)]; rfl
  have w : ∀ j, j < 3 → lsum (List.range 23) (fun t => evalC ev (smul (2 ^ ((23 * j + t) % 23)) (Index.bit (oA s + 50 + (23 * j + t)))))
      = ((wordV β s j : Int) : F) := fun j hj => by
    rw [wordV, ← lsum_bits]
    exact lsum_congr fun t ht => by
      have := List.mem_range.1 ht
      rw [evalC_smul, e.bit' (by unfold oA; omega), show (23 * j + t) % 23 = t by omega, ← Nat.add_assoc]; rfl
  have v : evalC ev (sum (List.range 69) fun t => smul (2 ^ (t % 23)) (Index.bit (oA s + 50 + t)))
      = ((wordV β s 0 : Int) : F) + ((wordV β s 1 : Int) : F) + ((wordV β s 2 : Int) : F) := by
    rw [evalC_sum, show 69 = 46 + 23 from rfl, List.range_add, show 46 = 23 + 23 from rfl, List.range_add, lsum_append, lsum_append, lsum_map,
      lsum_map, ← w 0 (by omega), ← w 1 (by omega), ← w 2 (by omega)]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one]
  have f : (fineW β s : Int) = -2 ^ 23 * ((above row44p.A (wordA β s) : Int) + -15) + (wordV β s 0 + wordV β s 1 + wordV β s 2) := by
    have : above row44p.A (wordA β s) ≤ 15 := tabA.1 ▸ List.length_filter_le _ _
    have z : Sig.sumTo 3 (wordV β s) = 0 + wordV β s 0 + wordV β s 1 + wordV β s 2 := rfl
    rw [fineW, z]; omega
  rw [f, Int.sub_eq_add_neg]
  simp only [final, Nat.succ_ne_zero, if_true, if_false, evalP, lsum_cons, lsum_nil, evalC_add, evalC_smul, evalC_cst, r, v]
  simp only [val, List.foldr] at u a
  generalize (2 : Int) ^ 27 = c at *
  generalize -(2 : Int) ^ 23 = d at *
  simp only [Ring.intCast_add, Ring.intCast_mul, ← u, ← a]
  grind

theorem Env.last_cell (e : Env β ev) {s j : Nat} (hs : s < 2) (hj : j < 122) : evalP ev (final s (j + 2)).1 + evalC ev (final s (j + 2)).2
    = if above row44p.F (sideW β s) ≠ 0 ∧ wordR β s / 2 ^ 27 = j then 1 else 0 := by
  obtain ⟨p1, p2, p3⟩ := side_parts β s
  have t := tabF _ p3
  have lt : numN (drop 42 β) 8 < 256 := numN_lt _ 8
  have l : evalC ev (live s) = if flip s 256 (numN (drop 42 β) 8) < 150 then 1 else 0 := (evalC_live ev s).trans (lsum_when lt _ e.ohU)
  have k : above row44p.F (sideW β s) ≠ 0 ↔ flip s 256 (numN (drop 42 β) 8) < 150 := by
    rw [above_split _ 42 _ (p1 ▸ t.1), p1]
    by_cases c : flip s 256 (numN (drop 42 β) 8) < 150
    · have := t.2.2.1 c; omega
    · rw [(t.2.2.2 c).1, (t.2.2.2 c).2]; simp [c]
  have r : wordR β s / 2 ^ 27 = numN (drop (oR s + 27) β) 7 :=
    (numN_parts (drop (oR s) β) 27 7).1.trans (numN_congr fun k _ => congrArg β (by omega))
  have c := (e.mR hs).oh (j := j) (by omega)
  simp only [final, if_neg (show ¬ j + 2 = 0 by omega), if_neg (show ¬ j + 2 = 1 by omega), Nat.add_sub_cancel, evalP, lsum_cons, lsum_nil,
    evalC_cst, Ring.intCast_zero, l, c, k, r]
  by_cases x : flip s 256 (numN (drop 42 β) 8) < 150 <;> by_cases y : numN (drop (oR s + 27) β) 7 = j <;>
    simp only [x, y, if_true, if_false, and_self, and_true, and_false] <;> grind
end MM.Index
