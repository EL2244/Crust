import Aggregate.Honest.Proof.RegTree
import Aggregate.Honest.Statement.PairsTest
open Aggregate.Iop.Inner

/-! # The tree over pairs on machine words is the tree of the definitions -/

open Finset Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.Fields

namespace Aggregate.Honest.Reg.Pair
variable {S : Shape} {R : Rows} {n : ℕ} {rows : ℕ → ℕ → ℕ → ℕ → ℤ} {salt : List UInt64}

/-- Word w of half π at the point z, from the columns of the rows over 256 offsets. -/
noncomputable def item (S : Shape) (rows : ℕ → ℕ → ℕ → ℕ → ℤ) (π : Fin 2) (i w : ℕ) : K :=
  let z := regPoint π (i / 2 ^ 9 % 512, i / 2 ^ (9 + 9) * 2 ^ 9 + i % 2 ^ 9)
  let l : Decode.InnerStmt := ⟨rows, ∅, fun _ => [], fun _ _ => 0⟩
  let value (j : ℕ) := if j < 128 then keyCol l 8 π z (37 + j / 4) (j % 4) else if j < 128 + S.np then
    z ^ powExp S.ln (j - 128) else keyCol l 8 π z ((j - 128 - S.np) / 4) ((j - 128 - S.np) % 4)
  wordOf β ((value (2 * w)).val + 2 ^ 32 * (value (2 * w + 1)).val)

theorem half_eq (h : Hold R n rows) (hl : S.ln = 6 ∨ S.ln = 8) (hp : S.np ≤ 44) (π : Fin 2) {k} (hk : k.2 = columns R n π k.1)
    (i : ℕ) {m : ℕ} (hm : m ≤ 160) : (half S R n k π i m).map wd = (List.range m).map (item S rows π i) := by
  have : NeZero (Inner.prime π) := ⟨by fin_cases π <;> decide⟩
  have hy : ((power (prime π) 24 1 (point π i) 64 : ℕ) : ZMod (Inner.prime π)) = (point π i : ℕ) ^ 64 := by
    rw [prime_eq, power_eq _ _ _ _ _ (by norm_num)]; simp
  have e : (if power (prime π) 24 1 (point π i) 64 = k.1 then k.2 else columns R n π (power (prime π) 24 1 (point π i) 64)) =
      columns R n π (power (prime π) 24 1 (point π i) 64) := by
    split_ifs with a
    exacts [by rw [hk, a], rfl]
  simp only [half, e, List.map_map]
  refine List.map_congr_left fun w hw => ?_
  have hw := List.mem_range.1 hw
  have val : ∀ (a : ℕ) (b : ZMod (Inner.prime π)), (a : ZMod (Inner.prime π)) = b → b.val = a % prime π := fun a b e => by
    rw [← e, ZMod.val_natCast, prime_eq]
  rw [Function.comp, wd_toUInt64, item, wordOf_eq, ← point_eq]
  refine congrArg word (congrArg₂ (· + 2 ^ 32 * ·) ?_ ?_)
  on_goal 1 => have hj : 2 * w < 320 := by omega
  on_goal 2 => have hj : 2 * w + 1 < 320 := by omega
  on_goal 1 => generalize 2 * w = j at hj
  on_goal 2 => generalize 2 * w + 1 = j at hj
  all_goals
    symm
    dsimp only
    split_ifs with a b
    · refine val _ _ ((column_eq h π hy (j := 148 + j) (by omega) ⟨rows, ∅, fun _ => [], fun _ _ => 0⟩ rfl).trans ?_)
      rw [show (148 + j) / 4 = 37 + j / 4 by omega, show (148 + j) % 4 = j % 4 by omega]
    · refine val _ _ ?_
      rw [prime_eq, power_eq _ _ _ _ _ (by unfold exponent; rcases hl with e | e <;> rw [e] <;> split_ifs <;> omega),
        Nat.cast_one, one_mul]
      rfl
    · exact val _ _ (column_eq h π hy (j := j - 128 - S.np) (by omega) ⟨rows, ∅, fun _ => [], fun _ _ => 0⟩ rfl)

/-- What the proof needs of a tree: its digests by height and index. -/
structure Grown (S : Shape) (rows : ℕ → ℕ → ℕ → ℕ → ℤ) (s : Shown.sorts.Salt) (D : ℕ → ℕ → List K) : Prop where
  leaf : ∀ i, D 0 i = Built.hashed limbs s 1 S.dom ((List.range S.m0).map (item S rows 0 i) ++ (List.range S.m1).map (item S rows 1 i))
  node : ∀ d i, D (d + 1) i = Built.hashed limbs s 1 (S.dom + 1) ((List.range 4).flatMap fun j => D d (4 * i + j))

variable {s : Shown.sorts.Salt} {D : ℕ → ℕ → List K} (h : Hold R n rows)
  (hS : (S.ln = 6 ∨ S.ln = 8) ∧ S.np ≤ 44 ∧ S.m0 ≤ 160 ∧ S.m1 ≤ 160 ∧ 0x29 < S.dom) (hs : ∀ i : Fin 7, s i = wd (salt.getD i 0))
  (hD : Grown S rows s D)
include h hS hs hD

theorem low_eq {k k'} (hk : k.2 = columns R n 0 k.1) (hk' : k'.2 = columns R n 1 k'.1) : ∀ d i,
    D d i = (low S R n salt k k' d i).map wd
  | 0, i => by
    rw [low, ← hash_eq hs 1 (by omega), List.map_append, hD.leaf, ← half_eq h hS.1 hS.2.1 0 hk i hS.2.2.1,
      ← half_eq h hS.1 hS.2.1 1 hk' i hS.2.2.2.1]
    rfl
  | d + 1, i => by
    rw [low, ← hash_eq hs 1 (by omega), List.map_flatMap, hD.node]
    simp only [low_eq hk hk' d]
theorem high_eq : ∀ d i, D (d + 3) i = (high S R n salt d i).map wd
  | 0, i => by rw [high]; exact low_eq h hS hs hD (by rw [shared]) (by rw [shared]) 3 i
  | d + 1, i => by
    rw [high, spread_eq, ← List.flatMap_def, ite_self, ← hash_eq hs 1 (by omega), List.map_flatMap,
      show d + 1 + 3 = d + 3 + 1 from rfl, hD.node]
    simp only [high_eq d]
/-- **The root.** -/
theorem root_eq : Built.hashed limbs s 0 0x1d (S.pre.map wd ++ (List.range 16).flatMap (D 9)) = (root S R n salt).map wd := by
  rw [root, ← hash_eq hs 0 (by decide), List.map_append, spread_eq, ← List.flatMap_def, List.map_flatMap]
  simp only [← high_eq h hS hs hD]

end Aggregate.Honest.Reg.Pair
