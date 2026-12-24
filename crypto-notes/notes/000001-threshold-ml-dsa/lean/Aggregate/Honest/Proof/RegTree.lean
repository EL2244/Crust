import Aggregate.Circuit.Statement.Fidelity.Instance
import Aggregate.Honest.Proof.RegHash
open Aggregate.Iop.Inner

/-! # The tree on machine words is the tree of registration -/

open Finset Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.Fields
open Aggregate.Iop.Mod.Fidelity.End (node descriptor dom doms)

namespace Aggregate.Honest.Reg

theorem mul_eq (a b : ℕ) : mul a b = a * b := by
  rw [mul]
  split_ifs with h
  · have := Nat.mul_lt_mul'' h.1 h.2
    simp only [UInt64.toNat_mul, Nat.toUInt64_eq, UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (a := a) (by omega), Nat.mod_eq_of_lt (a := b) (by omega), Nat.mod_eq_of_lt (by omega)]
  · rfl

theorem total_eq (f : ℕ → ℕ) : ∀ n t, total f n t = t + ∑ k ∈ range n, f k
  | 0, t => by simp [total]
  | n + 1, t => by rw [total, total_eq f n, sum_range_succ]; ring

theorem power_eq (q : ℕ) : ∀ f r b e, e < 2 ^ f → ((power q f r b e : ℕ) : ZMod q) = r * b ^ e
  | 0, r, b, e, h => by obtain rfl : e = 0 := by omega
                        simp [power]
  | f + 1, r, b, e, h => by
    simp only [power, mul_eq]
    split_ifs with h0 h1
    · simp [h0]
    · rw [power_eq q f _ _ _ (by omega), ZMod.natCast_mod, ZMod.natCast_mod]
      conv_rhs => rw [show e = 2 * (e / 2) + 1 by omega]
      push_cast; ring
    · rw [power_eq q f _ _ _ (by omega), ZMod.natCast_mod]
      conv_rhs => rw [show e = 2 * (e / 2) by omega]
      push_cast; ring

theorem powers_eq (q x : ℕ) : ∀ (n p : ℕ) (a : Array ℕ), (p : ZMod q) = x ^ a.size → (∀ k < a.size, (a.getD k 0 : ZMod q) = x ^ k) →
    ∀ k < a.size + n, ((powers q x n p a).getD k 0 : ZMod q) = x ^ k
  | 0, _, _, _, h => h
  | n + 1, p, a, hp, h => fun k hk => powers_eq q x n _ _ (by rw [mul_eq, ZMod.natCast_mod, Array.size_push, pow_succ, ← hp]; simp)
      (fun j hj => by
        rw [Array.size_push] at hj
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_push]
        split_ifs with e
        · rw [e]; exact hp
        · rw [← Array.getD_eq_getD_getElem?]; exact h j (by omega)) k (by rw [Array.size_push]; omega)
theorem powers_get (q x n : ℕ) {k : ℕ} (hk : k < n) : ((powers q x n 1 #[]).getD k 0 : ZMod q) = x ^ k :=
  powers_eq q x n 1 #[] (by simp) (by simp) k (by simpa using hk)

theorem prime_eq (π : Fin 2) : prime π = Inner.prime π := by fin_cases π <;> rfl

theorem point_eq (π : Fin 2) (i : ℕ) : ((point π i : ℕ) : ZMod (Inner.prime π)) =
    regPoint π (i / 2 ^ 9 % 512, i / 2 ^ (9 + 9) * 2 ^ 9 + i % 2 ^ 9) := by
  have b : ∀ y : ℕ, ∑ b ∈ range 13, (if y.testBit b then 2 ^ (12 - b) else 0) ≤ 8191 := fun y =>
    (sum_le_sum (g := fun b => 2 ^ (12 - b)) fun b _ => by split_ifs <;> simp).trans (by decide)
  rw [point, prime_eq, total_eq, zero_add, power_eq, Nat.cast_one, one_mul, regPoint, brv13]
  · fin_cases π <;> rfl
  · have := Nat.mul_le_mul (b (i / 2 ^ 18 * 2 ^ 9 + i % 2 ^ 9)) (show (Inner.prime π - 1) / 8192 ≤ 1023 by fin_cases π <;> decide)
    omega

variable {R : Rows} {n : ℕ} {rows : ℕ → ℕ → ℕ → ℕ → ℤ}

/-- The arrays hold the rows, and all offsets from n on have the rows of offset n. -/
def Hold (R : Rows) (n : ℕ) (rows : ℕ → ℕ → ℕ → ℕ → ℤ) : Prop := n ≤ 256 ∧ ∀ π : Fin 2, ∀ i < 256, ∀ c < 73, ∀ u < 256,
  (rows π i c u : ZMod (Inner.prime π)) = (R.at π (min i n) c u : ℕ)

theorem column_eq (h : Hold R n rows) (π : Fin 2) {z y : ℕ} (hy : (y : ZMod (Inner.prime π)) = z ^ 64) {j : ℕ} (hj : j < 292)
    (l : Decode.InnerStmt) (hl : l.R = rows) :
    ((total (fun k => ((columns R n π y).getD j #[]).getD k 0 * (powers (prime π) z 64 1 #[]).getD k 0) 64 0 : ℕ) :
      ZMod (Inner.prime π)) = keyCol l 8 π z (j / 4) (j % 4) := by
  rw [total_eq, zero_add, keyCol, sum_comm, Nat.cast_sum, hl]
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range.1 hk
  have hn := h.1
  have row := fun i hi => h.2 π i hi (j / 4) (by omega) (64 * (j % 4) + k) (by omega)
  rw [Nat.cast_mul, prime_eq, powers_get _ _ _ hk]
  simp only [columns, mul_eq, Array.getD_eq_getD_getElem? (xs := Array.ofFn _), Array.getElem?_ofFn, hj, hk, dif_pos, Option.getD_some,
    prime_eq, ZMod.natCast_mod, total_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, zero_add]
  rw [show range (2 ^ 8) = range (n + (256 - n)) by congr 1; omega, sum_range_add, add_comm, add_mul, sum_mul, sum_mul, sum_mul]
  refine congrArg₂ _ (sum_congr rfl fun s hs => ?_) (sum_congr rfl fun s hs => ?_) <;> have := mem_range.1 hs
  · rw [powers_get _ _ _ (by omega), row s (by omega), min_eq_left this.le, hy]; ring
  · rw [powers_get _ _ _ (by omega), row _ (by omega), min_eq_right (by omega), hy]; ring

theorem wordOf_eq (x : ℕ) : wordOf β x = word x := by
  rw [word_eq_sum, wordOf]
  exact sum_congr rfl fun z _ => by split_ifs <;> simp

theorem half_eq (h : Hold R n rows) (π : Fin 2) {k} (hk : k.2 = columns R n π k.1) (i : ℕ) {m : ℕ}
    (hm : 2 * m ≤ (if π = 0 then 148 + 144 else 144) + 44) : (half R n k π i m).map wd = (List.range m).map
      (Mod.leafItem Mod.pinned β ⟨rows, ∅, fun _ => [], 0⟩ 8 π (i / 2 ^ 9 % 512, i / 2 ^ (9 + 9) * 2 ^ 9 + i % 2 ^ 9)) := by
  have : NeZero (Inner.prime π) := ⟨by fin_cases π <;> decide⟩
  have hy : ((power (prime π) 24 1 (point π i) 64 : ℕ) : ZMod (Inner.prime π)) = (point π i : ℕ) ^ 64 := by
    rw [prime_eq, power_eq _ _ _ _ _ (by norm_num)]; simp
  have e : (if power (prime π) 24 1 (point π i) 64 = k.1 then k.2 else columns R n π (power (prime π) 24 1 (point π i) 64)) =
      columns R n π (power (prime π) 24 1 (point π i) 64) := by
    split_ifs with a
    exacts [by rw [hk, a], rfl]
  have m' : 2 * m ≤ 336 := hm.trans (by split_ifs <;> omega)
  simp only [half, e, words, mul_eq, List.map_map]
  refine List.map_congr_left fun w hw => ?_
  have hw := List.mem_range.1 hw
  have val : ∀ (a : ℕ) (b : ZMod (Inner.prime π)), (a : ZMod (Inner.prime π)) = b → b.val = a % prime π := fun a b e => by
    rw [← e, ZMod.val_natCast, prime_eq]
  let dot (j : ℕ) := total (fun k => ((columns R n π (power (prime π) 24 1 (point π i) 64)).getD j #[]).getD k 0 *
    (powers (prime π) (point π i) 64 1 #[]).getD k 0) 64 0 % prime π
  have value : ∀ j < 336, (Mod.leafVal Mod.pinned ⟨rows, ∅, fun _ => [], 0⟩ 8 π (point π i : ℕ) j).val = if j < 144 then
      dot (148 + j) else if j < 188 then power (prime π) 24 1 (point π i) (exponent (j - 144)) % prime π else dot (j - 188) := by
    intro j hj
    change (if j < 144 then _ else if j < 188 then _ else _ : ZMod _).val = _
    split_ifs with a b
    · refine val _ _ ((column_eq h π hy (j := 148 + j) (by omega) ⟨rows, ∅, fun _ => [], 0⟩ rfl).trans ?_)
      rw [show (148 + j) / 4 = 37 + j / 4 by omega, show (148 + j) % 4 = j % 4 by omega]
    · refine val _ _ ?_
      rw [prime_eq, power_eq _ _ _ _ _ (by unfold exponent; split_ifs <;> omega), Nat.cast_one, one_mul]
      exact congrArg _ (by simp [exponent, powExp, show Mod.pinned.cols = 144 from rfl, Nat.sub_sub])
    · refine val _ _ ((column_eq h π hy (j := j - 188) (by omega) ⟨rows, ∅, fun _ => [], 0⟩ rfl).trans ?_)
      rw [show j - Mod.pinned.cols - np 8 = j - 188 from Nat.sub_sub j 144 44]
  rw [Function.comp, wd_toUInt64, Mod.leafItem]
  refine ((if_pos (lt_of_lt_of_le (by omega : 2 * w < 2 * m) hm)).trans ?_).symm
  rw [wordOf_eq, ← point_eq, value _ (by omega), value _ (by omega)]

variable {T : Built.Tree} {salt : List UInt64}

theorem low_eq (hx : T.x.pins = pins8) (h : Hold R n T.rows) (hs : ∀ i : Fin 7, T.salt i = wd (salt.getD i 0)) {k k'}
    (hk : k.2 = columns R n 0 k.1) (hk' : k'.2 = columns R n 1 k'.1) : ∀ d i,
    Built.hashed limbs T.salt 1 (dom T (List.replicate d 2)) (node limbs T (List.replicate d 2) i) =
      (low R n salt k k' d i).map wd
  | 0, i => by
    rw [low, ← hash_eq hs 1 (by decide), List.map_append, show half R n k 0 i 168 = half R n k (0 : Fin 2) i 168 from rfl,
      show half R n k' 1 i 94 = half R n k' (1 : Fin 2) i 94 from rfl, half_eq h 0 hk i (by decide), half_eq h 1 hk' i (by decide)]
    simp only [List.replicate, node, Mod.Fidelity.End.leaf, dom, hx, if_true]
    rfl
  | d + 1, i => by
    rw [low, ← hash_eq hs 1 (by decide), List.map_flatMap]
    simp only [← low_eq hx h hs hk hk' d, List.replicate_succ, node]
    rw [dom, if_neg (List.cons_ne_nil _ _), hx]
    rfl

theorem spread_eq {α β : Type} (f : α → β) (l : List α) : spread f l = l.map f := by
  rw [spread, List.map_map]; rfl

theorem high_eq (hx : T.x.pins = pins8) (h : Hold R n T.rows) (hs : ∀ i : Fin 7, T.salt i = wd (salt.getD i 0)) : ∀ d i,
    Built.hashed limbs T.salt 1 (dom T (List.replicate (d + 3) 2)) (node limbs T (List.replicate (d + 3) 2) i) =
      (high R n salt d i).map wd
  | 0, i => by rw [high]; exact low_eq hx h hs (by rw [shared]) (by rw [shared]) 3 i
  | d + 1, i => by
    rw [high, spread_eq, ← List.flatMap_def, ite_self, ← hash_eq hs 1 (by decide), List.map_flatMap]
    simp only [← high_eq hx h hs d, show d + 1 + 3 = d + 3 + 1 from rfl, List.replicate_succ (n := d + 3), node]
    rw [dom, if_neg (List.cons_ne_nil _ _), hx]
    rfl

/-- **The root.** -/
theorem root_eq (hx : T.x.pins = pins8) (hc : T.x.c.descPre = [8, 3, 8, 512, 25, 19, 4, 2, 1]) (h : Hold R n T.rows)
    (hs : ∀ i : Fin 7, T.salt i = wd (salt.getD i 0)) :
    Built.hashed limbs T.salt 0 0x1d (Shown.input (descriptor limbs T n)).1 = (root R n salt).map wd := by
  have st : T.steps = List.replicate (6 + 3) 2 := by rw [Built.Tree.steps, hx]; rfl
  have e : descriptor limbs T n = ([8, 3, 8, 512, 25, 19, 4, 2, 1, n.toUInt64] ++
      (spread (high R n salt 6) (List.range 16)).flatten).map wd := by
    rw [descriptor, hc, hx, st, spread_eq, ← List.flatMap_def, List.map_append, List.map_flatMap]
    simp only [high_eq hx h hs, List.map_cons, List.map_nil, List.cons_append, List.nil_append, wd_toUInt64]
    rfl
  have len : (descriptor limbs T n).length < 2 ^ 24 := by
    simp [descriptor, hc, hx, Built.hashed, List.length_flatMap, pins8]
  rw [Shown.input, dif_pos len]
  dsimp only
  rw [e, root, hash_eq hs 0 (by decide)]

end Aggregate.Honest.Reg
