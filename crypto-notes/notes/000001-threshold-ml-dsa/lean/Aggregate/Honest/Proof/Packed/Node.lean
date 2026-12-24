import Aggregate.Honest.Proof.Packed.Hash
import Aggregate.Honest.Proof.Packed.Leaf
import Aggregate.Honest.Proof.Packed.Turn

/-! # The tests on nodes give the digests of the tree -/

namespace Aggregate.Honest.Packed
open Finset Aggregate.Honest.Reg

variable (salt : List UInt64) (dom : ℕ)

/-- The digests at height 2 d over the digests f. -/
def tower (f : ℕ → List UInt64) : ℕ → ℕ → List UInt64
  | 0, i => f i
  | d + 1, i => Reg.hash salt 1 dom ((List.range 4).flatMap fun j => tower f d (4 * i + j))
/-- The seven words in a number. -/
def digest (v : ℕ) : List UInt64 := (List.range 7).map fun l => (dig 64 v l).toUInt64

variable {salt dom}
theorem tower_add (f : ℕ → List UInt64) (e : ℕ) : ∀ d c i,
    tower salt dom (fun x => tower salt dom f e (4 ^ d * c + x)) d i = tower salt dom f (e + d) (c + i)
  | 0, c, i => by simp [tower]
  | d + 1, c, i => by
    rw [tower, ← add_assoc, tower, pow_succ, mul_assoc]
    simp only [tower_add f e d, mul_add, add_assoc]
theorem tower_congr {f g : ℕ → List UInt64} : ∀ d i, (∀ x < 4 ^ d, f (4 ^ d * i + x) = g (4 ^ d * i + x)) →
    tower salt dom f d i = tower salt dom g d i
  | 0, i, h => by simpa [tower] using h
  | d + 1, i, h => congrArg _ (List.flatMap_congr fun j hj => tower_congr d _ fun x hx => by
      have : 4 ^ d * j ≤ 4 ^ d * 3 := Nat.mul_le_mul_left _ (by have := List.mem_range.1 hj; omega)
      have := h (4 ^ d * j + x) (by rw [pow_succ]; omega)
      rwa [show 4 ^ (d + 1) * i + (4 ^ d * j + x) = 4 ^ d * (4 * i + j) + x by ring] at this)

theorem level_spec {n : ℕ} {D k} (l : D.length = 7) (h : levelK false (salt.map (·.toNat)) dom n D k = true) : ∃ D', k D' = true ∧
    ∀ p < n, D'.map (ln p) = Reg.hash salt 1 dom ((List.range 4).flatMap fun j => D.map (ln (p + n * j))) := by
  rw [levelK, now_eq, now_eq] at h
  have len : ([0, 1, 2, 3].flatMap fun j => D.map fun x => Nat.land (Nat.shiftRight x (128 * n * j)) (rep 128 18446744073709551615 n)).length = 28 := by
    simp [l]
  obtain ⟨D', a, b⟩ := (masks n).hash (z := false) salt dom _ ⟨by norm_num, len.ge⟩ k fun i _ j hj _ => by
    rw [List.getD_eq_default _ _ (by omega), ln_zero]
  refine ⟨D', a ▸ h, fun p hp => ?_⟩
  rw [b p hp, List.take_of_length_le len.le, List.map_flatMap]
  refine congrArg _ (List.flatMap_congr fun j _ => ?_)
  rw [List.map_map]
  refine List.map_congr_left fun x _ => ?_
  rw [Function.comp, ln_and, (masks n).ln_low hp, ln, mul_assoc, Nat.shiftRight_eq, dig_right]
  simp [ln]

theorem up_spec {f : ℕ → List UInt64} {v : ℕ} {D} (hD : ∀ p < 256, D.map (ln p) = f (place p)) (l : D.length = 7)
    (h : upK (salt.map (·.toNat)) dom v D = true) : tower salt dom f 4 0 = digest v := by
  have seven : ∀ {D : List ℕ} {w}, D.map (ln 0) = Reg.hash salt 1 dom w → D.length = 7 := fun e => by
    simpa [Reg.hash] using congrArg List.length e
  have step : ∀ {n d : ℕ} {D k} (g g' : ℕ → ℕ), 0 < n → D.length = 7 → levelK false (salt.map (·.toNat)) dom n D k = true →
      (∀ p < 4 * n, D.map (ln p) = tower salt dom f d (g p)) → (∀ p < n, ∀ j < 4, g (p + n * j) = 4 * g' p + j) →
      ∃ D', k D' = true ∧ D'.length = 7 ∧ ∀ p < n, D'.map (ln p) = tower salt dom f (d + 1) (g' p) := by
    intro n d D k g g' hn l h a b
    obtain ⟨D', c, e⟩ := level_spec l h
    refine ⟨D', c, seven (e 0 hn), fun p hp => (e p hp).trans (congrArg _ (List.flatMap_congr fun j hj => ?_))⟩
    have := List.mem_range.1 hj
    have le : n * j ≤ n * 3 := Nat.mul_le_mul_left _ (by omega)
    rw [a _ (by omega), b p hp j this]
  rw [upK] at h
  obtain ⟨d1, h, l, a⟩ := step (n := 64) (d := 0) place turned (by norm_num) l h hD (by decide +kernel)
  obtain ⟨d2, h, l, a⟩ := step (n := 16) turned (fun p => 4 * (p % 4) + p / 4) (by norm_num) l h a (by decide +kernel)
  obtain ⟨d3, h, l, a⟩ := step (n := 4) _ id (by norm_num) l h a (by decide +kernel)
  obtain ⟨d4, h, l, a⟩ := step (n := 1) _ id (by norm_num) l h a (by decide +kernel)
  have pack : ∀ (D : List ℕ) i, dig 64 (D.foldr (fun x r => Nat.add (Nat.mod x 18446744073709551616) (Nat.shiftLeft r 64)) 0) i =
      D.getD i 0 % 2 ^ 64 := fun D => by
    induction D with
    | nil => simp [dig_eq]
    | cons x D ih =>
      intro i
      refine (dig_cons (Nat.mod_lt x (by norm_num)) _ i).trans ?_
      cases i
      exacts [rfl, ih _]
  rw [← Nat.eq_of_beq_eq_true h, digest]
  refine (a 0 one_pos).symm.trans (List.ext_getElem (by simp [l]) fun i h1 h2 => ?_)
  simp only [List.getElem_map, List.getElem_range, pack, ln, dig_zero]
  rw [List.getD_eq_getElem _ _ (by simpa using h1)]
  exact UInt64.toNat_inj.1 (by simp)

theorem block_spec {f : ℕ → ℕ} {v : ℕ} (h : blockK (salt.map (·.toNat)) dom f v = true) :
    tower salt dom (fun i => digest (f i)) 4 0 = digest v := by
  rw [blockK, keep_eq] at h
  refine up_spec (fun p hp => ?_) (by simp) h
  rw [List.map_map, digest, List.range_eq_range']
  refine List.map_congr_left fun l _ => ?_
  have one : ∀ i, ∑ j ∈ range 256, (if i = 0 + j then dig 64 (f (place (0 + j))) l else 0) =
      if i < 256 then dig 64 (f (place i)) l else 0 := fun i => by simp [eq_comm]
  rw [Function.comp, ln, sumK_eq]
  simp only [Nat.shiftLeft_eq']
  rw [has_sum _ (fun j _ => has_one ((dig_lt _ _ _).trans (by norm_num)) _) fun i => (one i).trans_lt (by
    split_ifs
    exacts [(dig_lt _ _ _).trans (by norm_num), by norm_num])]
  simp only [one, if_pos hp]

theorem weave_get : ∀ {a b c d : List ℕ}, b.length = a.length → c.length = a.length → d.length = a.length →
    (weave a b c d).length = 4 * a.length ∧ ∀ r, (weave a b c d).getD (4 * r) 0 = a.getD r 0 ∧ (weave a b c d).getD (4 * r + 1) 0 = b.getD r 0 ∧
      (weave a b c d).getD (4 * r + 2) 0 = c.getD r 0 ∧ (weave a b c d).getD (4 * r + 3) 0 = d.getD r 0
  | [], [], [], [], _, _, _ => ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  | x :: a, y :: b, z :: c, w :: d, h1, h2, h3 => by
    obtain ⟨l, g⟩ := weave_get (a := a) (b := b) (c := c) (d := d) (by simpa using h1) (by simpa using h2) (by simpa using h3)
    rw [show weave (x :: a) (y :: b) (z :: c) (w :: d) = x :: y :: z :: w :: weave a b c d from rfl]
    refine ⟨by simp [l]; omega, fun r => ?_⟩
    cases r
    exacts [⟨rfl, rfl, rfl, rfl⟩, g _]

theorem beside {x y s : ℕ} {f g : ℕ → ℕ} (hx : Has 128 x fun i => if i < s then f i else 0) (hy : Has 128 y g) (hf : ∀ i, f i < 2 ^ 128) :
    Has 128 (Nat.add x (Nat.shiftLeft y (128 * s))) fun i => if i < s then f i else g (i - s) := by
  have a : Has 128 (y <<< (128 * s)) fun i => if i < s then 0 else g (i - s) := fun i => by rw [dig_left, hy]
  refine (hx.add a fun i => ?_).cast fun i => by split_ifs <;> simp
  split_ifs
  exacts [hf i, by rw [zero_add, ← hy]; exact dig_lt _ _ _]

variable {K : Kind} {R : Rows} {F : Form} {H0 H1 : Half}

/-- The digest of leaf i. -/
def hashed (K : Kind) (R : Rows) (n m0 m1 : ℕ) (salt : List UInt64) (dom i : ℕ) : List UInt64 :=
  Reg.hash salt 1 dom (leaf K R n 0 i m0 ++ leaf K R n 1 i m1)

theorem node_spec (g0 : Fits K R 0 F H0) (g1 : Fits K R 1 F H1) {b v : ℕ} (pos : 0 < H0.words)
    (h : nodeK F H0 H1 (salt.map (·.toNat)) dom b v = true) :
    tower salt (dom + 1) (hashed K R F.n H0.words H1.words salt dom) 4 b = digest v := by
  have hm := (masks 256).low
  have ht := has_rep (c := 128) (v := 2251799813685247) (by norm_num) 256
  have s0 := g0.sizes.2.2.2.2.1
  have s1 := g1.sizes.2.2.2.2.1
  simp only [nodeK, now_eq] at h
  generalize rep 128 2251799813685247 256 = t at h ht
  let word (h i w : ℕ) := value K R F.n h i (2 * w) + 2 ^ 32 * value K R F.n h i (2 * w + 1)
  let all (i w : ℕ) := if w < H0.words then word 0 i w else if w - H0.words < H1.words then word 1 i (w - H0.words) else 0
  have small : ∀ h i w, prime h < 2 ^ 23 → word h i w < 2 ^ 64 := fun h i w q => by
    have : ∀ v, value K R F.n h i v < 2 ^ 23 := fun v => by
      have p : 0 < prime h := by unfold prime; split_ifs <;> norm_num
      simp only [value]; split_ifs <;> exact (Nat.mod_lt _ p).trans q
    have a := this (2 * w)
    have b := this (2 * w + 1)
    simp only [word]; omega
  have group : ∀ g, ∀ k : List ℕ → Bool, (columnsK false F H0 (rep 128 18446744073709551615 256) t (point 0 (64 * (4 * b + g))) fun c =>
      keep false (wordsK H0 (rep 128 18446744073709551615 256) t (point 0 (64 * (4 * b + g))) c) 64 0 fun a =>
      columnsK false F H1 (rep 128 18446744073709551615 256) t (point 1 (64 * (4 * b + g))) fun c =>
      keep false (wordsK H1 (rep 128 18446744073709551615 256) t (point 1 (64 * (4 * b + g))) c) 64 0 fun e =>
      both false (fun x y => Nat.add x (Nat.shiftLeft y (128 * H0.words))) a e k) = true →
      ∃ l, k l = true ∧ l.length = 64 ∧ ∀ r < 64, Has 128 (l.getD r 0) (all (64 * (4 * b + g) + turned r)) := fun g k h => by
    obtain ⟨c, h, lc, hc⟩ := columns_spec g0 hm ht h
    rw [keep_eq] at h
    obtain ⟨c', h, lc', hc'⟩ := columns_spec g1 hm ht h
    rw [keep_eq] at h
    refine ⟨_, (both_eq h).2, by simp, fun r hr => ?_⟩
    rw [getD_zip _ (by simpa using hr) (by simpa using hr), List.getD_eq_getElem _ _ (by simpa using hr), List.getD_eq_getElem _ _ (by simpa using hr)]
    simp only [List.getElem_map, List.getElem_range', zero_add, one_mul]
    exact beside (words_spec g0 hm ht hr lc hc) (words_spec g1 hm ht hr lc' hc') fun i => (small 0 _ i (by decide)).trans (by norm_num)
  obtain ⟨l0, h, e0, a0⟩ := group 0 _ h
  obtain ⟨l1, h, e1, a1⟩ := group 1 _ h
  obtain ⟨l2, h, e2, a2⟩ := group 2 _ h
  obtain ⟨l3, h, e3, a3⟩ := group 3 _ h
  obtain ⟨lw, w⟩ := weave_get (a := l0) (b := l1) (c := l2) (d := l3) (by omega) (by omega) (by omega)
  have woven : ∀ p < 256, Has 128 ((weave l0 l1 l2 l3).getD p 0) (all (256 * b + place p)) := fun p hp => by
    have r : p / 4 < 64 := by omega
    have e : ∀ g, p % 4 = g → 256 * b + place p = 64 * (4 * b + g) + turned (p / 4) := fun g e => by unfold place turned; omega
    obtain c | c | c | c : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
    · rw [e 0 c, show p = 4 * (p / 4) by omega, (w _).1]; simpa using a0 _ r
    · rw [e 1 c, show p = 4 * (p / 4) + 1 by omega, (w _).2.1, show (4 * (p / 4) + 1) / 4 = p / 4 by omega]; exact a1 _ r
    · rw [e 2 c, show p = 4 * (p / 4) + 2 by omega, (w _).2.2.1, show (4 * (p / 4) + 2) / 4 = p / 4 by omega]; exact a2 _ r
    · rw [e 3 c, show p = 4 * (p / 4) + 3 by omega, (w _).2.2.2, show (4 * (p / 4) + 3) / 4 = p / 4 by omega]; exact a3 _ r
  obtain ⟨x, h, lx, hx⟩ := turn_spec 8 le_rfl _ _ (by omega) h
  have msg : ∀ p < 256, ∀ j, ln p ((x ++ x.map (Nat.shiftRight · (128 * 256))).getD j 0) = (all (256 * b + place p) j).toUInt64 := fun p hp j => by
    by_cases c : j < 256
    · rw [List.getD_append _ _ _ _ (by omega), ln, hx j c p (by omega), show p % 2 ^ 8 = p by omega, woven p hp,
        show p / 2 ^ 8 * 2 ^ 8 + j = j by omega]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    by_cases c' : j < 512
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, ln, Nat.shiftRight_eq, dig_right, ← List.getD_eq_getElem _ 0,
        hx _ (by omega) _ (by omega), show (p + 256) % 2 ^ 8 = p by omega, woven p hp,
        show (p + 256) / 2 ^ 8 * 2 ^ 8 + (j - x.length) = j by omega]
    · rw [List.getD_eq_default _ _ (by simp; omega), ln_zero]
      simp only [all]; rw [if_neg (by omega), if_neg (by omega)]; rfl
  obtain ⟨D, a, hD⟩ := (masks 256).hash (z := false) salt dom (len := H0.words + H1.words) (x ++ x.map (Nat.shiftRight · (128 * 256)))
    ⟨by omega, by simp; omega⟩ _ fun p hp j hj _ => by
      rw [msg p hp]; simp only [all]; rw [if_neg (by omega), if_neg (by omega)]; rfl
  have leaves : ∀ p < 256, D.map (ln p) = hashed K R F.n H0.words H1.words salt dom (4 ^ 4 * b + place p) := fun p hp => by
    refine (hD p hp).trans (congrArg _ (List.ext_getElem (by simp [leaf]; omega) fun j h1 h2 => ?_))
    rw [List.getElem_map, List.getElem_take, ← List.getD_eq_getElem _ 0, msg p hp, List.getElem_append]
    simp only [leaf, List.length_append, List.length_map, List.length_range, List.getElem_map, List.getElem_range, all, word] at h2 ⊢
    split_ifs <;> first | rfl | omega
  have := up_spec (f := fun i => tower salt (dom + 1) (hashed K R F.n H0.words H1.words salt dom) 0 (4 ^ 4 * b + i)) leaves
    (by simpa [hashed, Reg.hash] using congrArg List.length (leaves 0 (by norm_num))) (a ▸ h)
  rwa [tower_add] at this

end Aggregate.Honest.Packed
