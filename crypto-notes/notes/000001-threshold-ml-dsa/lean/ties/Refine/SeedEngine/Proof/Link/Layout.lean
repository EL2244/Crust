import Refine.SeedEngine.Statement.Link
import Refine.SeedEngine.Proof.Plan
import Refine.SeedEngine.Proof.Link.Math
/-! # The places of the leaves -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
variable {P : Plan} {d : Dealer} {y : Linked} {χ : ℕ → Expo}

theorem flat_get {α β : Type} (l : List α) (f : α → List β) {j x : ℕ} (hj : j < l.length) (hx : x < (f l[j]).length) :
    (l.flatMap f)[((l.take j).map fun a => (f a).length).sum + x]? = (f l[j])[x]? := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    cases j with
    | zero => simpa using List.getElem?_append_left hx
    | succ j =>
      have := ih (j := j) (by simpa using hj) (by simpa using hx)
      simpa [List.getElem?_append_right, Nat.add_assoc] using this
theorem sum_take_succ {α : Type} (l : List α) (f : α → ℕ) {j : ℕ} (hj : j < l.length) :
    ((l.take (j + 1)).map f).sum = ((l.take j).map f).sum + f l[j] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, List.map_append, List.sum_append]; simp
theorem sum_take_le {α : Type} (l : List α) (f : α → ℕ) (j : ℕ) : ((l.take j).map f).sum ≤ (l.map f).sum := by
  conv_rhs => rw [← List.take_append_drop j l, List.map_append, List.sum_append]
  omega
theorem sum_take_mono {α : Type} (l : List α) (f : α → ℕ) {i j : ℕ} (h : i ≤ j) : ((l.take i).map f).sum ≤ ((l.take j).map f).sum := by
  have := sum_take_le (l.take j) f i
  rwa [List.take_take, min_eq_left h] at this

/-- The vector of numbers at place l of a dealer's list. -/
def numAt (d : Dealer) (l : ℕ) : ℕ := (d.numbers.val[l]!).val
/-- The words of one wire of vector n, its wires, and the wire and weight number i. -/
def wordsN (P : Plan) (n : ℕ) : ℕ := ((numbersAt P n).count.val + 63) / 64
abbrev bitsN (P : Plan) (n : ℕ) : ℕ := (numbersAt P n).bits.val.length
def wireN (P : Plan) (n i : ℕ) : ℕ := ((numbersAt P n).bits.val[i]!).1.val
def weightN (P : Plan) (n i : ℕ) : ℕ := ((numbersAt P n).bits.val[i]!).2.val
/-- The first word of the leaves of the vector at place l. -/
def startAt (P : Plan) (d : Dealer) (l : ℕ) : ℕ := (((nats d.numbers.val).take l).map fun n => wordsN P n * bitsN P n).sum
/-- The first word after all numbers. -/
abbrev endN (P : Plan) (d : Dealer) : ℕ := startAt P d d.numbers.val.length

theorem nats_at {l : ℕ} (hl : l < d.numbers.val.length) : (nats d.numbers.val)[l]'(by simpa using hl) = numAt d l := by
  simp [nats, numAt, getElem!_pos d.numbers.val l hl]
theorem startAt_zero : startAt P d 0 = 0 := by simp [startAt]
theorem startAt_succ {l : ℕ} (hl : l < d.numbers.val.length) :
    startAt P d (l + 1) = startAt P d l + wordsN P (numAt d l) * bitsN P (numAt d l) := by
  rw [startAt, sum_take_succ _ _ (by simpa using hl), nats_at hl, startAt]
theorem startAt_mono {i j : ℕ} (h : i ≤ j) : startAt P d i ≤ startAt P d j := sum_take_mono _ _ h
theorem numAt_lt (h : DealerOk P d) {l : ℕ} (hl : l < d.numbers.val.length) : numAt d l < P.numbers.val.length := by
  rw [numAt, getElem!_pos d.numbers.val l hl]; exact h.numbers.2.2.1 _ (List.getElem_mem hl)
theorem numbersOk (h : LinkOk P) {n : ℕ} (hn : n < P.numbers.val.length) : NumbersOk P (numbersAt P n) := by
  rw [numbersAt, getElem!_pos P.numbers.val n hn]; exact h.numbers _ (List.getElem_mem hn)
theorem wireN_is (h : LinkOk P) {n i : ℕ} (hn : n < P.numbers.val.length) (hi : i < bitsN P n) :
    IsWire P (wireN P n i) .Bit (numbersAt P n).count.val := by
  rw [wireN, getElem!_pos _ i hi]; exact (numbersOk h hn).2.2.2.1 _ (List.getElem_mem hi)
theorem wireN_mem {l i : ℕ} (hl : l < d.numbers.val.length) (hi : i < bitsN P (numAt d l)) : wireN P (numAt d l) i ∈ numberWires P d := by
  refine List.mem_flatMap.2 ⟨_, nats_at hl ▸ List.getElem_mem _, List.mem_map.2 ⟨_, List.getElem_mem hi, ?_⟩⟩
  rw [wireN, getElem!_pos _ i hi]

theorem two_cases {m : ℕ} (h : m ≤ 1) : m = 0 ∨ m = 1 := by omega
theorem sums_modulus (hd : DealerOk P d) {u : Sums} (hu : u ∈ d.sums.val) :
    u.modulus.val ≤ 1 ∧ ∃ l ∈ nats d.numbers.val, (numbersAt P l).modulus.val = u.modulus.val := by
  have : u.modulus.val ∈ d.sums.val.map (·.modulus.val) := List.mem_map_of_mem hu
  rw [hd.moduli, List.mem_filter] at this
  exact ⟨by have := this.1; simp at this; omega, of_decide_eq_true this.2⟩
theorem sums_length (hd : DealerOk P d) : d.sums.val.length ≤ 2 := by
  have := congrArg List.length hd.moduli
  rw [List.length_map] at this
  exact this ▸ List.length_filter_le _ _
theorem nats_lt (hd : DealerOk P d) {n : ℕ} (hn : n ∈ nats d.numbers.val) : n < P.numbers.val.length := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hn
  exact hd.numbers.2.2.1 a ha
theorem sums_pos (h : LinkOk P) (hd : DealerOk P d) : 0 < d.sums.val.length := by
  have h0 := List.length_pos_of_ne_nil hd.numbers.1
  have hm : numAt d 0 ∈ nats d.numbers.val := nats_at h0 ▸ List.getElem_mem _
  have : (numbersAt P (numAt d 0)).modulus.val ∈ d.sums.val.map (·.modulus.val) := by
    rw [hd.moduli, List.mem_filter]
    exact ⟨by have := (numbersOk h (nats_lt hd hm)).1; simp; omega, decide_eq_true ⟨_, hm, rfl⟩⟩
  simpa using List.length_pos_of_mem this
theorem moduli_bounds : 1 ≤ moduli P ∧ moduli P ≤ 2 := by unfold moduli; split <;> omega
/-- The second coin gives exponents for the modulus of each vector of numbers, and so for that of all sums. -/
theorem number_moduli (h : LinkOk P) {n : ℕ} (hn : n < P.numbers.val.length) : (numbersAt P n).modulus.val < moduli P := by
  obtain ⟨a, -, -, -, -, b⟩ := numbersOk h hn
  have := moduli_bounds (P := P)
  rcases two_cases a with c | c
  · omega
  · rw [moduli, if_pos, c]
    · omega
    · split at b
      · exact ⟨_, b.1, by rw [← b.2.2.2, c]; rfl⟩
      · omega
theorem sums_moduli (h : LinkOk P) (hd : DealerOk P d) {u : Sums} (hu : u ∈ d.sums.val) : u.modulus.val < moduli P := by
  obtain ⟨-, l, hl, e⟩ := sums_modulus hd hu
  exact e ▸ number_moduli h (nats_lt hd hl)
theorem sizes {m : ℕ} (h : m ≤ 1) : 9 ≤ sumCount m ∧ sumCount m ≤ 20 ∧ 10 ≤ widthN m ∧ widthN m ≤ 23 ∧ 31 ≤ widthK m ∧ widthK m ≤ 43 ∧
    1021 ≤ modValue m ∧ modValue m ≤ 8380417 ∧ modValue m ≤ 2 ^ widthN m := by
  rcases two_cases h with rfl | rfl <;> simp [sumCount, widthN, widthK, modValue, q]
theorem modValue_pos (m : ℕ) : 0 < modValue m := by unfold modValue; split <;> norm_num [q]

/-- The sums number k of a dealer. Added wire number j holds N or k of the sums j / 2: the wire, its lanes, exponents and first word. -/
def sumsAt (d : Dealer) (k : ℕ) : Sums := d.sums.val[k]!
def moreWire (d : Dealer) (j : ℕ) : ℕ := if j % 2 = 0 then (sumsAt d (j / 2)).nu_bits.val else (sumsAt d (j / 2)).quotients.val
def moreCount (d : Dealer) (j : ℕ) : ℕ := let m := (sumsAt d (j / 2)).modulus.val; (if j % 2 = 0 then widthN m else widthK m) * sumCount m
def moreEta (χ : ℕ → Expo) (d : Dealer) (j : ℕ) : ℕ → Expo :=
  if j % 2 = 0 then etaN (sumsAt d (j / 2)).modulus.val χ else etaK (sumsAt d (j / 2)).modulus.val χ
def moreAt (P : Plan) (d : Dealer) (j : ℕ) : ℕ := endN P d + ((List.range j).map fun i => (moreCount d i + 63) / 64).sum
theorem sumsAt_mem {k : ℕ} (h : k < d.sums.val.length) : sumsAt d k ∈ d.sums.val := by
  rw [sumsAt, getElem!_pos _ k h]; exact List.getElem_mem h
theorem moreAt_zero : moreAt P d 0 = endN P d := rfl
theorem moreAt_succ (j : ℕ) : moreAt P d (j + 1) = moreAt P d j + (moreCount d j + 63) / 64 := by
  simp [moreAt, List.range_succ, Nat.add_assoc]
theorem moreAt_mono {i j : ℕ} (h : i ≤ j) : moreAt P d i ≤ moreAt P d j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [moreAt_succ]; omega
theorem more_is (hd : DealerOk P d) {j : ℕ} (hj : j < 2 * d.sums.val.length) :
    IsWire P (moreWire d j) .Bit (moreCount d j) ∧ (node P (moreWire d j)).slot.val = 0 := by
  obtain ⟨-, -, a, b, c, e⟩ := hd.sums _ (sumsAt_mem (k := j / 2) (by omega))
  unfold moreWire moreCount
  split
  · exact ⟨a, c⟩
  · exact ⟨b, e⟩
theorem pairs_eq {α β : Type} [Inhabited α] (l : List α) (f g : α → β) :
    (l.flatMap fun u => [f u, g u]) = (List.range (2 * l.length)).map fun j => if j % 2 = 0 then f l[j / 2]! else g l[j / 2]! := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [List.flatMap_append, ih, List.length_append, List.length_singleton, Nat.mul_succ, List.range_succ, List.range_succ, List.map_append,
      List.map_append, List.append_assoc]
    congr 1
    · refine List.map_congr_left fun j hj => ?_
      have : j / 2 < l.length := by have := List.mem_range.1 hj; omega
      simp [List.getElem?_append_left this]
    · simp [show (2 * l.length + 1) % 2 = 1 by omega, show (2 * l.length + 1) / 2 = l.length by omega]
theorem leafWires_eq : leafWires P d = numberWires P d ++ (List.range (2 * d.sums.val.length)).map (moreWire d) := by
  rw [leafWires, pairs_eq]; rfl
theorem more_mem {j : ℕ} (hj : j < 2 * d.sums.val.length) : moreWire d j ∈ leafWires P d :=
  leafWires_eq ▸ List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hj))

/-- The leaves of one run. -/
def runCells (P : Plan) (r : ℕ × (ℕ → Expo)) : List (ℕ × ℕ × Expo) :=
  (List.range (64 * (((node P r.1).count.val + 63) / 64))).map fun i => (r.1, i, r.2 i)
def numCells (P : Plan) (y : Linked) (χ : ℕ → Expo) (n : ℕ) : List (ℕ × ℕ × Expo) :=
  (numbersAt P n).bits.val.flatMap fun b => runCells P (b.1.val, fun i => b.2.val * etaBase P y χ n i)
theorem cells_eq : leafCells P y χ d = (nats d.numbers.val).flatMap (numCells P y χ) ++
    (List.range (2 * d.sums.val.length)).flatMap fun j => runCells P (moreWire d j, moreEta χ d j) := by
  rw [leafCells, runs, pairs_eq, List.flatMap_append, List.flatMap_assoc, List.flatMap_map]
  congr 1
  · simp only [List.flatMap_map]; rfl
  · refine List.flatMap_congr fun j _ => ?_
    unfold moreWire moreEta
    split <;> rfl
theorem run_length (h : LinkOk P) {n : ℕ} (hn : n < P.numbers.val.length) {b} (hb : b ∈ (numbersAt P n).bits.val) (f : ℕ → Expo) :
    (runCells P (b.1.val, f)).length = 64 * wordsN P n := by
  simp [runCells, wordsN, ((numbersOk h hn).2.2.2.1 b hb).2.2]
theorem sum_const {α : Type} (l : List α) (f : α → ℕ) (c : ℕ) (h : ∀ a ∈ l, f a = c) : (l.map f).sum = l.length * c := by
  rw [List.map_congr_left h]; simp
theorem num_length (h : LinkOk P) {n : ℕ} (hn : n < P.numbers.val.length) : (numCells P y χ n).length = 64 * (wordsN P n * bitsN P n) := by
  rw [numCells, List.length_flatMap, sum_const _ _ _ fun b hb => run_length h hn hb _, bitsN]; ring
theorem nums_length (h : LinkOk P) (hd : DealerOk P d) (l : ℕ) :
    (((nats d.numbers.val).take l).map fun n => (numCells P y χ n).length).sum = 64 * startAt P d l := by
  rw [startAt, ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun n hn => num_length h ?_)
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hn)
  exact hd.numbers.2.2.1 a ha
theorem nums_all (h : LinkOk P) (hd : DealerOk P d) : ((nats d.numbers.val).flatMap (numCells P y χ)).length = 64 * endN P d := by
  rw [List.length_flatMap, ← nums_length (y := y) (χ := χ) h hd, List.take_of_length_le (by simp)]
theorem more_length (hd : DealerOk P d) {j : ℕ} (hj : j < 2 * d.sums.val.length) :
    (runCells P (moreWire d j, moreEta χ d j)).length = 64 * ((moreCount d j + 63) / 64) := by simp [runCells, (more_is hd hj).1.2.2]
theorem mores_length (hd : DealerOk P d) {j : ℕ} (hj : j ≤ 2 * d.sums.val.length) :
    64 * endN P d + ((List.range j).map fun j => (runCells P (moreWire d j, moreEta χ d j)).length).sum = 64 * moreAt P d j := by
  rw [moreAt, Nat.mul_add, ← List.sum_map_mul_left, List.map_congr_left fun i hi => more_length hd ((List.mem_range.1 hi).trans_le hj)]
theorem leafWords_eq (h : LinkOk P) (hd : DealerOk P d) : leafWords P d = moreAt P d (2 * d.sums.val.length) := by
  have e : ∀ l : List ℕ, (∀ n ∈ l, n < P.numbers.val.length) →
      ((l.flatMap fun n => (numbersAt P n).bits.val.map (·.1.val)).map fun w => ((node P w).count.val + 63) / 64).sum =
        (l.map fun n => wordsN P n * bitsN P n).sum := fun l hl => by
    induction l with
    | nil => rfl
    | cons n l ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih fun a ha => hl a (by simp [ha]), List.map_cons, List.sum_cons, List.map_map,
        sum_const _ _ (wordsN P n) fun b hb => by simp [wordsN, ((numbersOk h (hl n (by simp))).2.2.2.1 b hb).2.2], bitsN, Nat.mul_comm]
  rw [leafWords, leafWires_eq, List.map_append, List.sum_append, numberWires, e _ fun n hn => nats_lt hd hn, moreAt, endN, startAt,
    List.take_of_length_le (by simp), List.map_map]
  exact congrArg _ (congrArg _ (List.map_congr_left fun j hj => by simp [(more_is hd (List.mem_range.1 hj)).1.2.2]))
theorem cells_length (h : LinkOk P) (hd : DealerOk P d) : (leafCells P y χ d).length = 64 * leafWords P d := by
  rw [cells_eq, List.length_append, nums_all h hd, List.length_flatMap, mores_length hd le_rfl, leafWords_eq h hd]
theorem word_lt {l i w : ℕ} (hl : l < d.numbers.val.length) (hi : i < bitsN P (numAt d l)) (hw : w < wordsN P (numAt d l)) :
    startAt P d l + i * wordsN P (numAt d l) + w < startAt P d (l + 1) := by
  rw [startAt_succ hl]
  have : (i + 1) * wordsN P (numAt d l) ≤ bitsN P (numAt d l) * wordsN P (numAt d l) := Nat.mul_le_mul_right _ hi
  nlinarith
/-- The leaf in lane a of word w of wire i of the vector at place l. -/
theorem cell_number (h : LinkOk P) (hd : DealerOk P d) {l i w a : ℕ} (hl : l < d.numbers.val.length) (hi : i < bitsN P (numAt d l))
    (hw : w < wordsN P (numAt d l)) (ha : a < 64) : (leafCells P y χ d)[64 * (startAt P d l + i * wordsN P (numAt d l) + w) + a]? =
      some (wireN P (numAt d l) i, 64 * w + a, weightN P (numAt d l) i * etaBase P y χ (numAt d l) (64 * w + a)) := by
  have hn := numAt_lt hd hl
  have h1 := word_lt hl hi hw
  have h2 : startAt P d (l + 1) ≤ endN P d := startAt_mono hl
  have hl' : l < (nats d.numbers.val).length := by simpa using hl
  have e1 := flat_get (nats d.numbers.val) (numCells P y χ) hl' (x := 64 * (i * wordsN P (numAt d l) + w) + a)
    (by rw [nats_at hl, num_length h hn]; rw [startAt_succ hl] at h1; omega)
  have e2 := flat_get (numbersAt P (numAt d l)).bits.val
    (fun b => runCells P (b.1.val, fun i => b.2.val * etaBase P y χ (numAt d l) i)) hi (x := 64 * w + a)
    (by rw [run_length h hn (List.getElem_mem _)]; omega)
  rw [sum_const _ _ _ fun b hb => run_length h hn (List.mem_of_mem_take hb) _, List.length_take, min_eq_left (le_of_lt hi)] at e2
  rw [nums_length h hd, nats_at hl] at e1
  rw [cells_eq, List.getElem?_append_left (by rw [nums_all h hd]; omega),
    show 64 * (startAt P d l + i * wordsN P (numAt d l) + w) + a = 64 * startAt P d l + (64 * (i * wordsN P (numAt d l) + w) + a) by ring, e1,
    numCells, show 64 * (i * wordsN P (numAt d l) + w) + a = i * (64 * wordsN P (numAt d l)) + (64 * w + a) by ring, e2]
  have hc := ((numbersOk h hn).2.2.2.1 _ (List.getElem_mem hi)).2.2
  rw [runCells, List.getElem?_map, List.getElem?_range (by rw [hc]; unfold wordsN at hw; omega), wireN, weightN, getElem!_pos _ i hi]
  rfl
theorem cell_more (h : LinkOk P) (hd : DealerOk P d) {j i : ℕ} (hj : j < 2 * d.sums.val.length) (hi : i < 64 * ((moreCount d j + 63) / 64)) :
    (leafCells P y χ d)[64 * moreAt P d j + i]? = some (moreWire d j, i, moreEta χ d j i) := by
  have e := flat_get (List.range (2 * d.sums.val.length)) (fun j => runCells P (moreWire d j, moreEta χ d j)) (j := j) (x := i)
    (by simpa using hj) (by rw [List.getElem_range, more_length hd hj]; exact hi)
  rw [List.take_range, min_eq_left hj.le, List.getElem_range] at e
  rw [cells_eq, ← mores_length (χ := χ) hd hj.le, List.getElem?_append_right (by rw [nums_all h hd]; omega), nums_all h hd, Nat.add_assoc,
    Nat.add_sub_cancel_left, e, runCells, List.getElem?_map, List.getElem?_range (by rw [(more_is hd hj).1.2.2]; exact hi)]
  rfl
theorem eleven_le (h : LinkOk P) (hd : DealerOk P d) : endN P d + 11 ≤ leafWords P d := by
  have h0 := sums_pos h hd
  rw [leafWords_eq h hd]
  refine le_trans ?_ (moreAt_mono (i := 2) (by omega))
  rcases two_cases (sums_modulus hd (sumsAt_mem h0)).1 with c | c <;>
    simp [moreAt_succ, moreAt_zero, moreCount, c, widthN, widthK, sumCount]
/-- The depth is the least that holds the leaves. -/
theorem depth_facts (h : LinkOk P) (hd : DealerOk P d) : 10 ≤ d.depth.val ∧ d.depth.val ≤ 48 ∧
    2 ^ (d.depth.val - 1) < 64 * leafWords P d ∧ 64 * leafWords P d ≤ 2 ^ d.depth.val ∧ leafWords P d ≤ 2 ^ (d.depth.val - 6) ∧
    leafWords P d ≤ 2 ^ 42 := by
  have e := eleven_le h hd
  have h1 : 64 * leafWords P d ≤ 2 ^ d.depth.val := hd.depth.1 ▸ Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ (d.depth.val - 1) < 64 * leafWords P d := hd.depth.1 ▸ Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have h3 : 10 ≤ d.depth.val := by
    by_contra c
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show d.depth.val ≤ 9 by omega)
    omega
  have h4 : leafWords P d ≤ 2 ^ (d.depth.val - 6) := by
    rw [show d.depth.val = 6 + (d.depth.val - 6) by omega, pow_add] at h1; omega
  have h5 := hd.depth.2
  exact ⟨h3, h5, h2, h1, h4, h4.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩

end Refine.SeedEngine.Batch.Proof.Link
