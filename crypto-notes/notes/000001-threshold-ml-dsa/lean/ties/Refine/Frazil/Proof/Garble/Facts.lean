import Refine.Frazil.Statement.Garble
import Refine.Frazil.Proof.Profile.Served
import Refine.SeedEngine.Proof.Name
import Refine.SeedEngine.Proof.Fq.Residues
/-! # Facts on profiles in two rounds, sets and lists -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.Mldsa (read Gives)
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.small (Modulus)
open seed_engine (Abort)
variable {p : Profile}

/-! ## Numbers -/
theorem _root_.Refine.Frazil.InTwo.sizes (h : InTwo p) : 1 ≤ late p ∧ 2 * late p + 1 ≤ p.n.val ∧ p.n.val ≤ 25 ∧ late p ≤ 10 ∧
    1 ≤ p.slots.val ∧ p.n.val < 2 ^ deg p ∧ Degree (deg p) ∧ p.level.val < 2 ^ 40 := by
  have := h.1.sizes; have := h.1.deg_le; have := h.1.digits_le; have := late_le h.1
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, h.1.degree.1, by omega⟩
theorem two_rows (h : InTwo p) : p.n.val ≤ 17 ∧ lastPrime p = 151 ∧ cells p = 32 ∨ 17 < p.n.val ∧ (lastPrime p = 101 ∨ lastPrime p = 151) ∧ cells p = 16 := by
  rcases h.1.two h.2 with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact .inr ⟨a, c, by simp [cells, rowOf, b, MoulinTables.Row.cells]⟩
  · exact .inl ⟨a, c, by simp [cells, rowOf, b, MoulinTables.Row.cells]⟩
/-- The kinds of rows. -/
theorem _root_.Refine.Frazil.InTwo.last (h : InTwo p) : lastPrime p = 151 ∧ (cells p = 32 ∨ cells p = 16) ∨ lastPrime p = 101 ∧ cells p = 16 := by
  have := two_rows h; omega
theorem _root_.Refine.Frazil.InTwo.m₀ (h : InTwo p) : m₀ p = M₀ p := if_neg h.2
theorem primes_length (p : Profile) : (primes p).length = 5 := by unfold primes; split <;> rfl
theorem countFor_eq {π n : ℕ} (h1 : 1 < π) (a : π ^ n < 2 ^ 256) (b : 2 ^ 256 ≤ π ^ (n + 1)) : countFor π = n + 1 :=
  le_antisymm ((Nat.clog_le_iff_le_pow h1).2 b) ((Nat.lt_clog_iff_pow_lt h1).2 a)
theorem count_values : countFor 31 = 52 ∧ countFor 37 = 50 ∧ countFor 41 = 48 ∧ countFor 43 = 48 ∧ countFor 47 = 47 ∧ countFor 53 = 45 ∧
    countFor 59 = 44 ∧ countFor 101 = 39 ∧ countFor 151 = 36 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact countFor_eq (by norm_num) (by norm_num) (by norm_num)
theorem primeAt_facts (p : Profile) {t : ℕ} (ht : t < 5) : (primeAt p t).Prime ∧ 31 ≤ primeAt p t ∧ primeAt p t ≤ 59 ∧
    countFor (primeAt p t) ≤ 52 ∧ primeAt p t ^ countFor (primeAt p t) ≤ 2 ^ 264 ∧ (M₀ p / primeAt p t).Coprime (primeAt p t) ∧
    primeAt p t ∣ M₀ p ∧ iota p t < primeAt p t := by
  have key : (primeAt p t).Prime ∧ 31 ≤ primeAt p t ∧ primeAt p t ≤ 59 ∧
      countFor (primeAt p t) ≤ 52 ∧ primeAt p t ^ countFor (primeAt p t) ≤ 2 ^ 264 ∧ (M₀ p / primeAt p t).Coprime (primeAt p t) ∧
      primeAt p t ∣ M₀ p := by
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, -⟩ := count_values
    unfold primeAt
    rcases primes_mem p with ⟨-, a, b⟩ | ⟨-, a, b⟩ <;> rw [a, b] <;> interval_cases t <;>
      simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, c1, c2, c3, c4, c5, c6, c7] <;>
      exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by norm_num, by norm_num⟩
  obtain ⟨a, b, c, d, e, f, g⟩ := key
  have : NeZero (primeAt p t) := ⟨by omega⟩
  exact ⟨a, b, c, d, e, f, g, ZMod.val_lt _⟩
theorem _root_.Refine.Frazil.InTwo.count (h : InTwo p) : lastCount p ≤ 39 ∧ lastPrime p ^ lastCount p ≤ 2 ^ 264 := by
  obtain ⟨-, -, -, -, -, -, -, c1, c2⟩ := count_values
  unfold lastCount
  rcases h.last with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a] <;> simp only [c1, c2] <;> exact ⟨by norm_num, by decide +kernel⟩
theorem whole_facts (p : Profile) : 32 ≤ M₀ p ∧ M₀ p < 2 ^ 28 ∧ ∀ x, 1 ≤ x → x ≤ 25 → x.Coprime (M₀ p) := by
  have := M₀_le p
  refine ⟨by omega, this.2, fun x a b => ?_⟩
  rcases primes_mem p with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e] <;> interval_cases x <;> norm_num
theorem primes_eq (p : Profile) : primes p = (List.range 5).map (primeAt p) := by
  unfold primeAt
  rcases primes_mem p with ⟨-, a, -⟩ | ⟨-, a, -⟩ <;> rw [a] <;> rfl
theorem _root_.Refine.Frazil.InTwo.bytes (h : InTwo p) : firstBytes p ≤ 7854 ∧ tableBytes p ≤ 12174 ∧ garbledBytes p ≤ 13710 ∧
    0 < garbledBytes p ∧ rowBytes p ≤ 9216 ∧ termsBytes p = 4 + 5 * 33 * (late p + 1) := by
  have := h.sizes
  have a : 0 < firstBytes p ∧ firstBytes p ≤ 7854 := by
    unfold firstBytes; rcases primes_mem p with ⟨-, a, -⟩ | ⟨-, a, -⟩ <;> rw [a] <;> decide
  have b : tableBytes p ≤ 12174 ∧ firstBytes p ≤ tableBytes p := by
    unfold tableBytes; rcases h.last with ⟨c, d | d⟩ | ⟨c, d⟩ <;> rw [c, d] <;> omega
  refine ⟨a.2, b.1, by unfold garbledBytes; omega, by unfold garbledBytes; omega, ?_, if_neg h.2⟩
  unfold rowBytes; rcases two_rows h with ⟨c, -, d⟩ | ⟨c, -, d⟩ <;> rw [d] <;> omega
theorem _root_.Refine.Frazil.InTwo.sent_lt (h : InTwo p) (τ a j : ℕ) : garbleBytes p τ a j < 2 ^ 15 := by
  have := h.bytes
  unfold garbleBytes; split_ifs <;> omega

/-! ## The walk -/
theorem last_pos (h : InTwo p) : 0 < lastPrime p ∧ 0 < cells p ∧ cells p < lastPrime p ∧ lastPrime p < 256 := by
  rcases h.last with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
theorem shareOf_lt (h : InTwo p) (t x : ℕ) : shareOf p t x < lastPrime p := Nat.mod_lt _ (last_pos h).1
theorem endOf_lt (h : InTwo p) (v : ℕ) : endOf p v < lastPrime p := Nat.mod_lt _ (last_pos h).1
theorem arcOf_lt (h : InTwo p) (d : ℕ) : arcOf p d < cells p := Nat.mod_lt _ (last_pos h).2.1
/-- arc(d) on plain numbers. -/
def arcN (G q lam d : ℕ) : ℕ := (G * (2 ^ 40 * (2 * d + 5) + 2 * q * lam) + 2 ^ 41 * q - 1) / (2 ^ 41 * q) % G
theorem arcs_onto : ∀ x ∈ allRows ++ newRows, x.1 = false → ∀ l ∈ [101, 151], (x.2.2.1 ≤ 17 → l = 151) → ∀ i < (if x.2.2.1 ≤ 17 then 32 else 16),
    ∃ d < l, arcN (if x.2.2.1 ≤ 17 then 32 else 16) l x.2.2.2.2.2[3]! d = i := by
  decide +kernel
theorem arcOf_onto (h : InTwo p) {i : ℕ} (hi : i < cells p) : ∃ d < lastPrime p, arcOf p d = i := by
  have rows := two_rows h
  have := arcs_onto _ (h.1.mem_loose (h.1.two_loose h.2)) (by simp [h.2]) (lastPrime p) (by simp; omega) (by dsimp only; omega)
  rw [const_eq] at this
  have e : ∀ d, arcOf p d = arcN (cells p) (lastPrime p) p.level.val d := fun _ => rfl
  simp only [e]
  rcases rows with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · simp only [if_pos a] at this
    rw [c]; exact this i (c ▸ hi)
  · simp only [if_neg (Nat.not_le.2 a)] at this
    rw [c]; exact this i (c ▸ hi)
theorem firstOf_of {i d : ℕ} (hd : d < lastPrime p) (e : arcOf p d = i) : firstOf p i ≤ d ∧ arcOf p (firstOf p i) = i := by
  have lt : firstOf p i < (List.range (lastPrime p)).length :=
    List.findIdx_lt_length_of_exists ⟨d, List.mem_range.2 hd, by simpa using e⟩
  have e0 : ∀ j (h : j < (List.range (lastPrime p)).length), (List.range (lastPrime p))[j] = j := fun _ h => List.getElem_range h
  have := List.findIdx_getElem (w := lt)
  refine ⟨by_contra fun c => ?_, (congrArg (arcOf p) (e0 _ lt)).symm.trans (of_decide_eq_true this)⟩
  have := List.not_of_lt_findIdx (Nat.lt_of_not_le c)
  simp [e] at this
theorem firstOf_lt (h : InTwo p) {i : ℕ} (hi : i < cells p) : firstOf p i < lastPrime p ∧ arcOf p (firstOf p i) = i := by
  obtain ⟨d, hd, e⟩ := arcOf_onto h hi
  have := firstOf_of hd e
  exact ⟨by omega, this.2⟩
/-- A row is sent exactly if an earlier one has its arc. -/
theorem mem_laterRows {d : ℕ} : d ∈ laterRows p ↔ d < lastPrime p ∧ ∃ e < d, arcOf p e = arcOf p d := by
  simp only [laterRows, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine and_congr_right fun hd => ⟨fun c => ?_, fun ⟨e, he, x⟩ c => ?_⟩
  · have := firstOf_of hd rfl
    exact ⟨_, lt_of_le_of_ne this.1 c, this.2⟩
  · have := (firstOf_of (he.trans hd) x).1
    omega
theorem laterRows_nodup (p : Profile) : (laterRows p).Nodup := List.nodup_range.filter _
theorem laterRows_length (h : InTwo p) : (laterRows p).length = lastPrime p - cells p := by
  have s := List.length_eq_length_filter_add (l := List.range (lastPrime p)) fun d => decide (firstOf p (arcOf p d) ≠ d)
  have c : ((List.range (lastPrime p)).filter fun d => !decide (firstOf p (arcOf p d) ≠ d)).length = cells p := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), ← Finset.card_range (cells p)]
    refine Finset.card_bij' (fun d _ => arcOf p d) (fun i _ => firstOf p i) (fun d _ => Finset.mem_range.2 (arcOf_lt h d)) ?_ ?_ ?_
    · intro i hi
      have := firstOf_lt h (Finset.mem_range.1 hi)
      simp [this.1, this.2]
    · intro d hd
      simpa using (by simpa using hd : _ ∧ _).2
    · exact fun i hi => (firstOf_lt h (Finset.mem_range.1 hi)).2
  rw [List.length_range, c] at s
  unfold laterRows; omega

/-! ## Sets -/
theorem _root_.Refine.Frazil.InTwo.garblers (h : InTwo p) (τ a : ℕ) : garblers p τ a < 2 ^ p.n.val ∧
    (rising (garblers p τ a)).length = late p + 1 ∧ rowPanel p τ a < 2 ^ p.n.val ∧
    ∀ j, (garblers p τ a).testBit j → (rowPanel p τ a).testBit j := by
  exact garblers_facts h.1 τ a
/-- The members but j, as the code forms them. -/
theorem rising_without {U a b c : U32} {j : ℕ} (hj : j < 32) (ha : a.val = 1 <<< j % U32.size) (hb : b = ~~~a)
    (hc : c.val = (U &&& b).val) : rising c.val = (rising U.val).erase j := by
  have : 2 ^ j < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) hj
  have e : a.val = 2 ^ j := by rw [ha, Nat.one_shiftLeft, U32.size, U32.numBits]; exact Nat.mod_eq_of_lt this
  have m := Residue.members_without U hj e
  rw [← hb, ← hc] at m
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ x y => absurd x (Nat.lt_asymm y)) (rising_sorted _)
    ((rising_sorted _).sublist List.erase_sublist) ?_
  refine (List.perm_ext_iff_of_nodup (rising_nodup _) ((rising_nodup _).erase _)).2 fun x => ?_
  rw [(rising_nodup _).mem_erase_iff, ← List.mem_toFinset, ← List.mem_toFinset, rising_toFinset, rising_toFinset, m, Finset.mem_erase]

/-! ## Bytes and vectors -/
@[simp] theorem read_len (t : Tape) (i n : ℕ) : (read t i n).length = n := by simp [Refine.Mldsa.read]
@[simp] theorem xorBytes_len (a b : Bytes) : (xorBytes a b).length = min a.length b.length := by simp [xorBytes]
@[simp] theorem under_len (t : Tape) (x : Bytes) : (under t x).length = x.length := by simp [under]
@[simp] theorem kBytes_len (y : K) : (kBytes y).length = 32 := by simp [kBytes]
@[simp] theorem residues_len (m n : ℕ) (f : ℕ → ZMod m) : (vecMod m n f).length = n := by simp [vecMod]
theorem residues_lt {m n : ℕ} (hm : 0 < m) (f : ℕ → ZMod m) : ∀ x ∈ vecMod m n f, x < m := by
  have : NeZero m := ⟨by omega⟩
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact ZMod.val_lt _
theorem nth_residues {m n i : ℕ} (hm : 0 < m) (f : ℕ → ZMod m) (hi : i < n) : nth m (vecMod m n f) i = f i := by
  have : NeZero m := ⟨by omega⟩
  simp [nth, vecMod, hi]
theorem residues_congr {m n : ℕ} {f g : ℕ → ZMod m} (h : ∀ i < n, f i = g i) : vecMod m n f = vecMod m n g :=
  List.map_congr_left fun i hi => by rw [h i (List.mem_range.1 hi)]
theorem residues_nth {m : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < m) : vecMod m l.length (nth m l) = l := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [vecMod, nth, List.getElem_map, List.getElem_range, getElem!_pos l i h2]
  exact ZMod.val_cast_of_lt (h _ (List.getElem_mem h2))
theorem xor_byte (x y : Fin 256) : (Fin.ofNat 256 (x.val ^^^ y.val)).val = x.val ^^^ y.val :=
  Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) x.isLt y.isLt)
theorem xorBytes_comm' (a b : Bytes) : xorBytes a b = xorBytes b a := by
  unfold xorBytes; rw [List.zipWith_comm]; simp only [Nat.xor_comm]
/-- A string that is added twice drops out. -/
theorem xorBytes_cancel {a b : Bytes} (h : a.length ≤ b.length) : xorBytes (xorBytes a b) b = a := by
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => Fin.ext ?_
  simp only [xorBytes, List.getElem_zipWith]
  rw [xor_byte, xor_byte, Nat.xor_xor_cancel_right]
theorem under_under (t : Tape) (x : Bytes) : under t (under t x) = x := by
  rw [under, under_len, under, xorBytes_cancel (by simp)]

/-! ## Parts of equal length -/
theorem chunk_len {n i : ℕ} {b : Bytes} (h : n * (i + 1) ≤ b.length) : (chunk n b i).length = n := by
  rw [Nat.mul_succ] at h
  simp only [chunk, List.length_take, List.length_drop]; omega
theorem chunk_left {n i : ℕ} {a : Bytes} (b : Bytes) (h : n * (i + 1) ≤ a.length) : chunk n (a ++ b) i = chunk n a i := by
  rw [Nat.mul_succ] at h
  rw [chunk, chunk, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
theorem chunk_right {n k : ℕ} {a : Bytes} (b : Bytes) (i : ℕ) (h : a.length = n * k) : chunk n (a ++ b) (k + i) = chunk n b i := by
  rw [chunk, chunk, Nat.mul_add, ← h, List.drop_length_add_append]
theorem chunk_self {n : ℕ} {a : Bytes} (h : a.length = n) : chunk n a 0 = a := by simp [chunk, ← h]
/-- Part x of item t, where item a has len a parts. -/
theorem chunk_parts {α : Type} {n : ℕ} (f : α → Bytes) (len : α → ℕ) (rest : Bytes) (x : ℕ) : ∀ (l : List α) (t : ℕ) (ht : t < l.length),
    (∀ a ∈ l, (f a).length = n * len a) → x < len l[t] → chunk n (l.flatMap f ++ rest) (((l.take t).map len).sum + x) = chunk n (f l[t]) x
  | a :: l, 0, _, h, hx => by
    simp only [List.flatMap_cons, List.append_assoc, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.getElem_cons_zero] at hx ⊢
    exact chunk_left _ (by rw [h a List.mem_cons_self]; exact Nat.mul_le_mul_left _ hx)
  | a :: l, t + 1, ht, h, hx => by
    simp only [List.flatMap_cons, List.append_assoc, List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ,
      Nat.add_assoc] at hx ⊢
    rw [chunk_right _ _ (h a List.mem_cons_self)]
    exact chunk_parts f len rest x l t _ (fun b hb => h b (List.mem_cons_of_mem _ hb)) hx
theorem chunk_flatMap {α : Type} {n : ℕ} (f : α → Bytes) (rest : Bytes) (l : List α) (t : ℕ) (ht : t < l.length)
    (h : ∀ a ∈ l, (f a).length = n) : chunk n (l.flatMap f ++ rest) t = f l[t] := by
  have := chunk_parts (n := n) f (fun _ => 1) rest 0 l t ht (by simpa using h) one_pos
  rw [List.map_const', List.sum_replicate, List.length_take_of_le ht.le, chunk_self (h _ (List.getElem_mem ht))] at this
  simpa using this

end Refine.Frazil.Proof
