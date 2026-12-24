import ExactSeeds.Proof.BatchPlain
import ExactSeeds.Proof.LinesSlot
import ExactSeeds.Proof.Sorting
/-! # The wires of one slot -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset ExactSeeds.Lines ExactSeeds.Batch
open Common hiding shown
open ExactSeeds.Sorter (Layout Row)
open scoped BigOperators

variable {N : ℕ} {G : Program N} {x : Run G}

/-- The entry at position `j` of a sorted set has `j` members below it. -/
theorem rank_of_sort {m j : ℕ} {S : Finset (Fin m)} {i : Fin m} (h : (S.sort (· ≤ ·))[j]? = some i) :
    i ∈ S ∧ #{i' ∈ S | i' < i} = j := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have hj' : j < #S := by simpa using hj
  let e := S.orderEmbOfFin rfl
  have he : (S.sort (· ≤ ·))[j] = e ⟨j, hj'⟩ := rfl
  rw [he]
  refine ⟨orderEmbOfFin_mem _ _ _, ?_⟩
  have : {i' ∈ S | i' < e ⟨j, hj'⟩} = (Iio (⟨j, hj'⟩ : Fin #S)).map e.toEmbedding := by
    ext a
    simp only [mem_filter, mem_map, mem_Iio]
    refine ⟨fun ⟨ha, hl⟩ => ?_, ?_⟩
    · obtain ⟨k, rfl⟩ : a ∈ Set.range e := by rw [range_orderEmbOfFin]; exact ha
      exact ⟨k, e.lt_iff_lt.1 hl, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨orderEmbOfFin_mem _ _ _, e.lt_iff_lt.2 hk⟩
  rw [this, card_map, Fin.card_Iio]

theorem length_le (u : Use) : u.length ≤ 2 ^ u.bits := by rcases u with ⟨_ | _ | _, _ | _⟩ <;> decide
theorem width_eq (P : Part) : P.width = 2 ^ Use.bits (P, false) := by cases P <;> rfl

/-- The vector from the powers of a digit is the one-hot vector of the bits of the place, within its length. -/
theorem vector_eq (hd : x.True .digit) {u : Use} {i j : ℕ} (h : digitAt G x.r x.shown u i j ≠ none) :
    x.vector u i j =
      unit ((some (num u.bits fun e => (G.lay u.1).place (x.flag u.1 i) j (u.shift + e))).filter (· < u.length)) := by
  obtain ⟨l, e⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨-, -, hl, hs⟩ := digitAt_some e
  funext k
  generalize hp : (fun e => (G.lay u.1).place (x.flag u.1 i) j (u.shift + e)) = p
  have hι := num_lt u.bits p
  unfold Run.vector unit
  by_cases hk : k < u.length
  · rw [Run.shown, if_pos hl] at hs
    have hw : shown u.bits (x.ten u l) = some (x.ten u l / 2 ^ u.bits) := by
      unfold shown at hs ⊢
      split_ifs at hs ⊢ with c
      exacts [absurd rfl hs, rfl]
    have hv := ((digit u.bits _ (bits_le u) (hd u l hl).1).2.2 _ hw).2
    rw [(hd u l hl).2, num_bit] at hv
    have hϑ : x.link u i j l = num u.bits fun e => bit (num u.bits p) e + bit (x.ten u l % 2 ^ u.bits) e :=
      num_congr fun e he => by rw [bit_num, below, if_pos he, bit_mod_of_lt _ he, ← hp]
    have := (link u.bits _ (bits_le u) hι).1 (x.ten u l % 2 ^ u.bits) k (Nat.mod_lt _ (by positivity))
      (hk.trans_le (length_le u))
    rw [if_pos hk, e, Option.elim_some, hv, hϑ]
    refine this.trans (if_congr ?_ rfl rfl)
    simp only [Option.filter_eq_some_iff, Option.some.injEq, decide_eq_true_eq]
    exact ⟨fun c => ⟨c.symm, hk⟩, fun c => c.1.symm⟩
  · rw [if_neg hk, if_neg]
    simp only [Option.filter_eq_some_iff, decide_eq_true_eq]
    exact fun c => hk c.2

theorem number_lt (hm : x.True .mask) {P : Part} {i j : ℕ} (hi : i < made x.r P) (hj : j < (G.lay P).slots) :
    x.number P i j < 1088 := by
  have h := (hm P i hi j hj).1
  refine fold_lt ((Nat.div_le_div_right ?_).trans h)
  have a : payNumber ((G.lay P).got (x.flag P i) (x.pay P i) j) < 2 ^ 10 := num_lt _ _
  have b := val_le_one (1 + (G.lay P).got (x.flag P i) (x.pay P i) j 9)
  split_ifs <;> omega

theorem number_cast (hm : x.True .mask) {P : Part} {i j : ℕ} (hi : i < made x.r P) (hj : j < (G.lay P).slots) {a : ℤ} {y : Row}
    (hy : (G.lay P).got (x.flag P i) (x.pay P i) j = y) (hs : spot y = a + if P = .low then 512 else 511)
    (h9 : P ≠ .low → y 9 = 0) : (x.number P i j : Fp) = a - x.ξ.mask i P j := by
  have h := (hm P i hi j hj).2
  unfold Run.number
  rw [hy]
  by_cases c : P = .low
  · simp only [if_pos c] at h hs ⊢
    exact (slotMask.2 _ _ _ _).1 h hs
  · simp only [if_neg c] at h hs ⊢
    exact (slotMask.2 _ _ _ _).2 h hs (h9 c)

theorem tableB_eq (n : ℕ) : (fun l => if l < 32 then tableB (bit n) l else 0) = unit (some (n % 32)) := funext fun l => by
  unfold unit
  by_cases h : l < 32
  · rw [if_pos h, tableB, hot_bit n h]
    simp
  · rw [if_neg h, if_neg]
    simp only [Option.some.injEq]
    omega
theorem tableA_one {n : ℕ} (hn : n < 1088) :
    (fun h => if h < 34 then tableA 1 (bit n) h else 0) = unit (some (n / 32)) := funext fun h => by
  unfold unit
  by_cases c : h < 34
  · rw [if_pos c, tableA_bit 1 hn c]
    simp
  · rw [if_neg c, if_neg]
    simp only [Option.some.injEq]
    omega
theorem tableA_zero {n : ℕ} (hn : n < 1088) : (fun h => if h < 34 then tableA 0 (bit n) h else 0) = 0 := funext fun h => by
  split_ifs with c
  exacts [by rw [tableA_bit 0 hn c, zero_mul]; rfl, rfl]
theorem zero_of_ne {a : Bit} (h : a ≠ 1) : a = 0 := (bit_cases a).resolve_right h

/-- The two places that the bits of a place give. -/
theorem places_bits (P : Part) {t : ℕ} (ht : t < P.width * P.height) :
    (some (num (Use.bits (P, true)) fun e => Sorter.bits t (Use.shift (P, true) + e))).filter (· < Use.length (P, true)) =
      some (t / P.width) ∧
    (some (num (Use.bits (P, false)) fun e => Sorter.bits t (Use.shift (P, false) + e))).filter (· < Use.length (P, false)) =
      some (t % P.width) := by
  have hb : Sorter.bits t = bit t := funext fun e => (bit_eq_testBit t e).symm
  have hw : 0 < P.width := by cases P <;> decide
  have h1 : t / P.width < P.height := (Nat.div_lt_iff_lt_mul hw).2 (by rwa [Nat.mul_comm])
  have e1 : (num (Use.bits (P, true)) fun e => Sorter.bits t (Use.shift (P, true) + e)) = t / P.width := by
    simp only [hb, ← bit_div]
    rw [show (fun e => bit (t / 2 ^ Use.shift (P, true)) e) = bit (t / P.width) from by rw [width_eq]; rfl, num_bit]
    exact Nat.mod_eq_of_lt (h1.trans_le (length_le (P, true)))
  have e2 : (num (Use.bits (P, false)) fun e => Sorter.bits t (Use.shift (P, false) + e)) = t % P.width := by
    rw [width_eq, ← num_bit, hb]
    exact num_congr fun e _ => by rw [show Use.shift (P, false) = 0 from rfl, Nat.zero_add]
  rw [e1, e2]
  exact ⟨Option.filter_eq_some_iff.2 ⟨rfl, decide_eq_true h1⟩, Option.filter_eq_some_iff.2 ⟨rfl, decide_eq_true (Nat.mod_lt _ hw)⟩⟩

/-- The slots of a part whose flags mark the near places of `y` and whose payloads fit. -/
theorem slots_of (hG : G.Sound) (hd : x.True .digit) (hm : x.True .mask) {P : Part} {i n : ℕ} (y : Vec n (Kind × ℤ))
    (hn : P.width * P.height = n * 256) (hi : i < made x.r P)
    (hdig : ∀ s, ∀ j < (G.lay P).slots, digitAt G x.r x.shown (P, s) i j ≠ none)
    (hin : ∀ t : Fin (n * 256), x.flag P i t = 1 ↔ (y t).1 ≠ .far) (hout : ∀ t, n * 256 ≤ t → x.flag P i t = 0)
    (hfit : ∀ t, (y t).1 ≠ .far → Sorter.Fits (x.pay P i t) (y t).1 ∧
      spot (x.pay P i t) = (y t).2 + (if P = .low then 512 else 511) ∧ (P ≠ .low → x.pay P i t 9 = 0)) :
    x.Slots P i y := by
  intro j hj
  have hlt := number_lt hm hi hj
  refine ⟨hlt, ?_⟩
  let l : Leak n := fun t => ((y t).1, 0)
  have hS : ({t | (y t).1 ≠ .far} : Finset (Fin (n * 256))) = near l := rfl
  have mem (t) : t ∈ near l ↔ (y t).1 ≠ .far := by simp [near, l]
  have hφ : (fun t => if ∃ k ∈ near l, k.val = t then (1 : Bit) else 0) = x.flag P i := funext fun t => by
    by_cases c : t < n * 256
    · refine bit_ext ((hin ⟨t, c⟩).trans ?_).symm
      simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not, ← mem]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨k, h, e⟩ => by rwa [show (⟨t, c⟩ : Fin _) = k from Fin.ext e.symm]⟩
    · rw [hout t (not_lt.1 c), if_neg]
      rintro ⟨k, -, rfl⟩
      exact c k.2
  obtain ⟨full, fine⟩ := filled n (G.lay P) l (x.flag P i) (x.pay P i) (hn ▸ hG.2.2 P)
    (fun t => (hin t).trans (mem t).symm) fun t ht => (hfit t ((mem t).1 ht)).1
  have hval : (Fin.ofNat 1088 (x.number P i j)).val = x.number P i j := Nat.mod_eq_of_lt hlt
  have idle {lam : Prop} (h0 : (G.lay P).live (x.flag P i) (x.pay P i) j = 0)
      (h1 : (G.lay P).mark (x.flag P i) (x.pay P i) j = 1 ↔ lam) : x.slot P i j =
      ⟨unit (places G P (near l) j).1, unit (places G P (near l) j).2, x.ξ.mask i P j, 0,
        unit (some ((Fin.ofNat 1088 (x.number P i j)).val % 32)), if lam then 1 else 0⟩ := by
    unfold Run.slot
    rw [vector_eq hd (hdig true j hj), vector_eq hd (hdig false j hj), h0, tableA_zero hlt, tableB_eq, hval,
      show (G.lay P).mark (x.flag P i) (x.pay P i) j = if lam then 1 else 0 from bit_ext (by simpa using h1)]
    unfold places
    rw [hφ]
  unfold slotOf
  simp only [hS]
  by_cases hO : ((G.lay P).sorting n).Over (near l)
  · rw [if_pos hO]
    exact idle (full hO j).1 (by rw [(full hO j).2]; simp)
  rw [if_neg hO]
  obtain ⟨hin', hout'⟩ := fine hO
  cases e : ((near l).sort (· ≤ ·))[j]? with
  | none =>
    have := hout' j hj (by simpa using e)
    exact idle (lam := False) this.2.2.1 (by rw [this.2.2.2]; simp)
  | some t =>
    obtain ⟨ht, hr⟩ := rank_of_sort e
    obtain ⟨-, hp, hg, hv, hk⟩ := hin' t ht
    simp only [hr] at hp hg hv hk
    obtain ⟨-, hs, h9⟩ := hfit t ((mem t).1 ht)
    by_cases c : (y t).1 = .live
    · simp only [if_pos c, hval, number_cast hm hi hj hg hs h9, if_true]
      unfold Run.slot
      rw [vector_eq hd (hdig true j hj), vector_eq hd (hdig false j hj), hv.2 c, tableA_one hlt, tableB_eq,
        zero_of_ne fun h => Kind.noConfusion (c.symm.trans (hk.1 h))]
      have hb := places_bits P (t := t) (by rw [hn]; exact t.2)
      simp only [hp, hb.1, hb.2]
    · simp only [if_neg c]
      exact idle (zero_of_ne fun h => c (hv.1 h)) hk
end ExactSeeds.Proof.Batch
