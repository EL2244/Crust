import Refine.SeedEngine.Proof.Relay.Codes
import Refine.SeedEngine.Proof.Plan.Facts
import Refine.SeedEngine.Proof.Images
import Refine.SeedEngine.Proof.Prime.Lists
import Refine.SeedEngine.Proof.Large.Lists
import Refine.SeedEngine.Proof.Short.Field
/-! # Byte forms modulo 2^n, P and p -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Codes
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof
open Common (Bytes)
variable {m n c : ℕ}

theorem numbersOf_eq (n : ℕ) (l : List ℕ) : numbersOf n l = .two n (l.map Nat.cast) := by simp [numbersOf, ← List.map_eq_flatMap]
theorem decode_P (c b) : decode .P c b = (unpackP c b).map fun l => .big (l.map Nat.cast) := by
  simp [decode, ← List.map_eq_flatMap, Function.comp_def]
theorem decode_Short (c b) : decode .Short c b = (unpackS c b).map fun l => .ten (l.map Nat.cast) := by
  simp [decode, ← List.map_eq_flatMap, Function.comp_def]
theorem decode_Large (c b) : decode .Large c b = (Large.unpackP c b).map fun l => .large (l.map Nat.cast) := by
  simp [decode, ← List.map_eq_flatMap, Function.comp_def]
theorem map_mod {w : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < w) : l.map (· % w) = l :=
  (List.map_congr_left fun x hx => Nat.mod_eq_of_lt (h x hx)).trans (List.map_id' l)
theorem encode_numbers (hm : Degree m) (k : Usize) (h : 1 ≤ k.val) (l : List ℕ) :
    encode m (.Z k) (numbersOf k.val l) = pack k.val (l.map (· % 2 ^ k.val)) := by
  simp only [encode, numbersOf_eq, Vec.ls, map_readAt_self, List.map_map, Function.comp_def, readAt_self, prZ_cast hm h]
/-- A list of c rows of n items. -/
theorem by_rows {l : List ℕ} (h : l.length = n * c) (f : ℕ → ℕ) :
    ((List.range c).flatMap fun i => (List.range n).map fun a => f l[n * i + a]!) = l.map f := by
  conv_rhs => rw [← chunks n c l h, List.map_flatMap]
  refine List.flatMap_congr fun i hi => List.ext_getElem (by simp only [List.length_map, List.length_range, chunk_length h (List.mem_range.1 hi)])
    fun a h1 h2 => ?_
  have : n * (i + 1) ≤ n * c := Nat.mul_le_mul_left _ (List.mem_range.1 hi)
  have ha : a < n := by simpa using h1
  rw [Nat.mul_succ] at this
  simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop, getElem!_pos l (n * i + a) (by omega)]
theorem encode_wholeL (k : Usize) (h : 1 ≤ k.val) {l : List ℕ} (hl : l.length = 256 * c) :
    encode m (.L k) (.two k.val (wholeL k.val c l)) = pack k.val (l.map (· % 2 ^ k.val)) := by
  simp only [encode, Vec.ls, map_readAt_self, wholeL, List.flatMap_map, coordsL_list h]
  exact congrArg _ (by_rows hl (· % 2 ^ k.val))
theorem encode_big {l : List ℕ} (h : ∀ x ∈ l, x < wideP) : encode m .P (.big (l.map Nat.cast)) = pack 49 l := by
  simp only [encode, Vec.ps, pBytes, List.map_map]
  exact congrArg _ ((List.map_congr_left fun x hx => ZMod.val_cast_of_lt (h x hx)).trans (List.map_id' l))
theorem encode_ten {l : List ℕ} (h : ∀ x ∈ l, x < 1021) : encode m .Short (.ten (l.map Nat.cast)) = pack 10 l := by
  simp only [encode, Vec.ss, List.map_map]
  exact congrArg _ ((List.map_congr_left fun x hx => ZMod.val_cast_of_lt (h x hx)).trans (List.map_id' l))
theorem sixFrom_take (l : List ℕ) : sixFrom (l.take 6) = sixFrom l :=
  Finset.sum_congr rfl fun i hi => by simp [List.getElem!_eq_getElem?_getD, List.getElem?_take, Finset.mem_range.1 hi]
theorem encode_six {l : List ℕ} (hl : l.length = 6 * c) (h : ∀ x ∈ l, x < wideP) : encode m .Six (wholeSix c l) = packPrimes true l := by
  simp only [encode, wholeSix, Vec.sixes, packPrimes, if_true, hl, Nat.mul_div_cancel_left _ (show 0 < 6 by norm_num), List.flatMap_map]
  refine List.flatMap_congr fun i hi => ?_
  rw [sixBytes, ← sixFrom_take, sixCoeffs_sixFrom (chunk_length hl (List.mem_range.1 hi))
    fun x hx => h x (List.mem_of_mem_drop (List.mem_of_mem_take hx))]
theorem encode_p26 {l : List ℕ} (hl : l.length = 26 * c) (h : ∀ x ∈ l, x < 1021) : encode m .P26 (.p26 (pList c l)) = pack 10 l := by
  simp only [encode, Vec.ts, pList, List.flatMap_map]
  conv_rhs => rw [← chunks 26 c l hl]
  refine congrArg _ (List.flatMap_congr fun i hi => ?_)
  exact Rabin.pCoeffs_pOf (chunk_length hl (List.mem_range.1 hi)) fun x hx => h x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
theorem encode_large {l : List ℕ} (h : ∀ x ∈ l, x < Large.P) : encode m .Large (.large (l.map Nat.cast)) = pack 49 l := by
  simp only [encode, Vec.larges, Large.pBytes, List.map_map]
  exact congrArg _ ((List.map_congr_left fun x hx => ZMod.val_cast_of_lt (h x hx)).trans (List.map_id' l))
theorem largeFrom_take (l : List ℕ) : Large.sixFrom (l.take 6) = Large.sixFrom l :=
  Finset.sum_congr rfl fun i hi => by simp [List.getElem!_eq_getElem?_getD, List.getElem?_take, Finset.mem_range.1 hi]
theorem encode_large6 {l : List ℕ} (hl : l.length = 6 * c) (h : ∀ x ∈ l, x < Large.P) : encode m .Large6 (wholeLarge c l) = pack 49 l := by
  simp only [encode, wholeLarge, Vec.large6s, List.flatMap_map]
  conv_rhs => rw [← chunks 6 c l hl]
  refine congrArg _ (List.flatMap_congr fun i hi => ?_)
  rw [← largeFrom_take, Large.sixCoeffs_sixFrom (chunk_length hl (List.mem_range.1 hi))
    fun x hx => h x (List.mem_of_mem_drop (List.mem_of_mem_take hx))]
theorem unpackLarge_some {c b l} (h : Large.unpackP c b = some l) :
    b.length = (c * 49 + 7) / 8 ∧ l.length = c ∧ (∀ x ∈ l, x < Large.P) ∧ pack 49 l = b := by
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 h
  obtain ⟨a, b, -, d⟩ := unpack_some h1
  exact ⟨a, b, by simpa using h2, d⟩
theorem unpackLarge_pack {l : List ℕ} (h : ∀ x ∈ l, x < Large.P) : Large.unpackP l.length (pack 49 l) = some l := by
  rw [Large.unpackP, unpack_pack fun x hx => (h x hx).trans (by rw [Large.P_eq]; norm_num)]
  simpa [Option.filter] using h

theorem unpackP_some {c b l} (h : unpackP c b = some l) :
    b.length = (c * 49 + 7) / 8 ∧ l.length = c ∧ (∀ x ∈ l, x < wideP) ∧ pack 49 l = b := by
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 h
  obtain ⟨a, b, -, d⟩ := unpack_some h1
  exact ⟨a, b, by simpa using h2, d⟩
theorem unpackS_some {c b l} (h : unpackS c b = some l) :
    b.length = (c * 10 + 7) / 8 ∧ l.length = c ∧ (∀ x ∈ l, x < 1021) ∧ pack 10 l = b := by
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 h
  obtain ⟨a, b, -, d⟩ := unpack_some h1
  exact ⟨a, b, by simpa using h2, d⟩
theorem unpackP_pack {l : List ℕ} (h : ∀ x ∈ l, x < wideP) : unpackP l.length (pack 49 l) = some l := by
  rw [unpackP, unpack_pack fun x hx => (h x hx).trans (by rw [wideP_eq]; norm_num)]
  simpa [Option.filter] using h
theorem unpackS_pack {l : List ℕ} (h : ∀ x ∈ l, x < 1021) : unpackS l.length (pack 10 l) = some l := by
  rw [unpackS, unpack_pack fun x hx => (h x hx).trans (by norm_num)]
  simpa [Option.filter] using h
theorem unpackPrimes_some {whole c b l} (h : unpackPrimes whole c b = some l) : b.length = (if whole then 37 * c else (c * 49 + 7) / 8) ∧
    l.length = (if whole then 6 * c else c) ∧ (∀ x ∈ l, x < wideP) ∧ packPrimes whole l = b := by
  cases whole
  · exact unpackP_some h
  · simp only [unpackPrimes, if_true] at h
    split at h
    swap
    · cases h
    rename_i hb
    obtain ⟨L, e, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [mapM_some] at e
    have lL : L.length = c := by simpa using (congrArg List.length e).symm
    have at' : ∀ i (hi : i < L.length), unpackP 6 ((b.drop (37 * i)).take 37) = some L[i] := fun i hi => by
      have := congrArg (·[i]?) e
      simpa [hi, lL ▸ hi] using this
    have l6 : ∀ x ∈ L, x.length = 6 := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact (unpackP_some (at' i hi)).2.1
    have ll := flatten_length l6
    refine ⟨hb, by simp only [if_true, ll, lL], fun x hx => ?_, ?_⟩
    · obtain ⟨y, hy, hx⟩ := List.mem_flatten.1 hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      exact (unpackP_some (at' i hi)).2.2.1 x hx
    · rw [packPrimes, if_pos rfl, ll, Nat.mul_div_cancel_left _ (by norm_num), lL]
      conv_rhs => rw [← chunks 37 c b hb]
      refine List.flatMap_congr fun i hi => ?_
      have hi : i < L.length := by simpa [lL] using hi
      rw [chunk_flatten l6 hi, (unpackP_some (at' i hi)).2.2.2]
theorem unpackPrimes_pack {whole : Bool} {c : ℕ} {l : List ℕ} (hl : l.length = if whole then 6 * c else c) (h : ∀ x ∈ l, x < wideP) :
    unpackPrimes whole c (packPrimes whole l) = some l := by
  cases whole
  · simp only [Bool.false_eq_true, if_false] at hl
    subst hl
    exact unpackP_pack h
  · simp only [if_true] at hl
    have l37 : ∀ x ∈ (List.range c).map fun i => pack 49 ((l.drop (6 * i)).take 6), x.length = 37 := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      rw [pack_length, chunk_length hl (List.mem_range.1 hi)]
    simp only [unpackPrimes, packPrimes, if_true, hl, Nat.mul_div_cancel_left _ (show 0 < 6 by norm_num), List.flatMap_def]
    rw [if_pos (by simpa using flatten_length l37)]
    refine Option.map_eq_some_iff.2 ⟨(List.range c).map fun i => (l.drop (6 * i)).take 6, mapM_some.2 ?_, ?_⟩
    · rw [List.map_map]
      refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.1 hi
      rw [chunk_flatten l37 (by simpa using hi)]
      have := unpackP_pack (l := (l.drop (6 * i)).take 6) fun x hx => h x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
      rw [chunk_length hl hi] at this
      simpa using this
    · rw [← List.flatMap_def, chunks 6 c l hl]

/-- **Byte forms are canonical**, in all rings of a plain plan. -/
theorem encode_decode' (hm : Degree m) {ring : Ring} (hr : RingOk ring) {c b v} (h : decode ring c b = some v) :
    encode m ring v = b ∧ b.length = ringBytes ring c := by
  rcases hr with hr | (⟨k, rfl | rfl, h1, -⟩ | rfl | rfl | rfl | rfl) | rfl | rfl
  · exact ⟨encode_decode hm hr h, length_of_decode hr h⟩
  · obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨a1, -, a3, a4⟩ := unpack_some e
    exact ⟨by rw [encode_numbers hm k h1, map_mod a3, a4], a1⟩
  · obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨a1, a2, a3, a4⟩ := unpack_some e
    exact ⟨by rw [encode_wholeL k h1 a2, map_mod a3, a4], by rw [a1, ringBytes, show 256 * c * k.val = 8 * (32 * k.val * c) by ring]; omega⟩
  · obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 (decode_P c b ▸ h)
    obtain ⟨a1, -, a3, a4⟩ := unpackP_some e
    exact ⟨by rw [encode_big a3, a4], a1⟩
  · obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨a1, a2, a3, a4⟩ := unpackPrimes_some e
    exact ⟨by rw [encode_six a2 a3, a4], a1⟩
  · obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 (decode_Large c b ▸ h)
    obtain ⟨a1, -, a3, a4⟩ := unpackLarge_some e
    exact ⟨by rw [encode_large a3, a4], a1⟩
  · obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨a1, a2, a3, a4⟩ := unpackLarge_some e
    exact ⟨by rw [encode_large6 a2 a3, a4], a1⟩
  · obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 (decode_Short c b ▸ h)
    obtain ⟨a1, -, a3, a4⟩ := unpackS_some e
    exact ⟨by rw [encode_ten a3, a4], a1⟩
  · obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨a1, a2, a3, a4⟩ := unpackS_some e
    exact ⟨by rw [encode_p26 a2 a3, a4], by rw [a1, ringBytes]; omega⟩
theorem length_of_decode' {ring : Ring} (hr : RingOk ring) {c b v} (h : decode ring c b = some v) : b.length = ringBytes ring c :=
  (encode_decode' (m := 2) (.inl rfl) hr h).2

end Refine.SeedEngine.Batch.Proof.Codes
