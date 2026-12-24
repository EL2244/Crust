import Refine.OgiveGame.Proof.Bytes.Bits
import Refine.Ogive.Proof.Agrees.Writes
/-! # A reply to Flags, field by field -/
noncomputable section
namespace Refine.Ogive.Play.Flags
open Classical Common
open Fips204 (part)
open _root_.Ogive (Bits Key Bodies below)
open Chain

theorem first_at {α : Type} {m n : ℕ} (x : Fin m → α) (e : Fin m) (h : e.val < (first n x).length) : (first n x)[e.val] = x e := by
  simp [first]
theorem flat_bytes {α : Type} (f : α → Bytes) (n : ℕ) (h : ∀ a, (f a).length = n) (l : List α) : (l.flatMap f).length = n * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, h, List.length_cons]; ring
theorem part_flat {α : Type} (f : α → Bytes) (n : ℕ) (h : ∀ a, (f a).length = n) (l : List α) (rest : Bytes) :
    ∀ e (he : e < l.length), part (l.flatMap f ++ rest) (n * e) n = f l[e] := by
  induction l with
  | nil => exact fun _ he => absurd he (by simp)
  | cons a l ih =>
    rintro (_ | e) he
    · rw [List.flatMap_cons, List.append_assoc, Fips204.part, Nat.mul_zero, List.drop_zero, List.take_left' (h a)]; rfl
    · rw [List.flatMap_cons, List.append_assoc, Nat.mul_succ, Nat.add_comm, ← h a, after_head, h a]
      exact ih e (by simpa using he)
theorem cut_high : ∀ (y : Fin 256) (j k : Fin 8), j ≤ k → (Fin.ofNat 256 (y.val % 2 ^ j.val)).val.testBit k.val = false := by
  decide +kernel
theorem trim_high (out : Bytes) {s e : ℕ} (h : s ≤ e) (h' : e < 8 * ((s + 7) / 8)) : bitAt (trimBits out s) e = false := by
  unfold trimBits
  split; · omega
  have c : s / 8 = e / 8 := by omega
  simp only [bitAt, List.getD_eq_getElem?_getD, List.getElem?_modify, c]
  cases out[e / 8]? with
  | none => simp
  | some y =>
    simp only [Option.map_eq_map, Option.map_some, if_true, Option.getD_some]
    exact cut_high y ⟨s % 8, by omega⟩ ⟨e % 8, by omega⟩ (by rw [Fin.le_def]; dsimp only; omega)
theorem trim_len (out : Bytes) (s : ℕ) : (trimBits out s).length = out.length := by unfold trimBits; split <;> simp

/-- The bytes hold the flags and keys of s bodies and w slots. -/
structure Out (s w : ℕ) (out : Bytes) (o : Bodies) : Prop where
  len : out.length = (s + 7) / 8 + 32 * s + 1600 * w
  flags : ∀ e : Fin 64, e.val < s → (bitAt out e ↔ o.1 e = 1)
  keys : ∀ e : Fin 64, e.val < s → part out ((s + 7) / 8 + 32 * e) 32 = bits (o.2.1 e)
  slots : ∀ e : Fin 8, e.val < w → part out ((s + 7) / 8 + 32 * s + 1600 * e) 1600 = bits (o.2.2 e)
variable {s w : ℕ} {u v : Bytes} {o : Bodies}
theorem part_at {a n i : ℕ} (h : part u a n = part v a n) (h1 : a ≤ i) (h2 : i < a + n) : u[i]? = v[i]? := by
  have := congrArg (·[i - a]?) h
  simpa only [Fips204.part, List.getElem?_take, List.getElem?_drop, if_pos (show i - a < n by omega),
    show a + (i - a) = i by omega] using this
theorem Out.ext (hs : s ≤ 64) (hw : w ≤ 8) (a : Out s w u o) (b : Out s w v o) (ha : ∀ e, s ≤ e → e < 8 * ((s + 7) / 8) → bitAt u e = false)
    (hb : ∀ e, s ≤ e → e < 8 * ((s + 7) / 8) → bitAt v e = false) : u = v := by
  refine bits_ext (a.len.trans b.len.symm) fun e => ?_
  by_cases c1 : e < s
  · exact Bool.eq_iff_iff.2 ((a.flags ⟨e, by omega⟩ c1).trans (b.flags ⟨e, by omega⟩ c1).symm)
  by_cases c2 : e < 8 * ((s + 7) / 8)
  · rw [ha e (by omega) c2, hb e (by omega) c2]
  refine bit_congr ?_
  by_cases c3 : e / 8 < (s + 7) / 8 + 32 * s
  · let k : Fin 64 := ⟨(e / 8 - (s + 7) / 8) / 32, by omega⟩
    have hk : k.val = (e / 8 - (s + 7) / 8) / 32 := rfl
    exact part_at ((a.keys k (by omega)).trans (b.keys k (by omega)).symm) (by omega) (by omega)
  by_cases c4 : e / 8 < (s + 7) / 8 + 32 * s + 1600 * w
  · let k : Fin 8 := ⟨(e / 8 - ((s + 7) / 8 + 32 * s)) / 1600, by omega⟩
    have hk : k.val = (e / 8 - ((s + 7) / 8 + 32 * s)) / 1600 := rfl
    exact part_at ((a.slots k (by omega)).trans (b.slots k (by omega)).symm) (by omega) (by omega)
  · rw [List.getElem?_eq_none (by rw [a.len]; omega), List.getElem?_eq_none (by rw [b.len]; omega)]
theorem Out.trim (a : Out s w u o) : Out s w (trimBits u s) o :=
  ⟨(trim_len ..).trans a.len, fun e h => by rw [trim_bit _ h]; exact a.flags e h, fun e h => by rw [trim_part _ _ (by omega)]; exact a.keys e h,
    fun e h => by rw [trim_part _ _ (by omega)]; exact a.slots e h⟩
theorem Out.untrim (a : Out s w (trimBits u s) o) : Out s w u o :=
  ⟨(trim_len ..).symm.trans a.len, fun e h => by rw [← trim_bit _ h]; exact a.flags e h,
    fun e h => by rw [← trim_part u (s := s) _ (by omega)]; exact a.keys e h, fun e h => by rw [← trim_part u (s := s) _ (by omega)]; exact a.slots e h⟩
theorem out_body (hs : s ≤ 64) (hw : w ≤ 8) (o : Bodies) : Out s w (bodyBytes s w o) o ∧
    ∀ e, s ≤ e → e < 8 * ((s + 7) / 8) → bitAt (bodyBytes s w o) e = false := by
  have l1 : (bitString (first s fun e => decide (o.1 e = 1))).length = (s + 7) / 8 := by rw [bitString_length, first_length _ hs]
  have l2 : ((first s o.2.1).flatMap bits).length = 32 * s := by rw [flat_bytes _ 32 bits_length, first_length _ hs]
  have low (e) (h : e < 8 * ((s + 7) / 8)) : bitAt (bodyBytes s w o) e = (first s fun e => decide (o.1 e = 1)).getD e false := by
    rw [← bitAt_bitString]
    exact bit_congr (by rw [bodyBytes, List.append_assoc, List.getElem?_append_left (by omega)])
  refine ⟨⟨?_, fun e h => ?_, fun e h => ?_, fun e h => ?_⟩, fun e h h' => ?_⟩
  · rw [bodyBytes, List.length_append, List.length_append, l1, l2, flat_bytes _ 1600 bits_length, first_length _ hw]
  · rw [low _ (by omega), List.getD_eq_getElem _ _ (by rwa [first_length _ hs]), first_at, decide_eq_true_iff]
  · rw [bodyBytes, List.append_assoc, ← l1, after_head, part_flat _ 32 bits_length _ _ _ (by rwa [first_length _ hs]), first_at]
  · rw [bodyBytes, ← l1, ← l2, ← List.length_append, after_head, ← List.append_nil (List.flatMap ..),
      part_flat _ 1600 bits_length _ _ _ (by rwa [first_length _ hw]), first_at]
  · rw [low _ h', List.getD_eq_default _ _ (by rwa [first_length _ hs])]
/-- The trimmed bytes are the encoding. -/
theorem Out.bytes (hs : s ≤ 64) (hw : w ≤ 8) (a : Out s w u o) : trimBits u s = bodyBytes s w o :=
  a.trim.ext hs hw (out_body hs hw o).1 (fun _ => trim_high u) (out_body hs hw o).2
theorem Out.of_bytes (hs : s ≤ 64) (hw : w ≤ 8) (h : trimBits u s = bodyBytes s w o) : Out s w u o :=
  Out.untrim (h ▸ (out_body hs hw o).1)
theorem Out.under (a : Out s w u o) : Out s w u (below s o.1, below s o.2.1, below w o.2.2) :=
  ⟨a.len, fun e h => by simpa only [below, if_pos h] using a.flags e h, fun e h => by simpa only [below, if_pos h] using a.keys e h,
    fun e h => by simpa only [below, if_pos h] using a.slots e h⟩
theorem out_zero (s : ℕ) : Out s 0 (zeros ((s + 7) / 8 + 32 * s + 1600 * 0)) 0 := by
  refine ⟨by simp, fun e _ => ?_, fun e h => ?_, fun e h => absurd h (by omega)⟩
  · simp only [bitAt, zeros, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp
  · rw [show (0 : Bodies).2.1 e = 0 from rfl, bits_zero]
    simp only [Fips204.part, zeros, List.drop_replicate, List.take_replicate]
    congr 1; omega
/-- A body is written at number t. -/
theorem Out.body (a : Out s w u o) {t : ℕ} (ht : t < s) (b : Bool) (x : ZMod 2) (hb : b ↔ x = 1) (k : Key) :
    Out s w (put (putBit u t b) ((s + 7) / 8 + 32 * t) (bits k))
      (fun e => if e.val = t then x else o.1 e, fun e => if e.val = t then k else o.2.1 e, o.2.2) := by
  have l := a.len
  have lk : (bits k).length = 32 := bits_length k
  have room : (s + 7) / 8 + 32 * t + (bits k).length ≤ (putBit u t b).length := by rw [putBit_len]; omega
  refine ⟨by rw [put_len room, putBit_len, l], fun e h => ?_, fun e h => ?_, fun e h => ?_⟩ <;> dsimp only
  · rw [bit_congr (put_off room (.inl (by omega))), putBit_bit (by omega)]
    split
    · exact hb
    · exact a.flags e h
  · split
    · rename_i c; rw [c, put_on (by omega) lk]
    · rw [← a.keys e h]
      exact part_congr fun i _ _ => (put_off room (by omega)).trans (putBit_off _ _ (by omega))
  · rw [← a.slots e h]
    exact part_congr fun i _ _ => (put_off room (by omega)).trans (putBit_off _ _ (by omega))
/-- A slot is written at number t. -/
theorem Out.slot (a : Out s w u o) {t : ℕ} (ht : t < w) (x : Ogive.Slot) :
    Out s w (put u ((s + 7) / 8 + 32 * s + 1600 * t) (bits x)) (o.1, o.2.1, fun e => if e.val = t then x else o.2.2 e) := by
  have l := a.len
  have lk : (bits x).length = 1600 := bits_length x
  have room : (s + 7) / 8 + 32 * s + 1600 * t + (bits x).length ≤ u.length := by omega
  refine ⟨by rw [put_len room, l], fun e h => ?_, fun e h => ?_, fun e h => ?_⟩ <;> dsimp only
  · rw [bit_congr (put_off room (.inl (by omega)))]; exact a.flags e h
  · rw [← a.keys e h]; exact part_congr fun i _ _ => put_off room (by omega)
  · split
    · rename_i c; rw [c, put_on (by omega) lk]
    · rw [← a.slots e h]; exact part_congr fun i _ _ => put_off room (by omega)
end Refine.Ogive.Play.Flags
