import NistP.GoSmall.Trace.Ideal
import NistP.GoSmall.Check.TraceFields
import NistP.GoSmall.Words.Spec
import NistP.GoSmall.Asm.Served
import NistP.Spec.P384
import NistP.Spec.P521
/-! # Cells as words (part of the statements) -/
namespace NistP.GoSmall.Trace.Link
set_option exponentiation.threshold 600
open Isa NistP.GoSmall.Words

inductive Data where
  | num (n : ℕ) | bytes (b : Bytes) | table (w : List W)
  | other (d : List ℕ)        -- states of the standard library's hash functions

variable (F : Forms) (p : ℕ)

def radix : ℕ := if F.heaviest = 1 then 64 else 58
/-- The bounds of an element in words. -/
def Bounded (c : ℕ) (x : List W) : Prop := if F.heaviest = 1 then Below 6 p x else if c < 16 then Weight c x else Tight x

def whole (c : ℕ) (x : List W) (v : ZMod p) : Prop := Bounded F p c x ∧ (val (radix F) x : ZMod p) = v ∧ (c = 34 → val (radix F) x < p)

def rep (c : ℕ) (x : List W) (v : ZMod p) : Prop :=
  if c / 16 = 1 then F.vec.Holds p c x v
  else if 48 ≤ c then ∃ y, whole F p 34 y v ∧ x = (List.range 3).map fun i => y.getD (c - 48 + i) 0
  else whole F p c x v

/-- Tables are in planes if `lanes`. -/
def is (lanes : Bool) : Data → List ℕ → Prop
  | _, [] => True
  | .num n, d => d = [n] ∧ n < 2 ^ 576
  | .bytes b, d => d = bytes b ∧ b.length < 2 ^ 63
  | .other e, a :: b :: l => e = a :: b :: l ∧ 3 ≤ a
  | .table w, secret :: len :: l => secret ≤ 1 ∧ w.length = len ∧ ∀ j (h : j < l.length),
      (∀ k ∈ F.place lanes secret len (j / 2) (j % 2), k < len) ∧
      rep F p (if lanes then F.vec.stored else 34) (if lanes then F.vec.entry w secret (j / 2) (j % 2) else (F.place lanes secret len (j / 2) (j % 2)).map (w.getD · 0)) l[j]
  | _, _ => False

def Data.truth : Data → Bool
  | .num n => n != 0
  | _ => false

def reserved : List String := ["words.setBytes", "words.fillBytes", "words.add", "words.isZero", "modulus.inRange", "modulus.reduce", "modulus.inverse", "modulus.inverseGeneric", "modulus.inverseByUnits", "modulus.mul",
  "curve.leftmost", "shape.digits", "words.sub", "words.halve", "words.setLimbs", "limbs.setWords", "^", "word", "byte", "touch", "==", "!=", "&", "|", ">>", "<<", "+", "uint64", "-uint64", "uint8", "len", "cut", "length", "bytes", "readDER", "writeDER",
  "copy", "clear", "make", "pooled", "PublicKey.standardVerify", "hashReset", "hashWrite", "hashSave", "hashLoad", "scanThree", "lent"]
def arithmetic : Elem → Bool
  | .cast .. | .join .. | .scale .. => false | _ => true
def cellsOf (t : Task) : List (List ℕ × List (List ℕ)) × List ℕ := (t.lanes.map fun x => (x.1.cells, x.2.srcs.map (·.cells)), t.junk)

theorem in_planes {L stride first i c size j} (h : j ∈ (inPlanes L stride first i c).cells) (b : first + stride * (L - 1) + i < size) : first ≤ j ∧ j < size := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
  have := Nat.mul_le_mul_left stride (Nat.le_sub_one_of_lt (List.mem_range.1 hk)); omega

/-- What the link uses of a field for vector code. -/
structure Fine (V : Vector) : Prop where
  names : ∀ n ∈ V.names, n ∉ reserved ∧ parts n = [n] ∧ n ≠ "element384" ∧ n ≠ "element521"
  ranges : ∀ c, (V.range c).length = (V.read (.replicate V.planes 0)).length ∧ ∀ r ∈ V.range c, r.1 ≤ 0 ∧ 0 ≤ r.2
  zero : ∀ r ∈ V.range 21, r = (0, 0)
  cut : V.cut / 16 = 1 ∧ V.stored / 16 = 1
  steady : ∀ u k l, (V.task u k l).map cellsOf = (V.task u (fun _ => 0) l).map cellsOf
  plain : ∀ u k l t, (∀ i, k i / 16 = 1) → V.task u k l = some t → ∀ x ∈ t.lanes, arithmetic x.2 ∧ ∀ y ∈ x.1 :: x.2.srcs, y.cls / 16 = 1
  scans : ∀ len off n l s, V.scan len off n l = some s → 0 < V.planes ∧ ∀ x ∈ s.lanes, x.1.cls / 16 = 1 ∧ x.2.1 < n ∧ x.2.2 ≤ 1
  /-- The cells that tasks and lookups name are those that `space` finds. -/
  inside : (∀ u l t, V.task u (fun _ => 0) l = some t → ∀ i ∈ t.written ++ t.sources, i < V.aside ∨ V.first ≤ i ∧ i < V.size) ∧
    ∀ len off n l s, V.scan len off n l = some s → ∀ i ∈ s.junk ++ s.lanes.flatMap (·.1.cells), i < V.aside ∨ V.first ≤ i ∧ i < V.size
  paced : ∀ u ∈ V.paced, ∀ k l, ∀ x < 2 ^ 64, V.task u k (l ++ [x]) = V.task u k (l ++ [0])
  /-- An entry whose places lie in the table is among the first len / (2·planes). -/
  entries : ∀ secret len i, (∀ k ∈ V.place secret len i 1, k < len) → 0 < V.planes → i < len / (2 * V.planes)

/-- A curve with its forms. -/
def Pair (C : Curve) (F : Forms) : Prop := C = P384 ∧ (∃ V, Fine V ∧ F = forms384 V) ∨ C = P521 ∧ ∃ V, Fine V ∧ F = forms521 V

variable {F p}
theorem val_zero (b : ℕ) : ∀ n, val b (.replicate n 0) = 0
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, val, val_zero b n]; rfl

theorem rep_whole {c x v} (hc : c < 16 ∨ 32 ≤ c ∧ c < 48) : rep F p c x v ↔ whole F p c x v := by rw [rep, if_neg (by omega), if_neg (by omega)]

theorem Pair.fine {C : Curve} (h : Pair C F) : Fine F.vec := by rcases h with ⟨-, _, f, rfl⟩ | ⟨-, _, f, rfl⟩ <;> exact f

theorem rep_mono {C : Curve} (h : Pair C F) {c c' l v} (le : F.layout.le c c') (r : rep F p c l v) : rep F p c' l v := by
  have w {a b : ℕ} (ab : a ≤ b) (x : Weight a l) : Weight b l := ⟨x.1, fun i hi => (x.2 i hi).trans (Nat.mul_le_mul_right _ ab)⟩
  have t (x : Tight l) : Weight 1 l := ⟨x.1, fun i hi => (x.2 i hi).trans (by split <;> decide)⟩
  simp only [Forms.layout, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at le
  rcases le with (((rfl | le) | ⟨⟨c1, c2⟩, le⟩) | le) | le
  · exact r
  · rw [rep_whole (by omega)] at r ⊢
    refine ⟨?_, r.2.1, by omega⟩
    have := r.1
    unfold Bounded at *
    rw [if_pos (show c < 16 by omega)] at this; rw [if_pos le.2]
    split at this <;> rename_i e
    exacts [(if_pos e).mpr this, (if_neg e).mpr (w le.1 this)]
  · rw [rep, if_pos c1] at r; rw [rep, if_pos c2]
    have l := ((h.fine.ranges c).1.trans (h.fine.ranges c').1.symm)
    refine ⟨r.1, List.forall₂_iff_get.2 ⟨r.2.1.length_eq.trans l, fun i i1 i2 => ?_⟩, r.2.2⟩
    have a := (List.forall₂_iff_get.1 r.2.1).2 i i1 (l ▸ i2)
    have b := List.all_eq_true.1 le ((F.vec.range c)[i]'(l ▸ i2), (F.vec.range c')[i]) (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.get_eq_getElem] at a b ⊢
    omega
  · rw [rep_whole (by omega)] at r ⊢
    refine ⟨?_, r.2.1, fun e => r.2.2 (by omega)⟩
    have := r.1
    unfold Bounded at *
    rw [if_neg (show ¬ c < 16 by omega)] at this; rwa [if_neg (show ¬ c' < 16 by omega)]
  · rw [rep_whole (by omega)] at r ⊢
    refine ⟨?_, r.2.1, by omega⟩
    have := r.1
    unfold Bounded at *
    rw [if_neg (show ¬ c < 16 by omega)] at this; rw [if_pos le.2]
    split at this <;> rename_i e
    exacts [(if_pos e).mpr this, (if_neg e).mpr (w le.1.2 (t this))]

theorem rep_zero {C : Curve} (h : Pair C F) (hp : 0 < p) (c : ℕ) : rep F p c (.replicate (F.layout.limbs c) 0) 0 := by
  have z : ∀ x ∈ F.vec.read (.replicate F.vec.planes 0), x = 0 := by unfold Vector.read; split <;> simp +contextual
  have g (n i) : (List.replicate n (0 : W)).getD i 0 = 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  have w (c) : whole F p c (.replicate F.words 0) 0 := by
    refine ⟨?_, by rw [val_zero, Nat.cast_zero], fun _ => (val_zero ..).trans_lt hp⟩
    rcases h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩
    · exact ⟨rfl, (val_zero ..).trans_lt hp⟩
    · refine (if_neg (show ¬ 7 = 1 by decide)).mpr ?_
      split <;> exact ⟨rfl, fun i _ => (congrArg BitVec.toNat (g 9 i)).trans_le (Nat.zero_le _)⟩
  unfold rep Forms.layout
  simp only
  split
  · refine ⟨List.length_replicate, List.forall₂_iff_get.2 ⟨(h.fine.ranges c).1.symm, fun i i1 i2 => ?_⟩, ?_⟩
    · rw [z _ (List.get_mem ..)]; exact (h.fine.ranges c).2 _ (List.get_mem ..)
    · rw [List.sum_eq_zero, mul_zero]; intro x hx; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx; simp [z _ (List.of_mem_zip he).2]
  · split
    · exact ⟨_, w 34, by simp only [g]; rfl⟩
    · exact w c

/-- STATUS: what the statements call a clear workspace has zero words only. -/
theorem zeros {C : Curve} (h : Pair C F) {c x} (hc : c = 0 ∨ c = 21) (r : rep F C.p c x 0) : ∀ w ∈ x, w = 0 := by
  have v (b) : ∀ x : List W, val b x = 0 → ∀ w ∈ x, w = 0 := fun x => by
    induction x with
    | nil => simp
    | cons a l ih =>
      intro e
      rw [val, Nat.add_eq_zero_iff, Nat.mul_eq_zero] at e
      exact List.forall_mem_cons.2 ⟨BitVec.eq_of_toNat_eq e.1, ih (e.2.resolve_left (by positivity))⟩
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  rcases hc with rfl | rfl
  · rw [rep_whole (by omega)] at r
    rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩
    · exact v 64 x (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).1 r.2.1) r.1.2) _ hw
    · have b : Weight 0 x := r.1
      have := b.2 i (b.1 ▸ hi)
      exact BitVec.eq_of_toNat_eq (by simpa [List.getD_eq_getElem?_getD, hi] using this)
  · have z : ∀ l ∈ F.vec.read x, l = 0 := fun l hl => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
      have := (List.forall₂_iff_get.1 (show F.vec.Holds C.p 21 x 0 from r).2.1).2 j hj ((show F.vec.Holds C.p 21 x 0 from r).2.1.length_eq ▸ hj)
      rw [h.fine.zero _ (List.get_mem ..)] at this
      simp only [List.get_eq_getElem] at this; omega
    generalize x[i] = w at hw
    unfold Vector.read at z
    split at z
    · exact BitVec.eq_of_toNat_eq (by simpa using z _ (List.mem_map_of_mem hw))
    · exact BitVec.eq_of_toInt_eq (z _ (List.mem_map_of_mem hw))
    · have a := congrArg BitVec.toNat (BitVec.eq_of_toInt_eq (y := 0) (z _ (List.mem_append_left _ (List.mem_map_of_mem hw))))
      have b := congrArg BitVec.toNat (BitVec.eq_of_toInt_eq (y := 0) (z _ (List.mem_append_right _ (List.mem_map_of_mem hw))))
      have := w.isLt
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat] at a b
      exact BitVec.eq_of_toNat_eq (by simp; omega)

abbrev impl {C : Curve} (h : Pair C F) (lanes : Bool) : Impl C.p where
  toLayout := F.layout
  prime := by rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> rfl
  Cell := W
  Data := Data
  zero := 0
  rep := rep F C.p
  is := is F C.p lanes
  truth := Data.truth
  rep_mono := rep_mono h
  rep_zero := rep_zero h C.p_prime.pos
  truth_is {d n} h := by cases d <;> simp_all [is, bytes, Data.truth]

end NistP.GoSmall.Trace.Link
