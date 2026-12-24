import Refine.LargeEngine.Proof.Power.Forms
import Refine.LargeEngine.Proof.Power.Steps
import Refine.LargeEngine.Proof.Pointed.Coords
/-! # The readings of the check rings modulo 2^32 and 2^64, as sums -/
noncomputable section
namespace Refine.LargeEngine.Power
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Finset Refine.SeedEngine Refine.SeedEngine.Polys
open Refine.LargeEngine.Poly Refine.LargeEngine.Proof
open large_engine.base (Ring)
variable {Self : Type} {ty : UScalarTy} {ρ : Ring}

/-- A word in the ring R. -/
abbrev wd (R : Type) [CommRing R] {ty : UScalarTy} : UScalar ty → R := num R (·.val)
/-- The ring ρ holds one value in each word of the type ty. -/
structure Wordy (ρ : Ring) (ty : UScalarTy) : Prop where
  per : per ρ = 1
  coords : coords ρ = 8
  degree : degreeOf ρ = 256
  size : size ρ = 2 ^ ty.numBits
  lane : ∀ (l : List (UScalar ty)) i, lane ρ l i = (nats l).getD i 0
  notQ : ρ ≠ .Q
  notHuge : ρ ≠ .Huge
  root : modulusK (ex ρ) = 0
  two : (2 : Chk ρ) ^ ty.numBits = 0
  knot : ∀ m, knot ρ m = digits (ex ρ) m
  width : Width ρ (bitsOf ρ)
/-- The parts compute in the ring ρ. -/
structure Kind (P : Parts Self ty) (ρ : Ring) : Prop extends Wordy ρ ty where
  held : HeldLaws P.H ρ
  plain : Plain (old P.I) ty.numBits (·.val)
  ring : P.ring = ρ
  four : 4 ≤ ty.numBits
  one : P.one.val = 1
  zero : ∀ a ∈ P.zero.val, a.val = 0
  none : ∀ a ∈ P.none.val, ∀ b ∈ a.val, b.val = 0
  inverse : ∀ a, IsUnit (ev (wd (Chk ρ)) (ex ρ) a) →
    poly.inverse P.I a P.bits ⦃ r => ev (wd (Chk ρ)) (ex ρ) r = Ring.inverse (ev (wd (Chk ρ)) (ex ρ) a) ⦄
  powers : ∀ e, IsSmall e 8 → poly.powers P.I e P.bits ⦃ r => r.val.length = 8 ∧ ∀ c < 8, rd (ev (wd (Chk ρ)) (ex ρ)) r.val c = rootOf ρ ^ c ⦄
  low : ∀ a, poly.low P.I a ⦃ r => (MeetsNode .Bit (elK r) ↔ MeetsNode ρ (ev (wd (Chk ρ)) (ex ρ) a)) ⦄

theorem rd_across {R : Type} [CommRing R] (φ : UScalar ty → R) (l : List (Array (UScalar ty) 8#usize)) {c : ℕ} (hc : c < 8) (i : ℕ) :
    rd φ (across l c) i = rd (cell φ c) l i := by
  simp only [rd, across, List.getElem?_map]
  cases l[i]? with
  | none => rfl
  | some a =>
    have : c < a.val.length := by rw [len_array]; exact hc
    simp only [Option.map_some, Option.getD_some, cell, ← rd_get this, getElem!_pos a.val c this]
theorem rd_zero {R : Type} [CommRing R] {l : List (UScalar ty)} (h : ∀ a ∈ l, a.val = 0) (i : ℕ) : rd (wd R) l i = 0 := by
  by_cases c : i < l.length
  · rw [← rd_get c, wd, num, h _ (List.getElem_mem c), Nat.cast_zero]
  · exact rd_past (by omega)
theorem rd_none {R : Type} [CommRing R] {l : List (Array (UScalar ty) 8#usize)} (h : ∀ a ∈ l, ∀ b ∈ a.val, b.val = 0) (c i : ℕ) :
    rd (cell (wd R) c) l i = 0 := by
  by_cases g : i < l.length
  · rw [← rd_get g]; exact rd_zero (h _ (List.getElem_mem g)) c
  · exact rd_past (by omega)

namespace Wordy
variable (K : Wordy ρ ty)
include K
theorem lane_rd (R : Type) [CommRing R] (l : List (UScalar ty)) (i : ℕ) : (LargeEngine.lane ρ l i : R) = rd (wd R) l i := by
  rw [K.lane, rd_num, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]; rfl
theorem see_rd (l : List (UScalar ty)) (i : ℕ) : see ρ l i = rd (wd _) l i := K.lane_rd _ l i
theorem reduced (l : List (UScalar ty)) : Reduced ρ l := fun i => by
  rw [K.lane, K.size, List.getD_eq_getElem?_getD, nats, List.getElem?_map]
  cases l[i]? with
  | none => exact Nat.two_pow_pos _
  | some a => exact a.hBounds
theorem twoZ : (2 : ZMod (LargeEngine.size ρ)) ^ ty.numBits = 0 := by
  have := ZMod.natCast_self (LargeEngine.size ρ)
  rw [← this]; conv_rhs => enter [1]; rw [K.size]
  simp
/-- Values as elements of the check ring. -/
def up : ZMod (LargeEngine.size ρ) →+* Chk ρ :=
  ZMod.castHom (m := ringChar (Chk ρ)) (ringChar.dvd (by rw [K.size]; simpa using K.two)) (Chk ρ)
theorem rd_up {N : Usize} (l : List (Array (UScalar ty) N)) (c i : ℕ) : K.up (rd (cell (wd _) c) l i) = rd (cell (wd _) c) l i := by
  rw [rd_map]
  congr 1
  funext a
  rw [cell, cell, rd_map, num_map]
theorem rd_lift (l : List (UScalar ty)) (i : ℕ) : K.up (rd (wd _) l i) = rd (wd _) l i := by rw [rd_map, num_map]
theorem words (n : ℕ) : wordsFor ρ n = n := by simp [wordsFor, K.per]
theorem value_up {a : U64} {v : ℤ} (h : IsValue ρ a v) : w64 (Chk ρ) a = v := by
  simpa only [map_intCast, map_natCast, w64, num] using congrArg K.up h.2
theorem values_at {p : Element} {v : ℕ → ℤ} (h : AreValues ρ p v) {c : ℕ} (hc : c < 8) : rd (w64 (Chk ρ)) p.val c = v c := by
  have l : c < p.val.length := by rw [len_array]; exact hc
  rw [← rd_get l, ← getElem!_pos p.val c l]
  exact K.value_up (h c (K.coords ▸ hc))
theorem chk_iff {d : ℕ} {l : List (UScalar ty)} {y : Chk ρ} : IsChk ρ d l y ↔ sm (ex ρ) d (rd (wd _) l) = y := by
  rw [IsChk, and_iff_right (K.reduced l), along_sm, sm_congr fun i _ => K.lane_rd _ l i]
theorem across_iff {d c : ℕ} (hc : c < 8) {l : List (Array (UScalar ty) 8#usize)} {y : Chk ρ} :
    IsChk ρ d (across l c) y ↔ sm (ex ρ) d (rd (cell (wd _) c) l) = y := by
  rw [K.chk_iff, sm_congr fun i _ => rd_across _ l hc i]
theorem shows_iff {c n : ℕ} (hc : c < 8) {l : List (Array (UScalar ty) 8#usize)} (h : l.length = n) {f : ℕ → ℤ} :
    Shows ρ n (across l c) f ↔ ∀ t < n, rd (cell (wd (ZMod (LargeEngine.size ρ))) c) l t = f t := by
  rw [Shows, and_iff_right (K.reduced _), K.per, one_mul, across, List.length_map, h]
  exact forall₂_congr fun t ht => by rw [if_pos ht, K.see_rd, ← across, rd_across _ l hc]
theorem one_iff {a} {y : Chk ρ} : (readPower ρ ty).one a y ↔ ev (wd _) (ex ρ) a = y := K.chk_iff
theorem ten_iff {a} {f : Ten ρ} : (readPower ρ ty).ten a f ↔ ∀ c < 8, ev (cell (wd _) c) (ex ρ) a = f c :=
  forall₂_congr fun _ hc => K.across_iff hc
theorem sum_iff {a} {f : Ten ρ} : (readPower ρ ty).sum a f ↔ ∃ s, a.val = [s] ∧ ∀ c < 8, ev (cell (wd _) c) (ex ρ) s = f c :=
  exists_congr fun _ => and_congr_right fun _ => forall₂_congr fun _ hc => K.across_iff hc
theorem group_iff {a} {g : Grid} : (readPower ρ ty).group a g ↔ g.count ≤ 256 ∧ a.val.length = g.count ∧
    ∀ c < 8, ∀ t < g.count, rd (cell (wd (ZMod (LargeEngine.size ρ))) c) a.val t = g.val c t :=
  and_congr_right fun _ => and_congr_right fun h => forall₂_congr fun _ hc => K.shows_iff hc h
theorem turns_iff {a} {g : Grid} : (readPower ρ ty).turns a g ↔ g.count ≤ 512 ∧ a.val.length = 8 * g.count ∧
    ∀ c < 8, ∀ d < 8, ∀ t < g.count, rd (cell (wd (ZMod (LargeEngine.size ρ))) d) a.val (c * g.count + t) = turned ρ g c d t :=
  and_congr_right fun _ => and_congr_right fun h => forall₂_congr fun c hc => forall₂_congr fun d hd => by
    have : (c + 1) * g.count ≤ 8 * g.count := Nat.mul_le_mul_right _ hc
    rw [Nat.succ_mul] at this
    rw [K.shows_iff hd (by rw [List.length_take, List.length_drop]; omega)]
    exact forall₂_congr fun t ht => by rw [rd_take, if_pos ht, rd_drop]
theorem ofCoefs_sm (f : ℕ → ℤ) : ofCoefs ρ f = sm (ex ρ) 256 fun i => (f i : Chk ρ) := by rw [ofCoefs, K.degree]; rfl
theorem tensor_sm (g : Grid) (c : ℕ) : tensor ρ g c = sm (ex ρ) 256 fun t => if t < g.count then (g.val c t : Chk ρ) else 0 := by
  rw [tensor, K.ofCoefs_sm]
  exact sm_congr fun t _ => by split <;> simp
/-- Entries that show a grid, with zeros after them, are its element. -/
theorem ev_tensor {a : List (Ln ty)} {g : Grid} {c : ℕ} (h : ∀ t < g.count, rd (cell (wd (ZMod (LargeEngine.size ρ))) c) a t = g.val c t)
    {f : ℕ → Chk ρ} (e : ∀ t < 256, f t = if t < g.count then rd (cell (wd _) c) a t else 0) : sm (ex ρ) 256 f = tensor ρ g c := by
  rw [K.tensor_sm]
  refine sm_congr fun t ht => (e t ht).trans ?_
  split
  · rw [← K.rd_up, h t ‹_›, map_intCast]
  · rfl

/-! ## Points -/
theorem point_coord (g : Grid) (t : ℕ) {d : ℕ} (hd : d < 8) : (coord ρ (g.point ρ 0 t) d : ZMod (LargeEngine.size ρ)) = g.val d t := by
  rw [Grid.point, coord_elem_mod _ (K.coords ▸ hd), zero_mul, zero_add]
theorem coord_zed (y : Pt ρ) {d : ℕ} (hd : d < 8) :
    (coord ρ (zed ρ * y) d : ZMod (LargeEngine.size ρ)) = dbl (fun c => (coord ρ y c : ZMod (LargeEngine.size ρ))) d := by
  have : zed ρ * y = elem ρ (dbl (coord ρ y)) := by
    conv_lhs => rw [← elem_coord y]
    simp only [elem, K.coords, sum_range_succ, range_zero, sum_empty, dbl]
    norm_num
    linear_combination (coord ρ y 7 : Pt ρ) * zed_eight K.notQ
  rw [this, coord_elem_mod _ (K.coords ▸ hd)]
  simp only [dbl]
  split_ifs <;> simp
theorem turned_zero (g : Grid) (t : ℕ) {d : ℕ} (hd : d < 8) : (turned ρ g 0 d t : ZMod (LargeEngine.size ρ)) = g.val d t := by
  rw [turned, pow_zero, one_mul, K.point_coord g t hd]
theorem turned_succ (g : Grid) (c t : ℕ) {d : ℕ} (hd : d < 8) :
    (turned ρ g (c + 1) d t : ZMod (LargeEngine.size ρ)) = dbl (fun k => (turned ρ g c k t : ZMod (LargeEngine.size ρ))) d := by
  rw [turned, pow_succ', mul_assoc, K.coord_zed _ hd]; rfl
theorem turned_sum (g : Grid) (t d : ℕ) (v : ℕ → ℤ) : (coord ρ (g.point ρ 0 t * elem ρ v) d : ZMod (LargeEngine.size ρ)) =
    ∑ c ∈ range 8, (turned ρ g c d t : ZMod (LargeEngine.size ρ)) * v c := by
  rw [coord_mul_elem, K.coords]
  exact sum_congr rfl fun c _ => by rw [turned, mul_comm (zed ρ ^ c)]
theorem turned_congr {g h : Grid} (e : Grid.Same ρ g h) (c d : ℕ) {t : ℕ} (ht : t < g.count) :
    (turned ρ g c d t : ZMod (LargeEngine.size ρ)) = turned ρ h c d t := by
  refine near_of_dvd ?_ d
  rw [← mul_sub]
  exact (elem_near fun k hk => by simpa using e.2 k hk t ht).mul_left _
end Wordy

namespace Kind
variable {P : Parts Self ty} (K : Kind P ρ)
include K
theorem onR : Polys.Laws (old P.I) (wd (Chk ρ)) := K.plain.laws _ K.two
theorem onZ : Polys.Laws (old P.I) (wd (ZMod (LargeEngine.size ρ))) := K.plain.laws _ K.twoZ
end Kind

end Refine.LargeEngine.Power
