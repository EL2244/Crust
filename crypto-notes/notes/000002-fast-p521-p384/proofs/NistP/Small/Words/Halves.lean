import NistP.Small.Words.Bridge
import NistP.Small.Words.Eights
import NistP.Spec.P521
import NistP.Arith.LanesLink
import NistP.Cert.Inv.Bridge
import Mathlib.Data.List.GetD
/-! # Elements in signed halves of words (gen/neon521.go) -/
namespace NistP.Small
variable [rt : Routines]
open Isa NistP.Arith NistP.SmallBase.Trace

/-- Limb i of an element lies in a half of its word number (halves i).1. -/
def halves : List (ℕ × Lanes.Part) := [0, 1, 6, 2, 3, 7, 4, 5, 8].map (·, .lo) ++ [0, 1, 6, 2, 3, 7, 4, 5, 8].map (·, .hi)
/-- The most that limb i may be in size. -/
def most29 (i : ℕ) : ℤ := if i < 17 then 2 ^ 28 + 2 ^ 6 else 2 ^ 27 + 2 ^ 6
def limb29 (l : List W) (i : ℕ) : ℤ := ((Lanes.pick halves l).getD i 0).toInt
def Fits29 (l : List W) : Prop := l.length = 9 ∧ ∀ i < 18, |limb29 l i| ≤ most29 i
def value29 (l : List W) : ℤ := ((List.range 18).map fun i => 2 ^ (29 * i) * limb29 l i).sum

/-- One class of bounds (part of the statements). -/
def halves521 : Format params521.p where
  le _ _ := true
  rep _ l v := Fits29 l ∧ (value29 l : ZMod params521.p) = v
  is := Tabled 9 fun l v => Fits29 l ∧ (value29 l : ZMod params521.p) = v
  rep_mono _ r := r

/-- Column i of a product lies in word number (columns i). -/
def columns : List (ℕ × Lanes.Part) := (List.range 18).map fun i => (2 * (i % 9) + i / 9, .word)
/-- Strewn values at the bits 29i, in these places and within these bounds -/
def Strewn (n : ℕ) (at' : List (ℕ × Lanes.Part)) (most : ℕ → ℤ) (l : List W) (v : ZMod params521.p) : Prop :=
  l.length = n ∧ (∀ i < 18, |((Lanes.pick at' l).getD i 0).toInt| ≤ most i) ∧ ((((List.range 18).map fun i => 2 ^ (29 * i) * ((Lanes.pick at' l).getD i 0).toInt).sum : ℤ) : ZMod params521.p) = v
def usual (c : ℕ) : Bool := c != 4 && c != 9 && c != 10 && c != 5

/-- The same; the class 4 for a sum without a carry, 5 for zeros, 9 for an element in words, as TWICE keeps η, and 10 for columns, as STEP keeps w (part of the statements). -/
def neon521 : Format params521.p where
  le c d := c == d || (usual c || c == 5) && (usual d || d == 4)
  rep c := if c = 9 then sve521.rep 0 else if c = 10 then Strewn 18 columns fun _ => 34 * 2 ^ 56 else if c = 4 then Strewn 9 halves (2 * most29 ·) else if c = 5 then Strewn 9 halves fun _ => 0 else halves521.rep 0
  is := halves521.is
  rep_mono {c d} l v h r := by
    simp only [usual, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    obtain rfl | ⟨a, b⟩ := h
    · exact r
    have pos (i) : 0 ≤ most29 i := by unfold most29; split <;> decide
    replace r : halves521.rep 0 l v := by
      rcases a with ⟨⟨⟨a, b⟩, e⟩, g⟩ | rfl
      · simpa only [if_neg a, if_neg b, if_neg e, if_neg g] using r
      · exact ⟨⟨r.1, fun i hi => (r.2.1 i hi).trans (pos i)⟩, r.2.2⟩
    rcases b with ⟨⟨⟨x, y⟩, z⟩, w⟩ | rfl
    · simpa only [if_neg x, if_neg y, if_neg z, if_neg w] using r
    · exact ⟨r.1.1, fun i hi => by have := r.1.2 i hi; have := pos i; unfold limb29 at *; dsimp only; omega, r.2⟩

def Lane.halves (L : Lane) : Bool := L.ins.all (fun | .elem c _ => usual c | _ => true) && L.outs.all fun | .elem c .. => usual c | _ => true

theorem rep_usual {c} (h : usual c) : neon521.rep c = halves521.rep c := by
  simp only [usual, Bool.and_eq_true, bne_iff_ne] at h; simp only [neon521, if_neg h.1.1.1, if_neg h.1.1.2, if_neg h.1.2, if_neg h.2]; rfl

omit rt in
theorem Lane.Holds.neon {D x y} {L : Lane} (h : L.Holds halves521 D x y) (k : L.halves := by decide) : L.Holds neon521 D x y := fun fx vs hv => by
  simp only [Lane.halves, Bool.and_eq_true, List.all_eq_true] at k
  have := h fx vs (List.forall₂_iff_zip.2 ⟨hv.length_eq, fun {a v} m => by
    have := k.1 a (List.of_mem_zip m).1
    have h := (List.forall₂_iff_zip.1 hv).2 m
    cases a <;> first | exact h | simpa only [Arg.Holds, rep_usual this] using h⟩)
  intro ds pre o ho
  have h := this pre o ho
  have := k.2 o ho
  cases o <;> first | exact h | simpa only [Out.Holds, rep_usual this] using h

/-! ## Table lookups -/

def scans521 : Scans := ⟨9, fun _ _ _ => 0, 0, 0, []⟩

theorem look521 {R} {F : Calls} (f : Fn) (s : Seek) (x : List W) (h : s.eightOk 9 f = true) :
    (s.lane scans521).Holds (p := P521.p) neon521 (ideal P521 R) x ((List.range f.outs.length).map ((f.eval F x).getD · 0)) := look_eights (T := scans521) rfl f s x h

/-! ## From the checker of lanes -/
open NistP.Cert.Inv

def halvesAt (s : ℕ) : List (ℕ × Lanes.Part) := halves.map fun e => (s + e.1, e.2)
def side29 (k : ℕ) : Side :=
  ⟨(List.range (18 * k)).map fun i => (i, ⟨-most29 (i % 18), most29 (i % 18)⟩), [], (List.range k).map fun j => (List.range 18).map fun i => (18 * j + i, 2 ^ (29 * i)), [], []⟩
def plain (n : ℕ) : List (ℕ × Lanes.Part) := (List.range n).map (·, .word)

omit rt in
theorem pick_plain (n : ℕ) (x : List W) : Lanes.pick (plain n) x = (List.range n).map (x.getD · 0) := by simp [Lanes.pick, plain, Lanes.Part.get]

omit rt in
theorem pick_at (s : ℕ) (x : List W) : Lanes.pick (halvesAt s) x = Lanes.pick halves (words x (List.range' s 9)) := by
  simp [Lanes.pick, halvesAt, halves, words, List.range']

omit rt in
theorem valWith_map (v : ℕ → ℤ) (s : ℕ) (c : ℕ → ℤ) : ∀ l : List ℕ, valWith v (l.map fun i => (s + i, c i)) = (l.map fun i => c i * v (s + i)).sum
  | [] => rfl
  | _ :: l => by simp [valWith, valWith_map v s c l]

omit rt in
theorem side29_iff {k : ℕ} (ok : (signedOk (side29 k).words && (side29 k).elems.all (allRanged (side29 k).words)) = true) (y : List W) :
    ((side29 k).InRange y ↔ ∀ i < 18 * k, |sAt y i| ≤ most29 (i % 18)) ∧
      ((side29 k).InRange y → (side29 k).vals y = (List.range k).map fun j => ((List.range 18).map fun i => 2 ^ (29 * i) * sAt y (18 * j + i)).sum) := by
  simp only [Bool.and_eq_true] at ok
  have w : (side29 k).InRange y ↔ Cert.Inv.Within (side29 k).words y := by
    rw [← within_iff ok.1]; simp [Side.InRange, side29]
  refine ⟨w.trans (by simp [Cert.Inv.Within, side29, abs_le]), fun h => ?_⟩
  simp only [Side.vals, val_eq, int_eq ok.1 (w.1 h)]
  rw [List.map_congr_left fun e he => valWith_signed y (List.all_eq_true.1 ok.2 e he)]
  simp only [side29, List.map_map, Function.comp_def, valWith_map]

omit rt in
theorem one29 (l : List W) : ((side29 1).InRange (Lanes.pick halves l) ↔ ∀ i < 18, |limb29 l i| ≤ most29 i) ∧
    ((side29 1).InRange (Lanes.pick halves l) → (side29 1).vals (Lanes.pick halves l) = [value29 l]) := by
  obtain ⟨a, b⟩ := side29_iff (k := 1) (by decide +kernel) (Lanes.pick halves l)
  exact ⟨a.trans (forall₂_congr fun i hi => by rw [Nat.mod_eq_of_lt hi]; rfl), fun h => (b h).trans (by simp [value29, limb29, sAt])⟩

omit rt in
theorem two29 {l m : List W} (a : Fits29 l) (b : Fits29 m) : (side29 2).InRange (Lanes.pick halves l ++ Lanes.pick halves m) ∧
    (side29 2).vals (Lanes.pick halves l ++ Lanes.pick halves m) = [value29 l, value29 m] := by
  obtain ⟨c, d⟩ := side29_iff (k := 2) (by decide +kernel) (Lanes.pick halves l ++ Lanes.pick halves m)
  have n (l) : (Lanes.pick halves l).length = 18 := by simp [Lanes.pick, halves]
  have e1 (i) (hi : i < 18) : sAt (Lanes.pick halves l ++ Lanes.pick halves m) i = limb29 l i := by rw [sAt, List.getD_append _ _ _ _ (by rw [n]; exact hi)]; rfl
  have e2 (i) : sAt (Lanes.pick halves l ++ Lanes.pick halves m) (18 + i) = limb29 m i := by
    rw [sAt, List.getD_append_right _ _ _ _ (by rw [n]; omega), n, Nat.add_sub_cancel_left]; rfl
  have r := c.2 fun i hi => by
    by_cases h : i < 18
    · rw [e1 i h, Nat.mod_eq_of_lt h]; exact a.2 i h
    · obtain ⟨j, rfl⟩ : ∃ j, i = 18 + j := ⟨i - 18, by omega⟩
      rw [e2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; exact b.2 j (by omega)
  refine ⟨r, (d r).trans ?_⟩
  simp only [List.range_succ (n := 1), List.range_one, List.cons_append, List.nil_append, List.map_cons, List.map_nil, mul_zero, zero_add, mul_one, e2, value29]
  rw [List.map_congr_left fun i hi => by rw [e1 i (List.mem_range.1 hi)]]

variable {D : Ideal} {f : List W → List W} {x : List W}
local notation "p" => params521.p
local notation "y" => List.map (fun i => List.getD (f x) i 0) (List.range 9)

omit rt in
theorem out29 {v : List (ZMod p)} {z} (h : (side29 1).InRange (Lanes.pick halves (f x)) ∧ (side29 1).res p (Lanes.pick halves (f x)) = v) (e : v = [z]) (c : ℕ) :
    halves521.rep c (words y (List.range 9)) z := by
  have w : Lanes.pick halves (words y (List.range 9)) = Lanes.pick halves (f x) := by simp [Lanes.pick, halves, words]
  obtain ⟨a, b⟩ := one29 (words y (List.range 9))
  rw [w] at a b
  refine ⟨⟨by simp [words], a.1 h.1⟩, ?_⟩
  have := h.2
  rw [Side.res, b h.1, e] at this
  exact List.head_eq_of_cons_eq this

omit rt in
theorem pick_first (x : List W) : Lanes.pick halves x = Lanes.pick halves (words x (List.range 9)) := by simp [Lanes.pick, halves, words]

omit rt in
theorem unary29 {g} (h : Lanes.Refines p halves halves (side29 1) (side29 1) f g) {e : Expr} (hg : ∀ v r, g [v.1] = [e.value [v] r]) (c d : ℕ) :
    Lane.Holds halves521 D x y ⟨"", [.elem c (List.range 9)], [.elem d (List.range 9) e], []⟩ := by
  refine Lane.plain ?_
  rintro _ (_ | ⟨hv, ⟨⟩⟩) _ (_ | ⟨_, ⟨⟩⟩)
  obtain ⟨a, b⟩ := one29 (words x (List.range 9))
  have r := a.2 hv.1.1.2
  rw [← pick_first] at r b
  refine out29 (h x r) ?_ d
  rw [Side.res, b r, ← hg, ← hv.1.2]; rfl

omit rt in
theorem binary29 {g} (h : Lanes.Refines p (halves ++ halvesAt 9) halves (side29 2) (side29 1) f g) {e : Expr} (hg : ∀ v w r, g [v.1, w.1] = [e.value [v, w] r]) (b c d : ℕ) :
    Lane.Holds halves521 D x y ⟨"", [.elem b (List.range 9), .elem c (List.range' 9 9)], [.elem d (List.range 9) e], []⟩ := by
  refine Lane.plain ?_
  rintro _ (_ | ⟨hv, _ | ⟨hw, ⟨⟩⟩⟩) _ (_ | ⟨_, ⟨⟩⟩)
  obtain ⟨r, v⟩ := two29 hv.1.1 hw.1.1
  have e : Lanes.pick (halves ++ halvesAt 9) x = Lanes.pick halves (words x (List.range 9)) ++ Lanes.pick halves (words x (List.range' 9 9)) := by
    rw [← pick_first, ← pick_at]; exact List.map_append
  rw [← e] at r v
  refine out29 (h x r) ?_ d
  rw [Side.res, v, ← hg, ← hv.1.2, ← hw.1.2]; rfl

omit rt in
/-- With zeros for its first operand. -/
theorem second29 {g} (h : Lanes.Refines p (halves ++ halvesAt 9) halves (side29 2) (side29 1) f g) {e : Expr} (hg : ∀ w r, g [0, w.1] = [e.value [w] r]) (c d : ℕ) :
    Lane.Holds halves521 D x y ⟨"", [.elem c (List.range' 9 9)], [.elem d (List.range 9) e], (List.range 9).map (·, 0)⟩ := by
  intro fx
  refine Lane.plain ?_ fx
  rintro _ (_ | ⟨hw, ⟨⟩⟩) _ (_ | ⟨_, ⟨⟩⟩)
  have z : words x (List.range 9) = .replicate 9 0 := List.eq_replicate_iff.2 ⟨by simp [words], fun w hw => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw; exact fx (i, 0) (List.mem_map_of_mem hi)⟩
  obtain ⟨r, v⟩ := two29 (l := words x (List.range 9)) (z ▸ ⟨rfl, by decide +kernel⟩) hw.1.1
  have e : Lanes.pick (halves ++ halvesAt 9) x = Lanes.pick halves (words x (List.range 9)) ++ Lanes.pick halves (words x (List.range' 9 9)) := by
    rw [← pick_first, ← pick_at]; exact List.map_append
  rw [← e] at r v
  refine out29 (h x r) ?_ d
  rw [Side.res, v, ← hg, ← hw.1.2, z, show value29 (.replicate 9 0) = 0 by decide +kernel, List.map, Int.cast_zero]; rfl

variable {R : P521.S} {I O : Side}

theorem set29 (h : Lanes.Refines p (plain 9) halves I (side29 1) f id) (i : linkIn I [.number (List.range 9) p]) (d : ℕ) :
    Lane.Holds halves521 (ideal P521 R) x y ⟨"set", [.data 0 (List.range 9)], [.elem d (List.range 9) (.cast 0)], []⟩ := by
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨hv, ⟨⟩⟩) pre _ (_ | ⟨_, ⟨⟩⟩)
  have hv : _ = [number (words x (List.range 9))] := hv
  simp only [List.map, hv, ideal, asks] at pre
  have w : words (Lanes.pick (plain 9) x) (List.range 9) = words x (List.range 9) := by rw [pick_plain]; exact words_range fun i hi => List.mem_range.1 hi
  obtain ⟨r, v⟩ := in_range (x := Lanes.pick (plain 9) x) i (.cons (number_holds (w.symm ▸ pre)) .nil)
  refine out29 (h x r) ?_ d
  simp only [Side.res, v, w, Expr.value, hv, ideal, gives, id, List.map, List.getD_cons_zero, List.headD_cons, Int.cast_natCast]

/-- Limbs are joined to a number below 2p, which is then reduced. -/
theorem get29 {j : List W → List W} (h : Lanes.Refines p halves (plain 9) (side29 1) O j id) (o : linkOut O 9 1 [.result (List.range 9) (some (2 * p))])
    (lj : ∀ x, (j x).length = 9) (lf : (f x).length = 9) (hf : number (j x) < 2 * p → number (f x) = number (j x) % p) (c : ℕ) :
    Lane.Holds halves521 (ideal P521 R) x y ⟨"id", [.elem c (List.range 9)], [.data 0 (List.range 9) 0], []⟩ := by
  haveI : NeZero p := ⟨P521.p_prime.ne_zero⟩
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨hv, ⟨⟩⟩) - _ (_ | ⟨_, ⟨⟩⟩)
  obtain ⟨a, b⟩ := one29 (words x (List.range 9))
  have r := a.2 hv.1.1.2
  rw [← pick_first] at r b
  obtain ⟨r', e⟩ := h x r
  rw [pick_plain, Cert.Inv.range_map_getD (lj x)] at r' e
  obtain ⟨_, _ | ⟨t, _ | _⟩, v⟩ := out_range o r'
  rw [Cert.Inv.range_map_getD (lj x)] at t
  obtain ⟨t1, t2⟩ := result_holds t
  rw [show words (j x) (List.range 9) = j x from Cert.Inv.range_map_getD (lj x)] at t1
  subst t1
  simp only [Side.res, v, b r, id, List.map, one_mul, Int.cast_natCast, List.cons.injEq, and_true] at e
  simp only [Out.Holds, Format.has, if_true, List.map, ideal, gives, List.getD_cons_zero, hv.2, Cert.Inv.range_map_getD lf]
  rw [show words (f x) (List.range 9) = f x from Cert.Inv.range_map_getD lf, hf (t2 _ rfl)]
  exact congrArg ([·]) (val_of (Nat.mod_lt _ P521.p_prime.pos) (by rw [ZMod.natCast_mod]; exact e.trans hv.1.2)).symm

end NistP.Small
