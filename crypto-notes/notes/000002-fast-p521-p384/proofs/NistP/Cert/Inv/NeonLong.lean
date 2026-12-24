import NistP.Cert.Inv.NeonShort
import NistP.Cert.Inv.NeonSpecs
import NistP.Cert.Inv.Bridge
import NistP.Arith.Sound
import NistP.Arith.LanesSound
import NistP.Inversion.InverseLag
/-! # The long numbers of the inversion in NEON lanes -/
namespace NistP.Cert.Inv.Neon
open Isa NistP.Arith NistP.Inversion

def Part.plain (t : Part) : Bool := signedOk t.inp.words && signedOk t.out.words && t.inp.sums.isEmpty && t.inp.dvds.isEmpty

/-- What a part says of its function, in signed and unsigned readings of the words. -/
def Part.Holds (t : Part) (C : Calls) : Prop := ∀ x, x.length = t.fn.nIn → Within t.inp.words x →
  (∀ e ∈ t.inp.rels, e.2.lo ≤ relVal (at' t.inp.words x) e.1 ∧ relVal (at' t.inp.words x) e.1 ≤ e.2.hi) →
  let y := t.fn.eval C x
  Within t.out.words y ∧ (∀ e ∈ t.out.sums, e.2.lo ≤ valWith (at' t.out.words y) e.1 ∧ valWith (at' t.out.words y) e.1 ≤ e.2.hi) ∧
    (∀ e ∈ t.out.dvds, e.2 ∣ relVal (at' t.out.words y) e.1) ∧
    Congr t.m (t.out.elems.map (valWith (at' t.out.words y))) (t.prog.eval (t.inp.elems.map (valWith (at' t.inp.words x))))

theorem pick_words {x : List W} {n : Nat} (h : x.length = n) : Lanes.pick (words n) x = x := by
  rw [← range_map_getD h]; simp only [Lanes.pick, words, List.map_map]
  refine List.map_congr_left fun i hi => ?_
  rw [range_map_getD h]; rfl

theorem Part.sound {t : Part} {c : Cert} (h : (t.check c && t.plain) = true) (C : Calls) : t.Holds C := by
  simp only [Part.check, Part.plain, Bool.and_eq_true, Option.any_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨g, e, h⟩, ⟨⟨hi, ho⟩, hs⟩, hd⟩ := h
  intro x hx hw hr y
  have ey : g.eval C x = y := by
    unfold Part.lifted at e
    split at e
    · have := Lanes.lift_eval e C C x
      rwa [pick_words hx, pick_words (by simp [Fn.eval])] at this
    · cases e; rfl
  obtain ⟨-, ⟨a, b, -, d⟩, k⟩ := check_sound C _ [] g _ _ (by simp) h x
    ⟨(within_iff hi x).2 hw, by simp [Part.spec, hs], by rwa [Part.spec, int_eq hi hw], by simp [Part.spec, hd]⟩
  rw [ey] at a b d k
  have a' := (within_iff ho _).1 a
  simp only [Part.spec, Side.vals, val_eq, int_eq ho a', int_eq hi hw] at b d k
  exact ⟨a', b, d, k⟩

/-- `n` limbs of 30 bits from word `s` on make the number `a`. -/
def Limbs (v : Nat → W) (s n : Nat) (a : Int) : Prop :=
  (∀ i, i < n - 1 → 0 ≤ (v (s + i)).toInt ∧ (v (s + i)).toInt < 2 ^ 30) ∧ Inv.num 30 (fun j => (v j).toInt) s n = a

theorem Limbs.move {v v' s s' n a} (h : Limbs v s n a) (e : ∀ i, i < n → v' (s' + i) = v (s + i)) : Limbs v' s' n a :=
  ⟨fun i hi => by rw [e i (by omega)]; exact h.1 i hi, (num_congr fun i hi => by rw [e i hi]).trans h.2⟩

theorem within30 {x : List W} {s n : Nat} {T : Int} : Within (limbRanges30 s n T) x ↔
    (∀ i, i < n - 1 → 0 ≤ sAt x (s + i) ∧ sAt x (s + i) < 2 ^ 30) ∧ |sAt x (s + (n - 1))| ≤ T := by
  simp only [limbRanges30, within_append, abs_le]
  refine and_congr ?_ (by simp [Within, size])
  simp only [Within, List.forall_mem_map, List.mem_range, upTo]
  refine forall₂_congr fun i _ => ?_
  omega

theorem Limbs.within {p : Shape} {x : List W} {s : Nat} {a : Int} (h : Limbs (x.getD · 0) s p.n a) (ha : |a| ≤ 32 * p.m) :
    Within (limbRanges30 s p.n p.top) x := by
  refine within30.2 ⟨h.1, ?_⟩
  obtain ⟨h1, h2⟩ := h
  obtain ⟨a', b⟩ := num_bounds (b := 30) (v := fun j => (x.getD j 0).toInt) h1
  unfold Shape.top sAt
  rw [show p.n = (p.n - 1) + 1 from rfl, Inv.num] at h2
  simp only [Nat.add_sub_cancel] at *
  have hp : (0 : Int) < 2 ^ (30 * (p.n - 1)) := by positivity
  have e := Int.mul_ediv_add_emod (32 * p.m) (2 ^ (30 * (p.n - 1)))
  have l := Int.emod_lt_of_pos (32 * p.m) hp
  rw [abs_le] at ha ⊢
  constructor <;> nlinarith

theorem Limbs.second {v s n a} (h : Limbs v s n a) (hn : 4 ≤ n) :
    v s = word (a % 2 ^ 30) ∧ v (s + 1) = word (a / 2 ^ 30 % 2 ^ 30) ∧ v (s + 2) = word (a / 2 ^ 60 % 2 ^ 30) := by
  obtain ⟨h1, h2⟩ := h
  have : ∀ m, ∃ r, Inv.num 30 (fun j => (v j).toInt) s (m + 3) = (v s).toInt + 2 ^ 30 * (v (s + 1)).toInt + 2 ^ 60 * (v (s + 2)).toInt + 2 ^ 90 * r := by
    intro m
    induction m with
    | zero => exact ⟨0, by simp [Inv.num]; ring⟩
    | succ m ih => obtain ⟨r, e⟩ := ih; exact ⟨r + (v (s + (m + 3))).toInt * 2 ^ (30 * m), by rw [Inv.num, e]; ring⟩
  obtain ⟨r, e⟩ := this (n - 3)
  rw [show n - 3 + 3 = n by omega, h2] at e
  have a0 := h1 0 (by omega); have a1 := h1 1 (by omega); have a2 := h1 2 (by omega)
  rw [Nat.add_zero] at a0
  refine ⟨?_, ?_, ?_⟩ <;> refine (word_of_toInt _).symm.trans (congrArg word ?_) <;> omega

theorem Split.toInt {lo hi : W} {e : Int} (h : Split lo hi e) (he : |e| ≤ 2 ^ 60) :
    lo.toInt = e % 2 ^ 30 ∧ hi.toInt = e / 2 ^ 30 := by
  rw [abs_le] at he
  rw [h.1, h.2, word_toInt (by omega) (by omega), word_toInt (by omega) (by omega)]; exact ⟨rfl, rfl⟩

theorem md_toInt {a : W} {x : Int} (h : (2 : Int) ^ 30 ∣ a.toInt - x) : Md 30 a x := by
  unfold Md; rw [BitVec.toInt_eq_toNat_cond] at h; split at h <;> omega

theorem entries_le {P : Mat} {B : Int} (h : P.RowsLe B) : |P.u| ≤ B ∧ |P.q| ≤ B ∧ |P.v| ≤ B ∧ |P.r| ≤ B := by
  have := abs_nonneg P.u; have := abs_nonneg P.v; have := abs_nonneg P.q; have := abs_nonneg P.r
  obtain ⟨a, b⟩ := h; omega

def signedAll (d : Side) : Bool := d.elems.all (allRanged d.words)

theorem map_signed {d : Side} (h : signedAll d = true) (x : List W) : d.elems.map (valWith (at' d.words x)) = d.elems.map (valWith (sAt x)) :=
  List.map_congr_left fun e he => valWith_signed x (List.all_eq_true.1 h e he)

theorem at_signed {rs : Ranges} {i : Nat} (h : allRanged rs [(i, 1)] = true) (x : List W) : at' rs x i = sAt x i := by
  simpa [valWith] using valWith_signed x h

/-- One row of an update: the new number, what is dropped, and the multiplier of the modulus. -/
def RowOut (p : Shape) (y : List W) (s i : Nat) (c : Int) : Prop :=
  ∃ a, Limbs (y.getD · 0) s p.n a ∧ 2 ^ 60 * a + (sAt y (i + 1) + 2 ^ 30 * sAt y (i + 2)) - p.m * (sAt y (i + 3) + 2 ^ 30 * sAt y (i + 4)) = c ∧
    Md 30 (y.getD i 0) (sAt y (s + 1)) ∧ ∀ j, 1 ≤ j → j ≤ 4 → 0 ≤ sAt y (i + j) ∧ sAt y (i + j) < 2 ^ 30

def rowsOk (p : Shape) (f : Fn) : Bool := signedAll (p.rows f).inp && signedAll (p.rows f).out && f.nIn == 8 + 2 * p.n &&
  [2 * p.n, 1, 2 * p.n + 5, p.n + 1].all fun i => allRanged (p.rows f).out.words [(i, 1)]

theorem rows_within {p : Shape} {x : List W} {P : Mat} {a b : Int} (hP : Rows (x.getD · 0) 0 P) (hr : P.RowsLe (2 ^ 60))
    (ha : Limbs (x.getD · 0) 8 p.n a) (hb : Limbs (x.getD · 0) (8 + p.n) p.n b) (sa : |a| ≤ 32 * p.m) (sb : |b| ≤ 32 * p.m) :
    Within p.rowsIn.words x := by
  obtain ⟨e1, e2, e3, e4⟩ := entries_le hr
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, d1, d2⟩ := And.intro (hP.1.toInt e1) (And.intro (hP.2.1.toInt e2) (And.intro (hP.2.2.1.toInt e3) (hP.2.2.2.toInt e4)))
  simp only [Shape.rowsIn, side, within_append]
  refine ⟨⟨?_, ha.within sa⟩, hb.within sb⟩
  rw [abs_le] at e1 e2 e3 e4
  simp only [Within, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, upTo, size, sAt, Nat.zero_add] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> omega

theorem rows_spec {p : Shape} {f : Fn} {C : Calls} (h : (p.rows f).Holds C) (ok : rowsOk p f = true) {x : List W} {P : Mat} {a b : Int}
    (hx : x.length = 8 + 2 * p.n) (hP : Rows (x.getD · 0) 0 P) (hr : P.RowsLe (2 ^ 60))
    (ha : Limbs (x.getD · 0) 8 p.n a) (hb : Limbs (x.getD · 0) (8 + p.n) p.n b) (sa : |a| ≤ 32 * p.m) (sb : |b| ≤ 32 * p.m) :
    RowOut p (f.eval C x) 0 (2 * p.n) (P.u * a + P.v * b) ∧ RowOut p (f.eval C x) p.n (2 * p.n + 5) (P.q * a + P.r * b) := by
  simp only [rowsOk, Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, and_true] at ok
  obtain ⟨⟨⟨o1, o2⟩, o3⟩, o4, o5, o6, o7⟩ := ok
  obtain ⟨w, -, d, k⟩ := h x (hx.trans o3.symm) (rows_within hP hr ha hb sa sb) (by simp [Shape.rows, Shape.rowsIn, side])
  rw [map_signed o1, map_signed o2] at k
  have d1 := d _ List.mem_cons_self
  have d2 := d _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [relVal, at_signed o4, at_signed o5, at_signed o6, at_signed o7] at d1 d2
  have k1 := k.2 0
  have k2 := k.2 1
  obtain ⟨e1, e2, e3, e4⟩ := entries_le hr
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, g1, g2⟩ := And.intro (hP.1.toInt e1) (And.intro (hP.2.1.toInt e2) (And.intro (hP.2.2.1.toInt e3) (hP.2.2.2.toInt e4)))
  have na : Inv.num 30 (sAt x) 8 p.n = a := ha.2
  have nb : Inv.num 30 (sAt x) (8 + p.n) p.n = b := hb.2
  simp only [Shape.rows, Shape.rowsIn, side, within_append, within30] at w
  simp only [Shape.rows, Shape.rowsIn, Shape.row, side, pair, comb, List.map_cons, List.map_nil, valWith, valWith_limbs, Slp.eval, Slp.runLines, Expr.eval,
    List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_zero, zero_dvd_iff, na, nb] at k1 k2
  change 2 ^ 30 ∣ ((f.eval C x).getD _ 0).toInt - sAt (f.eval C x) _ at d1 d2
  generalize f.eval C x = y at *
  obtain ⟨⟨⟨w1, w2⟩, w3⟩, w4⟩ := w
  simp only [Within, extras, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, upTo] at w3 w4
  simp only [sAt, Nat.zero_add] at a1 a2 b1 b2 c1 c2 g1 g2 k1 k2
  rw [a1, a2, c1, c2] at k1; rw [b1, b2, g1, g2] at k2
  have s := fun e : Int => Int.emod_add_mul_ediv e (2 ^ 30)
  refine ⟨⟨Inv.num 30 (sAt y) 0 p.n, ⟨w1.1, rfl⟩, ?_, md_toInt d1, fun j h1 h4 => ?_⟩, ⟨Inv.num 30 (sAt y) p.n p.n, ⟨w2.1, rfl⟩, ?_, md_toInt d2, fun j h1 h4 => ?_⟩⟩
  · simp only [sAt]; linear_combination k1 + a * s P.u + b * s P.v
  · interval_cases j <;> omega
  · simp only [sAt]; linear_combination k2 + a * s P.q + b * s P.r
  · interval_cases j <;> omega

end NistP.Cert.Inv.Neon
