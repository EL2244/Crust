import NistP.Scalar.SplitMul
import NistP.Scalar.TablePlans
import NistP.Scalar.WindowBooth
import NistP.Scalar.WindowDouble
import NistP.Formulas.Standard.AddJac11m5s
import NistP.Formulas.Standard.DblJac3m5s
import NistP.Formulas.Doubling.DblTangent4m4s
import NistP.Formulas.Addition.MaddTangent10m3s
import NistP.Formulas.Addition.DaddChordsTangent15m5s

/-!
# The loop theorems with formulas put in

The loop theorems of this directory take the doubling and the addition as hypotheses.  Here formulas of the
catalogue, on coordinates in the base field, are put in.  This gives one whole program, a window method with
its table (`jacMul`); a complete addition; a Booth loop and split schedules from given table entries; and a
second set of steps for chains, which no program here uses.  The theorems of `WindowLoops` have no instance
here.  These programs are plain references, not models of the design; those that exist are in `NistP.Models`.
-/
set_option exponentiation.threshold 600

namespace NistP.Curve
open Formulas
variable {C : Curve}

private theorem small_ne_zero {m : ℕ} (h0 : 0 < m) (h : m ≤ 4) : (m : C.F) ≠ 0 := fun e => by
  have h1 := Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff m C.p).1 e)
  have h2 : 2 ^ 2 ≤ 2 ^ (C.bits - 1) := Nat.pow_le_pow_right two_pos (by have := C.bits_large; omega)
  have := C.n_lower
  have := C.n_lt_p
  omega

private theorem h₂ : (2 : C.F) ≠ 0 := by exact_mod_cast small_ne_zero (C := C) (m := 2) (by omega) (by omega)
private theorem h₃ : (3 : C.F) ≠ 0 := by exact_mod_cast small_ne_zero (C := C) (m := 3) (by omega) (by omega)

private theorem n_odd : C.n % 2 = 1 := by
  have h2 : 2 ^ 2 ≤ 2 ^ (C.bits - 1) := Nat.pow_le_pow_right two_pos (by have := C.bits_large; omega)
  have := C.n_lower
  exact C.n_prime.eq_two_or_odd.resolve_left (by omega)

private theorem two_zsmul_ne {A : C.Point} (h : A ≠ 0) : (2 : ℤ) • A ≠ 0 := by
  simpa using (nzMod_iff (C.addOrderOf_eq h) _).1
    (NzMod.two_mul n_odd ((nzMod_iff (C.addOrderOf_eq h) 1).2 (by simpa using h)))

/-! ## Jacobian coordinates -/

abbrev Jac (C : Curve) := C.F × C.F × C.F

def three (l : List C.F) : C.Jac := (l.getD 0 0, l.getD 1 0, l.getD 2 0)

theorem eq_three {l : List C.F} (h : ∃ a b c, l = [a, b, c]) :
    l = [(three l).1, (three l).2.1, (three l).2.2] := by
  obtain ⟨a, b, c, rfl⟩ := h; rfl

/-- A finite point. -/
def Jac.Fin (s : C.Jac) (A : C.Point) : Prop := Rep.jac A s.1 s.2.1 s.2.2
/-- Any point; `Z = 0` is the point at infinity. -/
def Jac.Any (s : C.Jac) (A : C.Point) : Prop := Rep.jac0 A s.1 s.2.1 s.2.2

def Jac.dbl (s : C.Jac) : C.Jac := three (dbl_jac_3m5s.prog.eval [s.1, s.2.1, s.2.2])
def Jac.add (s t : C.Jac) : C.Jac := three (add_jac_11m5s.prog.eval [s.1, s.2.1, s.2.2, t.1, t.2.1, t.2.2])
def Jac.neg (s : C.Jac) : C.Jac := (s.1, -s.2.1, s.2.2)
def Jac.negIf (b : Bool) (s : C.Jac) : C.Jac := if b then s.neg else s

namespace Jac
variable {s t : C.Jac} {A B : C.Point}

theorem dbl_eval (s : C.Jac) :
    dbl_jac_3m5s.prog.eval [s.1, s.2.1, s.2.2] = [s.dbl.1, s.dbl.2.1, s.dbl.2.2] :=
  eq_three (dbl_jac_3m5s.shape ..)

theorem add_eval (s t : C.Jac) : add_jac_11m5s.prog.eval [s.1, s.2.1, s.2.2, t.1, t.2.1, t.2.2] =
    [(s.add t).1, (s.add t).2.1, (s.add t).2.2] := eq_three (add_jac_11m5s.shape ..)

theorem Fin.dbl (h : s.Fin A) (hA : A ≠ 0) : s.dbl.Fin (A + A) := by
  rw [← two_zsmul]; exact dbl_jac_3m5s.correct h₂ h₃ h (dbl_eval s) (two_zsmul_ne hA)

theorem Fin.add (hs : s.Fin A) (ht : t.Fin B) (h : AddOk A B) : (s.add t).Fin (A + B) :=
  add_jac_11m5s.correct h₂ h₃ hs ht (add_eval s t) h.ne h.ne_neg

theorem Fin.neg (h : s.Fin A) : s.neg.Fin (-A) := by
  obtain ⟨x, y, h1, h2, h3, h4⟩ := h
  exact ⟨x, -y, h1.neg, h2, h3, by simp [Jac.neg, h4]⟩

theorem Fin.negIf (h : s.Fin A) (b : Bool) : (s.negIf b).Fin (sgn b • A) := by
  cases b
  · simpa [Jac.negIf, sgn] using h
  · simpa [Jac.negIf, sgn] using h.neg

theorem Fin.dblAdd (hs : s.Fin A) (ht : t.Fin B) (h : DblAddOk A B) :
    ((s.add t).add s).Fin (A + A + B) := by
  rw [add_right_comm]; exact (hs.add ht h.toAddOk).add hs h.second

theorem Any.fin (h : s.Any A) (hA : A ≠ 0) : s.Fin A := h.resolve_left fun e => hA e.1

theorem Any.inf_iff (h : s.Any A) : s.2.2 = 0 ↔ A = 0 := by
  rcases h with h | ⟨x, y, h1, h2, -⟩
  · exact iff_of_true h.2 h.1
  · exact iff_of_false h2 h1.ne_zero

theorem Any.dbl (h : s.Any A) : s.dbl.Any (A + A) := by
  by_cases hA : A = 0
  · exact .inl ⟨by simp [hA], dbl_jac_3m5s.case2 (b := 0) h₂ h₃ (dbl_eval s) (h.inf_iff.2 hA)⟩
  · exact .inr ((h.fin hA).dbl hA)

end Jac

variable (C) in
/-- STATUS: On a curve of prime order, Jacobian doubling, Jacobian addition and `(R + T) + R` are right on all
non-exceptional input. -/
def jacChain : PointChain C.Point C.Jac C.Jac where
  Rep := Jac.Fin
  RepE := Jac.Fin
  RepF := Jac.Fin
  dbl := Jac.dbl
  add := Jac.add
  dblAdd s t := (s.add t).add s
  negDbl := false
  negAdd := false
  negDblAdd := false
  dbl_rep h hA := by simpa [sgn] using h.dbl hA
  add_rep hs ht h := by simpa [sgn] using hs.add ht h
  dblAdd_rep hs ht h := by simpa [sgn] using hs.dblAdd ht h

variable (C) in
/-- Jacobian addition, with "both `X` and `Z` of the sum are zero" as the flag for equal operands, Jacobian
doubling and the test `Z = 0`. -/
def jacJoin : Join C.Point C.Jac where
  Rep := Jac.Any
  addRaw s t := (s.add t, decide ((s.add t).1 = 0 ∧ (s.add t).2.2 = 0))
  dbl := Jac.dbl
  isInf s := decide (s.2.2 = 0)
  isInf_iff h := by simpa using h.inf_iff
  addRaw_rep {s t A B} hs ht hA hB hne := by
    by_cases h : A = -B
    · rcases add_jac_11m5s.case2 h₂ h₃ (hs.fin hA) (ht.fin hB) (Jac.add_eval s t) ⟨h, hne⟩ with
        e | ⟨x, y, e, -⟩
      · exact .inl ⟨by simp [h], e.2.2.1⟩
      · exact absurd rfl e.ne_zero
    · exact .inr ((hs.fin hA).add (ht.fin hB) ⟨hA, hB, hne, h⟩)
  addRaw_flag {s t A B} hs ht hA hB := by
    rw [decide_eq_true_eq]
    refine ⟨fun hz => by_contra fun hne => ?_, fun e => ?_⟩
    · by_cases h : A = -B
      · rcases add_jac_11m5s.case2 h₂ h₃ (hs.fin hA) (ht.fin hB) (Jac.add_eval s t) ⟨h, hne⟩ with
          e | ⟨x, y, e, -⟩
        · exact e.2.1 hz.1
        · exact absurd rfl e.ne_zero
      · obtain ⟨x, y, -, e, -⟩ := (hs.fin hA).add (ht.fin hB) ⟨hA, hB, hne, h⟩
        exact e hz.2
    · have := add_jac_11m5s.case1 h₂ h₃ (hs.fin hA) (ht.fin hB) (Jac.add_eval s t) e
      exact ⟨this.1, this.2.2⟩
  dbl_rep h _ := h.dbl

/-- STATUS: Jacobian addition and doubling, selected by the tests `Z = 0` on the operands and `X = Z = 0` on
the sum, give the sum of any two points: equal, opposite, or at infinity. -/
theorem jacJoin_complete {s t : C.Jac} {A B : C.Point} (hs : s.Any A) (ht : t.Any B) :
    (C.jacJoin.addComplete s t).Any (A + B) := C.jacJoin.addComplete_rep hs ht

/-! ## Coordinates that carry the tangent -/

def four (l : List C.F) : C.F × C.F × C.F × C.F := (l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0)

theorem eq_four {l : List C.F} (h : ∃ a b c d, l = [a, b, c, d]) :
    l = [(four l).1, (four l).2.1, (four l).2.2.1, (four l).2.2.2] := by
  obtain ⟨a, b, c, d, rfl⟩ := h; rfl

variable (C) in
/-- STATUS: Three formulas on states `(X, 2 Y, Z, L)` with `L = 3 X^2 + a Z^4` and affine entries `(x, 2 y)`
are right on all non-exceptional input: a doubling that gives minus the double, a mixed addition, and
`(R + T) + R`. -/
def tangentChain : PointChain C.Point (C.F × C.F × C.F × C.F) (C.F × C.F) where
  Rep s A := Rep.jacL A s.1 s.2.1 s.2.2.1 s.2.2.2
  RepE e B := Rep.affN B e.1 e.2
  RepF e B := Rep.affN B e.1 e.2
  dbl s := four (dbl_tangent_4m4s.prog.eval [s.1, s.2.1, s.2.2.1, s.2.2.2])
  add s e := four (madd_tangent_10m3s.prog.eval [s.1, s.2.1, s.2.2.1, e.1, e.2])
  dblAdd s e := four (dadd_chords_tangent_15m5s.prog.eval [s.1, s.2.1, s.2.2.1, e.1, e.2])
  negDbl := true
  negAdd := false
  negDblAdd := false
  dbl_rep {s A} h hA := by
    have e : sgn true • (A + A) = (-2 : ℤ) • A := by simp [sgn, two_zsmul]
    rw [e]
    exact dbl_tangent_4m4s.correct h₂ h₃ h (eq_four (dbl_tangent_4m4s.shape ..)) (two_zsmul_ne hA)
  add_rep {s e A B} hs he h := by
    obtain ⟨x, y, h1, h2, h3, h4, -⟩ := hs
    rw [show sgn false • (A + B) = A + B from one_smul ..]
    exact madd_tangent_10m3s.correct h₂ h₃ ⟨x, y, h1, h2, h3, h4⟩ he
      (eq_four (madd_tangent_10m3s.shape ..)) h.ne h.ne_neg
  dblAdd_rep {s e A B} hs he h := by
    obtain ⟨x, y, h1, h2, h3, h4, -⟩ := hs
    rw [show sgn false • (A + A + B) = A + A + B from one_smul .., ← two_zsmul]
    exact dadd_chords_tangent_15m5s.correct h₂ h₃ ⟨x, y, h1, h2, h3, h4⟩ he
      (eq_four (dadd_chords_tangent_15m5s.shape ..)) h.ne.symm h.toAddOk.symm.ne_neg
      fun e => h.res_ne (by rw [e, neg_smul, two_zsmul, add_neg_cancel])

/-! ## A window method with its table -/

/-- `P, 3 P, .., 63 P` by the plan `thirtyTwo48`. -/
def jacTable (x y : C.F) : List C.Jac :=
  Plans.thirtyTwo48.run Jac.dbl Jac.add (fun s t => s.add t.neg) [(x, y, 1)]

/-- The entry for the odd digit `d`. -/
def jacEntry (tab : List C.Jac) (d : ℤ) : C.Jac := (tab.getD (d.natAbs / 2) default).negIf (d < 0)

theorem jacEntry_fin {P : C.Point} {x y : C.F} (h : IsAff P x y) {d : ℤ} (hd : d % 2 = 1) (hb : |d| < 64) :
    (jacEntry (jacTable x y) d).Fin (d • P) := by
  have h64 : 64 ≤ C.n :=
    le_trans (Nat.pow_le_pow_right two_pos (by have := C.bits_large; omega) : 2 ^ 6 ≤ _) C.n_lower.le
  have ht : List.Forall₂ (fun (r : C.Jac) (a : ℤ) => r.Fin (a • P)) (jacTable x y) (oddMultiples 1 32) :=
    TablePlan.run_rep Plans.thirtyTwo48_ok (C.addOrderOf_eq h.ne_zero) h64
      (fun _ _ h hA _ => h.dbl hA) (fun _ _ _ _ hs ht h => hs.add ht h)
      (fun _ _ _ _ hs ht h => by rw [sub_eq_add_neg]; exact hs.add ht.neg h.neg_right)
      (.cons ⟨x, y, by simpa using h, one_ne_zero, by simp, by simp⟩ .nil)
  have hi : d.natAbs / 2 < 32 := by rw [abs_lt] at hb; omega
  have hl : (jacTable x y).length = 32 := ht.length_eq
  have := (ht.get (i := d.natAbs / 2) (by omega) (by simpa [oddMultiples] using hi)).negIf (d < 0)
  rw [smul_smul] at this
  have e : sgn (decide (d < 0)) * (oddMultiples 1 32).get ⟨d.natAbs / 2, by simpa [oddMultiples] using hi⟩ = d := by
    simp only [oddMultiples, List.get_eq_getElem, List.getElem_map, List.getElem_range, sgn,
      decide_eq_true_eq]
    split <;> omega
  rw [e] at this
  simpa [jacEntry, List.getD_eq_getElem?_getD, hl, hi] using this

/-- Table, top digit, windows, sign. -/
def jacMul (s : OddScheme C.n) (k : ℕ) (x y : C.F) : C.Jac :=
  let tab := jacTable x y
  ((C.jacChain.dress (fun τ d => jacEntry tab (sgn τ * d)) false (s.ops k)).foldl C.jacChain.step
    (jacEntry tab (s.start k))).negIf ((s.ops k).foldl C.jacChain.turn false ^^ (s.choose k).2)

/-- STATUS: A whole program on coordinates: for a window scheme whose digits meet no exceptional step, with
windows and top digit of at most six bits, the table of 32 odd multiples, the table lookups, the doublings and the incomplete additions in
Jacobian coordinates compute `k P` for every finite `P` and `1 ≤ k ≤ n - 1`. -/
theorem jacMul_fin (s : OddScheme C.n) (hw : ∀ w ∈ s.ws ++ [s.w], 1 ≤ w ∧ w ≤ 6) (ht : s.top ≤ 6)
    {P : C.Point} {x y : C.F} (h : IsAff P x y) {k : ℕ} (h0 : 0 < k) (hk : k < C.n) :
    (jacMul s k x y).Fin (k • P) := by
  have hent : ∀ τ d, d % 2 = 1 → |d| < 64 → (jacEntry (jacTable x y) (sgn τ * d)).Fin ((sgn τ * d) • P) :=
    fun τ d h1 h2 => jacEntry_fin h (by cases τ <;> simp [sgn] <;> omega) (by cases τ <;> simpa [sgn])
  have hs : s.start k < 64 := (s.start_lt h0 hk).trans_le (Nat.pow_le_pow_right two_pos ht)
  have := Jac.Fin.negIf (s.mul C.jacChain (C.addOrderOf_eq h.ne_zero) h0 hk
    (C.jacChain.follows_dress (ent := fun τ d => jacEntry (jacTable x y) (sgn τ * d)) _ false
      (fun τ d hd => have := mem_oddOps hw (.inl hd); hent τ d this.1 this.2)
      fun _ _ hd => (not_mem_oddOps hd).elim)
    (s₀ := jacEntry (jacTable x y) (s.start k)) (by
      rw [show sgn false * (s.start k : ℤ) = s.start k from one_mul _]
      exact jacEntry_fin h (by exact_mod_cast oddPrefix_odd _ _) (by rw [Nat.abs_cast]; omega))).1
    ((s.ops k).foldl C.jacChain.turn false ^^ (s.choose k).2)
  rwa [smul_smul, sgn_mul_self, one_smul] at this

/-- STATUS: The program `jacMul` with the six-bit windows of P-521 and of P-384 computes `k P` for every finite
`P` and `1 ≤ k ≤ n - 1`, with nothing assumed. -/
theorem jacMul_six :
    (∀ {P : P521.Point} {x y}, IsAff P x y → ∀ k, 0 < k → k < P521.n →
      (jacMul (C := P521) p521Six k x y).Fin (k • P)) ∧
    ∀ {P : P384.Point} {x y}, IsAff P x y → ∀ k, 0 < k → k < P384.n →
      (jacMul (C := P384) p384Six k x y).Fin (k • P) :=
  ⟨fun h _ => jacMul_fin (C := P521) p521Six (by decide) (by decide) h,
    fun h _ => jacMul_fin (C := P384) p384Six (by decide) (by decide) h⟩

/-! ## Booth windows -/

/-- The incomplete addition, with infinity handled by selection. -/
def Jac.addMasked (s t : C.Jac) : C.Jac := if s.2.2 = 0 then t else if t.2.2 = 0 then s else s.add t

theorem Jac.Any.addMasked {s t : C.Jac} {A B : C.Point} (hs : s.Any A) (ht : t.Any B) (h : MaskOk A B) :
    (s.addMasked t).Any (A + B) := by
  simp only [Jac.addMasked, hs.inf_iff, ht.inf_iff]
  split_ifs with hA hB
  · simpa [hA] using ht
  · simpa [hB] using hs
  · exact .inr ((hs.fin hA).add (ht.fin hB) ((h.resolve_left hA).resolve_left hB))

/-- STATUS: On P-384, Booth windows of width 5 with Jacobian doubling and the incomplete Jacobian
addition, infinity handled by selection, compute `k P` from right table entries for every finite `P` and
every `k < n`. -/
theorem jacBooth384 {ent : ℕ → P384.Jac} {P : P384.Point} (hP : P ≠ 0) {k : ℕ} (hk : k < P384.n)
    (he : BoothEntries Jac.Any ent k P (List.replicate 76 5 ++ [5])) :
    (boothRun Jac.dbl Jac.addMasked ent (List.replicate 76 5 ++ [5]) (0, 0, 0)).Any ((k : ℤ) • P) :=
  boothRun384_five hP hk Jac.Any.dbl Jac.Any.addMasked he (.inl ⟨rfl, rfl⟩)

/-! ## Split schedules -/

/-- A line of a schedule on Jacobian coordinates; `ent s M` is the table entry. -/
def jacLine (ent : ℕ → ℕ → C.Jac) (regs : List C.Jac) : SplitLine → C.Jac
  | .leaf s M => ent s M
  | .dbl i => (regs.getD i default).dbl
  | .add i j => (regs.getD i default).add (regs.getD j default)
  | .dblAdd i j => ((regs.getD i default).add (regs.getD j default)).add (regs.getD i default)

/-- All registers after the lines have run. -/
def jacRun (ent : ℕ → ℕ → C.Jac) (regs : List C.Jac) (ls : List SplitLine) : List C.Jac :=
  ls.foldl (fun regs l => regs ++ [jacLine ent regs l]) regs

theorem jacRun_fin {P : C.Point} (hP : P ≠ 0) {H : ℕ} {ent : ℕ → ℕ → C.Jac} :
    ∀ (ls : List SplitLine) {regs : List C.Jac} {vals : List ℤ}, SplitOk C.n H vals ls →
      (∀ s M, .leaf s M ∈ ls → (ent s M).Fin (sval (H >>> s) M • P)) →
      List.Forall₂ (fun r a => r.Fin (a • P)) regs vals →
      List.Forall₂ (fun r a => r.Fin (a • P)) (jacRun ent regs ls) (splitRun H vals ls)
  | [], _, _, _, _, h => h
  | l :: ls, regs, vals, hok, he, h => by
    have ho := C.addOrderOf_eq hP
    have get : ∀ i < vals.length, (regs.getD i default).Fin (vals.getD i 0 • P) := fun i hi => by
      simpa [List.getD_eq_getElem?_getD, hi, h.length_eq] using h.get (i := i) (h.length_eq ▸ hi) hi
    refine jacRun_fin hP ls hok.2 (fun s M hm => he s M (List.mem_cons_of_mem _ hm))
      (List.rel_append h (.cons ?_ .nil))
    have hl := hok.1
    cases l with
    | leaf s M => exact he s M (by simp)
    | dbl i =>
      rw [SplitLine.val, two_mul, add_zsmul]
      exact (get i hl.1).dbl ((nzMod_iff ho _).1 hl.2)
    | add i j =>
      rw [SplitLine.val, add_zsmul]
      exact (get i hl.1).add (get j hl.2.1) ((addOkZ_iff ho _ _).1 hl.2.2)
    | dblAdd i j =>
      rw [SplitLine.val, add_zsmul, two_mul, add_zsmul]
      exact (get i hl.1).dblAdd (get j hl.2.1) ((dblAddOkZ_iff ho _ _).1 hl.2.2)

/-- STATUS: A schedule that the checker accepts, run on Jacobian coordinates with incomplete additions
from right table entries, leaves `K P` in its last register, for every finite `P` and every odd
`K < 2 ^ t` outside the list of exceptional scalars. -/
theorem jacRun_last {P : C.Point} (hP : P ≠ 0) {t K : ℕ} {prog : List SplitLine} {es : List ℕ}
    (h : splitCheck C.n t prog = some es) (hK : K % 2 = 1) (hlt : K < 2 ^ t) (hes : K ∉ es)
    {ent : ℕ → ℕ → C.Jac}
    (he : ∀ s M, .leaf s M ∈ prog → (ent s M).Fin (sval (signBits t K >>> s) M • P)) :
    ∃ r, (jacRun ent [] prog).getLast? = some r ∧ r.Fin ((K : ℤ) • P) := by
  obtain ⟨h1, h2⟩ := splitCheck_spec h n_odd hK hlt
  have := List.rel_reverse (jacRun_fin hP prog (h2.2 hes) he .nil)
  rw [← List.head?_reverse] at h1 ⊢
  generalize (jacRun ent [] prog).reverse = a, (splitRun _ [] prog).reverse = b at *
  cases this with
  | nil => cases h1
  | cons hr _ => cases h1; exact ⟨_, rfl, hr⟩

theorem jacRun_getD {ent : ℕ → ℕ → C.Jac} : ∀ (ls : List SplitLine) {regs : List C.Jac} {i : ℕ},
    i < regs.length → (jacRun ent regs ls).getD i default = regs.getD i default
  | [], _, _, _ => rfl
  | l :: ls, regs, i, h => by
    refine (jacRun_getD ls (regs := regs ++ [jacLine ent regs l]) (by simp; omega)).trans ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem jacRun_line {ent : ℕ → ℕ → C.Jac} {n H : ℕ} : ∀ (ls : List SplitLine) {regs : List C.Jac}
    {vals : List ℤ}, SplitOk n H vals ls → regs.length = vals.length → ∀ k l, ls[k]? = some l →
      (jacRun ent regs ls).getD (regs.length + k) default = jacLine ent (jacRun ent regs ls) l
  | [], _, _, _, _, _, _, h => by simp at h
  | l :: ls, regs, vals, hok, hl, k + 1, l', h => by
    have := jacRun_line (ent := ent) ls (regs := regs ++ [jacLine ent regs l]) hok.2 (by simp [hl]) k l' h
    rwa [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1] at this
  | l :: ls, regs, vals, hok, hl, 0, l', h => by
    cases h
    have g {i} (hi : i < vals.length) := jacRun_getD (ent := ent) (l :: ls) (hl ▸ hi : i < regs.length)
    refine (jacRun_getD ls (regs := regs ++ [jacLine ent regs l]) (by simp)).trans ?_
    have h1 := hok.1
    cases l with
    | leaf s M => simp [jacLine]
    | dbl i => simp only [jacLine, g h1.1]; simp
    | add i j => simp only [jacLine, g h1.1, g h1.2.1]; simp
    | dblAdd i j => simp only [jacLine, g h1.1, g h1.2.1]; simp

/-- The run on Jacobian coordinates is an implementation of the lines, in the sense of the theorems on
schedules. -/
theorem jacRun_impl {P : C.Point} {n H : ℕ} {prog : List SplitLine} (hok : SplitOk n H [] prog)
    {ent : ℕ → ℕ → C.Jac} (he : ∀ s M, .leaf s M ∈ prog → (ent s M).Fin (sval (H >>> s) M • P)) (r : ℕ)
    (l : SplitLine) (h : prog[r]? = some l) :
    l.Impl (fun _ => Jac.Fin) (fun r => (jacRun ent [] prog).getD r default) H P r := by
  have := jacRun_line (ent := ent) prog (regs := []) hok rfl r l h
  rw [List.length_nil, Nat.zero_add] at this
  cases l <;> simp only [SplitLine.Impl, this, jacLine]
  · exact he _ _ (List.mem_of_getElem? h)
  · exact fun _ => Jac.Fin.dbl
  · exact fun _ _ => Jac.Fin.add
  · exact fun _ _ => Jac.Fin.dblAdd

/-- STATUS: On P-384, the schedule in eight parts of 48 bits with columns of two bits, run on Jacobian
coordinates with incomplete additions from right table entries and followed by the choice of sign, computes
`k P` for every finite `P` and `1 ≤ k ≤ n - 1`. -/
theorem jacRun_p384x8w2 {P : P384.Point} (hP : P ≠ 0) {k : ℕ} (h0 : 0 < k) (hk : k < P384.n)
    {ent : ℕ → ℕ → P384.Jac} :
    let x := makeOdd P384.n k
    (∀ s M, .leaf s M ∈ prog384x8w2 → (ent s M).Fin (sval (signBits 384 x.1 >>> s) M • P)) →
    (((jacRun ent [] prog384x8w2).getD (prog384x8w2.length - 1) default).negIf x.2).Fin (k • P) := by
  intro x he
  obtain ⟨a, b, c⟩ := p384x8w2_schedule (Rep := fun _ => Jac.Fin)
    (st := fun r => (jacRun ent [] prog384x8w2).getD r default) (P384.addOrderOf_eq hP) h0 hk
  exact c ▸ (b (jacRun_impl a he)).negIf x.2

/-- STATUS: On P-384, the layout in four parts of 96 bits, run in the same way, with a doubling selected in
place of the last addition for the one exceptional scalar, computes `k P` for every finite `P` and
`1 ≤ k ≤ n - 1`. -/
theorem jacRun_p384x4 {P : P384.Point} (hP : P ≠ 0) {k : ℕ} (h0 : 0 < k) (hk : k < P384.n)
    {ent : ℕ → ℕ → P384.Jac} :
    let x := makeOdd P384.n k
    let reg := fun r => (jacRun ent [] prog384x4.dropLast).getD r default
    (∀ s M, .leaf s M ∈ prog384x4.dropLast → (ent s M).Fin (sval (signBits 384 x.1 >>> s) M • P)) →
    ((if x.1 = bad384x4 then (reg 277).dbl else (reg 281).add (reg 277)).negIf x.2).Fin (k • P) := by
  intro x reg he
  obtain ⟨-, a, b, -, hT, d, c⟩ := p384x4_schedule (Rep := fun _ => Jac.Fin) (st := reg)
    (P384.addOrderOf_eq hP) h0 hk
  obtain ⟨rA, rT⟩ := b (jacRun_impl a he)
  refine c ▸ Jac.Fin.negIf ?_ x.2
  split
  · rw [ite_eq_left ‹_›] at d; exact d.2 ▸ rT.dbl hT
  · rw [ite_eq_right ‹_›] at d; exact d.2 ▸ rA.add rT d.1

end NistP.Curve
