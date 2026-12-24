import NistP.Models.Vartime.P521Ifma512Half
import NistP.Models.P521Ifma512.MulModel
import NistP.Models.Vartime.P521Witnesses
import NistP.Models.Link.Kernel
/-!
# P-521, IFMA on 512-bit registers: a model of `[u]A + [w]B + [t]G` as a function

The steps are in `half512.net`.  The comb is a parameter; the
hypothesis about it allows lanes whose denominator is zero.
-/
set_option exponentiation.threshold 700

set_option maxRecDepth 100000

namespace NistP.Models.Vartime.P521Ifma512.HalfModel
open NistP.Link NistP.Sched NistP.Arith.Net NistP.Models.P521Ifma512

def ids : HalfIds := ⟨17, 18, 19, 20, 21, 22⟩

net_file file "half512.net"

def lines : List FStep := file.headD []

def half : Code :=
  { steps := lines.dropLast, res := (lines.getLastD default).args, extra := []
    progs := (18, Formulas.dadd_parabola_xyzz_18m3s.prog) :: Model.progs }

/-- The number with the five words from place `i` on. -/
def number (a : List P521.F) (i : Nat) : Nat := ((List.range 5).map fun j => (a.getD (i + j) 0).val * 2 ^ (64 * j)).sum

variable (comb : Nat → Nat → P521.F)

def stage (id : Nat) (a : List P521.F) : List P521.F :=
  if id = 17 then (List.range 32).map (comb (a.headD 0).val)
  else if id = 18 then Formulas.dadd_parabola_xyzz_18m3s.prog.eval a
  else if id = 19 then (List.range 48).map fun j => (wordVal (a.getD 0 0).val (a.getD 1 0).val (10 + j) : P521.F)
  else if id = 20 then
    (List.range 16).map fun j => (halfVal (2 ^ 600 * ((a.getD 0 0).val + 2 ^ 20 * (a.getD 8 0).val)) (288 + j) : P521.F)
  else if id = 21 then
    let x := halfX (number a 0) (number a 5)
    (List.range 280).map fun j => (halfVal x j : P521.F)
  else Model.stage id a

def width (id : Nat) : Nat :=
  if id = 17 then 32 else if id = 18 then 4 else if id = 19 then 48 else if id = 20 then 16 else if id = 21 then 280
  else Model.width id

/-- `X, Y, Z` from `u, w, t` and the coordinates of the two points. -/
def coreHalf (u w : Nat) (t xa ya xb yb : P521.F) : List P521.F :=
  evalNet (stage comb) half.steps half.res
    ((List.range 10).map (fun i => (wordVal u w i : P521.F)) ++ [t, 2 * ya, xa, 2 * yb, xb])

theorem stage_width (id : Nat) (a : List P521.F) : (stage comb id a).length = width id := by
  unfold stage width
  split_ifs
  · simp
  · exact List.length_map _
  · simp
  · simp
  · simp
  · exact Model.stage_width id a

private theorem val_small {k : Nat} (h : k < 2 ^ 64) : (k : P521.F).val = k :=
  ZMod.val_natCast_of_lt (h.trans (by decide +kernel))

private theorem low_word (k : Nat) : ((k >>> (64 * 0) % 2 ^ 64 : Nat) : P521.F).val = k % 2 ^ 64 :=
  val_small (Nat.mod_lt _ (by decide))

private theorem wordVal_low (u w j : Nat) : wordVal (u % 2 ^ 64) (w % 2 ^ 64) (10 + j) = wordVal u w (10 + j) := by
  have b : ∀ k : Nat, (k % 2 ^ 64).testBit 8 = k.testBit 8 := fun k => (Nat.testBit_mod_two_pow k 64 8).trans rfl
  have l : ∀ k, lowAbs (k % 2 ^ 64) = lowAbs k := fun k => by
    unfold lowAbs; rw [b, Nat.mod_mod_of_dvd k (by decide : 256 ∣ 2 ^ 64)]
  unfold wordVal
  simp only [show ¬ 10 + j < 5 by omega, show ¬ 10 + j < 10 by omega, ite_false]
  split_ifs <;> simp_all only [not_true_eq_false, Bool.false_eq_true]

private theorem words_sum (k : Nat) : ∀ m,
    ((List.range m).map fun j => ((k >>> (64 * j) % 2 ^ 64 : Nat) : P521.F).val * 2 ^ (64 * j)).sum = k % (2 ^ 64) ^ m
  | 0 => (Nat.mod_one k).symm
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, words_sum k m, List.map_singleton, List.sum_singleton,
      val_small (Nat.mod_lt _ (by decide)), Nat.mod_pow_succ (b := 2 ^ 64), Nat.shiftRight_eq_div_pow, pow_mul,
      Nat.mul_comm _ ((2 ^ 64) ^ m)]

private theorem five_words {k : Nat} (h : k < 2 ^ 263) :
    ((List.range 5).map fun j => ((k >>> (64 * j) % 2 ^ 64 : Nat) : P521.F).val * 2 ^ (64 * j)).sum = k :=
  (words_sum k 5).trans (Nat.mod_eq_of_lt (h.trans (by decide)))

private theorem stage_digits (a : List P521.F) :
    stage comb 21 a = (List.range 280).map fun j => (halfVal (halfX (number a 0) (number a 5)) j : P521.F) := by
  unfold stage; simp only [Nat.reduceEqDiff, ite_true, ite_false]

theorem stages (hc : ∀ t < P521.n, Lanes (t • P521.G) ((List.range 32).map (comb t))) :
    HalfStages ids half fun id a b => stage comb id a = b where
  progs := List.forall_iff_forall_mem.1 ⟨fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h,
    fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h,
    fun _ _ _ h => h, fun _ _ _ h => h⟩
  pick16 _ _ h := h.symm
  pick2 _ _ h := h.symm
  comb t _ ht h := h ▸ hc t.val ht
  lows u w _ h := h.symm.trans (List.map_congr_left fun j _ => congrArg _ (by
    change wordVal ((u >>> (64 * 0) % 2 ^ 64 : Nat) : P521.F).val ((w >>> (64 * 0) % 2 ^ 64 : Nat) : P521.F).val _ = _
    rw [low_word, low_word, wordVal_low]))
  uses u w _ hu hw h := h.symm.trans (List.map_congr_left fun j hj => congrArg _ (by
    obtain ⟨l1, l2, -, -, -, -, b1, b2⟩ := half_bits hu hw
    change halfVal (2 ^ 600 * ((lowAbs u : P521.F).val + 2 ^ 20 * (lowAbs w : P521.F).val)) _ = _
    rw [val_small (by omega), val_small (by omega)]
    generalize hy : 2 ^ 600 * (lowAbs u + 2 ^ 20 * lowAbs w) = y
    have e : ∀ i, y.testBit (600 + i) = if i < 20 then (lowAbs u).testBit i else (lowAbs w).testBit (i - 20) := fun i => by
      rw [← hy, Nat.testBit_two_pow_mul, Nat.add_sub_cancel_left, Nat.add_comm (lowAbs u),
        Nat.testBit_two_pow_mul_add _ (by omega)]
      simp
    have c1 : ∀ i < 8, y.testBit (600 + i) = (halfX u w).testBit (600 + i) := fun i hi => by
      rw [e, b1 i hi, ite_eq_left (by omega)]
    have c2 : ∀ i < 8, y.testBit (620 + i) = (halfX u w).testBit (620 + i) := fun i hi => by
      rw [show 620 + i = 600 + (20 + i) by omega, e, ite_eq_right (by omega), Nat.add_sub_cancel_left, ← b2 i hi]
      congr 1; omega
    have hj := List.mem_range.1 hj
    have k : (halfPat (288 + j) 0).bits = lowBits (j % 8) := by interval_cases j <;> rfl
    unfold halfVal
    simp only [k, lowBits, List.map, Sel.eval, c1 _ (Nat.mod_lt j (by decide)), c2 _ (Nat.mod_lt j (by decide))]))
  digits u w _ hu hw h := by
    have e0 : number (digitTags.map fun t => (wordVal u w t : P521.F)) 0 = u := five_words hu.1
    have e1 : number (digitTags.map fun t => (wordVal u w t : P521.F)) 5 = w := five_words hw.1
    exact h.symm.trans ((stage_digits comb _).trans (by rw [e0, e1]))

for_replay half_sound

theorem half_ok : (halfCheck.replay ids half && netOk width half.steps 15) = true := by link_replay

/-- STATUS: P-521, IFMA-512 design, variable time: if the lanes of the comb are right or have denominator zero, the function `coreHalf` gives
`Z = 0` or Jacobian coordinates of `t G + u A + w B`, for `u, w < 2 ^ 263` that are not multiples of 512, `t < n` and finite
points `A, B`, which have their signs already; the method's tests of its inputs are left out. -/
theorem coreHalf_correct (hc : ∀ t < P521.n, Lanes (t • P521.G) ((List.range 32).map (comb t))) {u w : Nat}
    {t xa ya xb yb : P521.F} (hu : Short u) (hw : Short w) (ht : t.val < P521.n) {A B : P521.Point} (hA : IsAff A xa ya)
    (hB : IsAff B xb yb) (hz : (coreHalf comb u w t xa ya xb yb).getD 2 0 ≠ 0) :
    Rep.jac (t.val • P521.G + (u • A + w • B)) ((coreHalf comb u w t xa ya xb yb).getD 0 0)
      ((coreHalf comb u w t xa ya xb yb).getD 1 0) ((coreHalf comb u w t xa ya xb yb).getD 2 0) :=
  have h := Bool.and_eq_true_iff.1 half_ok
  half_sound.replay h.1 rfl (stages comb hc) (rel_evalNet (stage_width comb) h.2) hu hw ht hA hB hz

open Witnesses in
/-- On four inputs, one for each pair of signs of the low digits, with the points `a G`, `b G` of `P521Witnesses` and affine points in
the lanes, the result has `Z ≠ 0` and is the point that affine arithmetic gives (native evaluation).  These lanes stand in for the
comb on these inputs only; they are not shown to meet the hypothesis above. -/
theorem witness :
    (let lanes := fun (t i : ℕ) =>
      let e := multiple (if i < 4 then t - 254 * 13 ^ 100 else 13 ^ 100)
      [e.1, e.2, 1, 1].getD (i % 4) 0
    let t : ℕ := 7 ^ 180
    [(0x0b6, 0x05a), (0x1b6, 0x0a5), (0x001, 0x1ff), (0x100, 0x180)].all fun low : ℕ × ℕ =>
      let u := 512 * 11 ^ 73 + low.1
      let w := 512 * 17 ^ 60 + low.2
      let r := coreHalf lanes u w t (multiple a).1 (multiple a).2 (multiple b).1 (multiple b).2
      gives (t + u * a + w * b) (r.getD 0 0) (r.getD 1 0) (r.getD 2 0)) = true := by
  native_decide

end NistP.Models.Vartime.P521Ifma512.HalfModel
