import NistP.Small.Words.Lag
import NistP.Small.Words.Numbers
import NistP.Arith.LanesLink
import NistP.Word.NormSound
/-! # The parts on long numbers, from the checker of lanes -/
namespace NistP.Small.Lag
open Isa NistP.Arith NistP.Cert.Inv NistP.Inversion NistP.Small.Inv NistP.Word Isa.Word Isa.Sym
set_option exponentiation.threshold 800
set_option maxHeartbeats 400000

abbrev Parts := List (ℕ × Lanes.Part)
def part (s j i : ℕ) : ℕ × Lanes.Part := (s + (2 * i + j / 2), if j % 2 = 0 then .lo else .hi)
def parts (s j : ℕ) : Parts := (List.range 18).map (part s j)
def wholes (n : ℕ) : Parts := (List.range n).map (·, .word)
def spread (n s : ℕ) (low top : Rng) : Ranges := (List.range 18).map fun i => (s + i, if i + 1 < n then low else if i + 1 = n then top else ⟨0, 0⟩)
def loose (n s : ℕ) : Ranges := spread n s ⟨-2 ^ 30, 2 ^ 31 - 1⟩ ⟨-2 ^ 20, 2 ^ 20⟩
def tight (n s : ℕ) : Ranges := spread n s ⟨0, 2 ^ 30 - 1⟩ ⟨-2 ^ 31, 2 ^ 31 - 1⟩
def coef (i : ℕ) : ℕ × Rng := (i, ⟨-2 ^ 30, 2 ^ 30⟩)
def small (i : ℕ) : ℕ × Rng := (i, ⟨0, 2 ^ 30 - 1⟩)

def updIns : Parts := [(0, .lo), (1, .lo), (2, .lo), (3, .lo)] ++ parts 4 0 ++ parts 4 1 ++ parts 4 2 ++ parts 4 3
def updIn (n : ℕ) : Side := side ([coef 0, coef 1, coef 2, coef 3] ++ loose n 4 ++ loose n 22 ++ loose n 40 ++ loose n 58) []
  [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], limbs 30 4 18 1, limbs 30 22 18 1, limbs 30 40 18 1, limbs 30 58 18 1]
def updOuts : Parts := (36, .lo) :: parts 0 0 ++ (36, .hi) :: parts 0 1 ++ (38, .lo) :: (37, .lo) :: parts 0 2 ++ (38, .hi) :: (37, .hi) :: parts 0 3
def updOut (n m : ℕ) : Side := side (small 0 :: tight n 1 ++ small 19 :: tight n 20 ++ small 38 :: small 39 :: tight n 40 ++ small 58 :: small 59 :: tight n 60) []
  [(0, 1) :: limbs 30 1 18 (2 ^ 30), (19, 1) :: limbs 30 20 18 (2 ^ 30), (38, -m) :: (39, 1) :: limbs 30 40 18 (2 ^ 30), (58, -m) :: (59, 1) :: limbs 30 60 18 (2 ^ 30)]
def zeroOut : Side := side [small 0, small 1] [] [[(0, 1)], [(1, 1)]]
def lastIns : Parts := (0, .lo) :: parts 1 2 ++ parts 1 3
def lastIn (n : ℕ) : Side := side (coef 0 :: loose n 1 ++ loose n 19) [] [[(0, 1)], limbs 30 1 18 1, limbs 30 19 18 1]
def lastOuts : Parts := (37, .lo) :: (36, .lo) :: parts 0 2
def lastOut (n m : ℕ) : Side := side ((0, ⟨2 ^ 29, 2 ^ 29 + 2 ^ 30 - 1⟩) :: small 1 :: tight n 2) [] [(0, -m) :: (1, 1) :: limbs 30 2 18 (2 ^ 30)]
def lastZero : Side := side [small 0] [] [[(0, 1)]]
def first (n s : ℕ) : Ranges := small s :: small (s + 1) :: (loose n s).drop 2
def startOuts : Parts := parts 0 0 ++ parts 0 1 ++ parts 0 2 ++ parts 0 3
def startOut (n : ℕ) : Side := side (first n 0 ++ first n 18 ++ loose n 36 ++ loose n 54) [] [limbs 30 0 18 1, limbs 30 18 18 1, limbs 30 36 18 1, limbs 30 54 18 1]
def leaveIn (n : ℕ) : Side := side (spread n 0 ⟨0, 2 ^ 30 - 1⟩ ⟨0, 2 ^ 31 - 1⟩) [] [limbs 30 0 18 1]

theorem sval_abs (w : W) : -2 ^ 31 ≤ w.sval 32 ∧ w.sval 32 < 2 ^ 31 := by unfold W.sval; dsimp only; split <;> omega
theorem toInt_sval (w : W) : (BitVec.ofInt 64 (w.sval 32)).toInt = w.sval 32 := by
  have := sval_abs w; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
theorem limb_abs (x j i) : |limb x j i| ≤ 2 ^ 31 := by have := sval_abs (x.getD (2 * i + j / 2) 0 >>> (32 * (j % 2))); unfold limb; rw [abs_le]; omega

theorem at_part {l : Parts} {z : List W} {k s j i : ℕ} (h : l[k]? = some (part s j i)) : sAt (Lanes.pick l z) k = limb (z.drop s) j i := by
  simp only [sAt, Lanes.pick, List.getD_eq_getElem?_getD, List.getElem?_map, h, Option.map_some, Option.getD_some, part, limb, List.getElem?_drop]
  rcases Nat.mod_two_eq_zero_or_one j with e | e <;> simp only [e, Lanes.Part.get, toInt_sval, if_true, if_false, Nat.one_ne_zero, mul_zero, mul_one, BitVec.ushiftRight_zero]

def At (l : Parts) (k s j : ℕ) : Prop := ∀ i < 18, l[k + i]? = some (part s j i)
instance {l k s j} : Decidable (At l k s j) := by unfold At; infer_instance

theorem At.num {l k s j} (h : At l k s j) (z) : num 30 (sAt (Lanes.pick l z)) k 18 = val (z.drop s) j := num_congr fun i hi => by rw [at_part (h i hi), Nat.zero_add]

theorem At.within {l k s j} (h : At l k s j) {n z low top} (hn : 0 < n ∧ n ≤ 18) : Cert.Inv.Within (spread n k low top) (Lanes.pick l z) ↔
    (∀ i, i + 1 < n → low.lo ≤ limb (z.drop s) j i ∧ limb (z.drop s) j i ≤ low.hi) ∧ (top.lo ≤ limb (z.drop s) j (n - 1) ∧ limb (z.drop s) j (n - 1) ≤ top.hi) ∧ Rest n (z.drop s) j := by
  simp only [spread, Cert.Inv.Within, List.forall_mem_map, List.mem_range]
  refine ⟨fun w => ⟨fun i hi => ?_, ?_, fun i hi hn => ?_⟩, fun w i hi => ?_⟩
  · have := w i (by omega); rwa [at_part (h i (by omega)), if_pos hi] at this
  · have := w (n - 1) (by omega); rwa [at_part (h _ (by omega)), if_neg (by omega), if_pos (by omega)] at this
  · have := w i hi; rw [at_part (h i hi), if_neg (by omega), if_neg (by omega)] at this; exact le_antisymm this.2 this.1
  · rw [at_part (h i hi)]
    split_ifs with a b
    exacts [w.1 i a, (show n - 1 = i by omega) ▸ w.2.1, by rw [w.2.2 i hi (by omega)]; exact ⟨le_rfl, le_rfl⟩]

theorem At.loose {l k s j} (h : At l k s j) {n z} (hn : 0 < n ∧ n ≤ 18) (hj : j < 4) (x : Loose n (z.drop s)) : Cert.Inv.Within (loose n k) (Lanes.pick l z) :=
  (h.within hn).2 ⟨fun i hi => by have := (x j hj).1 i hi; dsimp only; omega, abs_le.1 (x j hj).2.1, (x j hj).2.2⟩
theorem At.tight {l k j} (h : At l k 0 j) {n z} (hn : 0 < n ∧ n ≤ 18) (x : Cert.Inv.Within (tight n k) (Lanes.pick l z)) : Tight n z j :=
  ⟨fun i hi => by have := ((h.within hn).1 x).1 i hi; simp only [List.drop_zero] at this; omega, ((h.within hn).1 x).2.2⟩

theorem num_abs {v : ℕ → ℤ} (h : ∀ i, |v i| ≤ 2 ^ 31) : ∀ n, |num 30 v 0 n| ≤ 2 ^ 31 * 2 ^ (30 * n)
  | 0 => by simp [num]
  | n + 1 => by
    have a := num_abs h n
    have b : |v (0 + n) * 2 ^ (30 * n)| ≤ 2 ^ 31 * 2 ^ (30 * n) := by rw [abs_mul, abs_of_pos (a := 2 ^ (30 * n)) (by positivity)]; gcongr; exact h _
    have c := abs_add_le (num 30 v 0 n) (v (0 + n) * 2 ^ (30 * n))
    have p : (0 : ℤ) < 2 ^ (30 * n) := by positivity
    rw [num, Nat.mul_succ, pow_add]; nlinarith
theorem val_abs (x j) : |val x j| ≤ 2 ^ 571 := (num_abs (limb_abs x j) 18).trans (by norm_num)

theorem out_signed {m ins outs I O f g} (h : Lanes.Refines m ins outs I O f g) (o : sideOk O) {x} (hx : I.InRange (Lanes.pick ins x)) :
    Cert.Inv.Within O.words (Lanes.pick outs (f x)) ∧ (O.elems.map (valWith (sAt (Lanes.pick outs (f x))))).map Int.cast = g ((I.vals (Lanes.pick ins x)).map Int.cast) := by
  simp only [sideOk, Bool.and_eq_true] at o
  obtain ⟨a, b⟩ := h x hx
  have w := (within_iff o.1 _).1 a.1
  refine ⟨w, ?_⟩
  rw [← map_signed _ o.2, ← int_eq o.1 w]
  simpa only [Side.res, Side.vals, val_eq] using b

theorem in_signed {w e} (i : sideOk (side w [] e)) {y} (h : Cert.Inv.Within w y) : (side w [] e).InRange y ∧ (side w [] e).vals y = e.map (valWith (sAt y)) := by
  simp only [sideOk, Bool.and_eq_true] at i
  refine ⟨⟨(within_iff i.1 y).2 h, by simp [side], by simp [side], by simp [side]⟩, ?_⟩
  refine Eq.trans ?_ (map_signed y i.2)
  rw [← int_eq i.1 h]; simp only [Side.vals, val_eq]; rfl

theorem eq_of_cast {k : ℕ} {a b : ℤ} (h : (a : ZMod (2 ^ k)) = b) (s : |a - b| < 2 ^ k) : a = b := by
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub b a _).1 h.symm
  exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (by exact_mod_cast this) s)

theorem at_coef {l : Parts} {k : ℕ} {z : List W} {u : ℤ} (h : l[k]? = some (k, .lo)) (e : z.getD k 0 = word u) (b : |u| ≤ 2 ^ 30) : sAt (Lanes.pick l z) k = u := by
  simp only [sAt, Lanes.pick, List.getD_eq_getElem?_getD, List.getElem?_map, h, Option.map_some, Option.getD_some, Lanes.Part.get, toInt_sval] at e ⊢
  have := word_toNat u
  rw [e, W.sval]; rw [abs_le] at b; split <;> omega

theorem at_half {l : Parts} {k : ℕ} {z : List W} (h : l[k]? = some (k, .lo)) : sAt (Lanes.pick l z) k = (z.getD k 0).sval 32 := by
  simp only [sAt, Lanes.pick, List.getD_eq_getElem?_getD, List.getElem?_map, h, Option.map_some, Option.getD_some, Lanes.Part.get, toInt_sval]

theorem row_abs {u v a b : ℤ} (h : |u| + |v| ≤ 2 ^ 30) (ha : |a| ≤ 2 ^ 571) (hb : |b| ≤ 2 ^ 571) : -2 ^ 601 ≤ u * a + v * b ∧ u * a + v * b ≤ 2 ^ 601 :=
  abs_le.1 ((abs_row_le h ha hb).trans (by norm_num))

theorem times_abs {j : ℤ} {m : ℕ} (hj : 0 ≤ j ∧ j ≤ 2 ^ 31) (hm : m < 2 ^ 521) : 0 ≤ j * m ∧ j * m ≤ 2 ^ 552 := by
  have : (m : ℤ) ≤ 2 ^ 521 := by exact_mod_cast hm.le
  exact ⟨mul_nonneg hj.1 (by omega), (mul_le_mul hj.2 this (by omega) (by norm_num)).trans (by norm_num)⟩

theorem take_limb {y : List W} {n j i : ℕ} (h : 2 * i + j / 2 < n) : limb (y.take n) j i = limb y j i := by simp [limb, h]
theorem take_val {y : List W} {n j : ℕ} (h : 36 ≤ n) (hj : j < 4) : val (y.take n) j = val y j := num_congr fun i hi => take_limb (j := j) (i := 0 + i) (by omega)
theorem take_tight {y : List W} {n j : ℕ} (h : 36 ≤ n) (hj : j < 4) {k} (hk : k ≤ 18) (t : Tight k y j) : Tight k (y.take n) j :=
  ⟨fun i hi => by rw [take_limb (by omega)]; exact t.1 i hi, fun i hi hk => by rw [take_limb (by omega)]; exact t.2 i hi hk⟩

theorem sides {m a b c d a' b' c' d' f g} (h : Lanes.Refines m a b c d f g) (e : (a, b, c, d) = (a', b', c', d')) : Lanes.Refines m a' b' c' d' f g := by
  cases e; exact h

macro "by_chain " k:num s:ident : tactic => `(tactic| (have t := @$s (ZMod (2 ^ $k)) _; simp only [exists_and_left, exists_eq_left] at t; exact t))

local notation "big" => ZMod (2 ^ 700)

/-- STATUS: the certificates of the four parts give what `Words/Lag` asks of them. -/
theorem long_of {n m c : ℕ} (hn : n = 14 ∨ n = 18) (hm : m < 2 ^ 521) (hc : c < 2 ^ 522) {S U L V : List W → List W} {I O : Side} {g1 g2 g3 g4 g5 g6}
    (len : (∀ x, (S x).length = 36) ∧ (∀ x, (U x).length = 39) ∧ (∀ x, (L x).length = 38) ∧ ∀ x, (V x).length = 9)
    (h1 : Lanes.Refines (2 ^ 700) (wholes 9) startOuts I (startOut n) S g1) (i1 : linkIn I [.number (List.range 9) m]) {mz cz : ℤ} (e0 : mz = m ∧ cz = c)
    (e1 : ∀ a, g1 [a] = [(mz : big), a, (0 : ℤ), cz])
    (h2 : Lanes.Refines (2 ^ 700) updIns updOuts (updIn n) (updOut n m) U g2)
    (e2 : ∀ u v q r f g d e, g2 [u, v, q, r, f, g, d, e] = [u * f + v * g, q * f + r * g, u * d + v * e, q * d + r * e])
    (h3 : Lanes.Refines (2 ^ 30) updIns [(37, .lo), (37, .hi)] (updIn n) zeroOut U g3) (e3 : ∀ u v q r f g d e, g3 [u, v, q, r, f, g, d, e] = [((0 : ℤ) : ZMod (2 ^ 30)), (0 : ℤ)])
    (h4 : Lanes.Refines (2 ^ 700) lastIns lastOuts (lastIn n) (lastOut n m) L g4) (e4 : ∀ u d e, g4 [u, d, e] = [u * d])
    (h5 : Lanes.Refines (2 ^ 30) lastIns [(36, .lo)] (lastIn n) lastZero L g5) (e5 : ∀ u d e, g5 [u, d, e] = [((0 : ℤ) : ZMod (2 ^ 30))])
    (h6 : Lanes.Refines (2 ^ 700) (parts 0 2) (wholes 9) (leaveIn n) O V g6) (o6 : linkOut O 9 1 [.result (List.range 9) none]) (e6 : ∀ a, g6 [a] = [a])
    (ok : sideOk (updOut n m) && sideOk (lastOut n m)) : Long n m c S (fun x => (U x).take 36) (fun x => (L x).take 36) V := by
  simp only [Bool.and_eq_true] at ok
  have sides : sideOk (startOut n) ∧ sideOk (updIn n) ∧ sideOk (lastIn n) ∧ sideOk (leaveIn n) := by rcases hn with rfl | rfl <;> decide +kernel
  have n18 : 0 < n ∧ n ≤ 18 := by omega
  obtain ⟨rfl, rfl⟩ := e0
  have whole (x : List W) (l : x.length = 9) : Lanes.pick (wholes 9) x = x := by
    refine Eq.trans ?_ (Cert.Inv.range_map_getD l); simp only [Lanes.pick, wholes, Lanes.Part.get, List.map_map, Function.comp_def]
  refine ⟨⟨len.1, by simp [len.2.1], by simp [len.2.2.1], len.2.2.2⟩, fun a l lt => ?_, fun T t x ht l hT hx => ?_, fun u x l hu hx => ?_, fun x l hx h0 => ?_⟩
  · have w : words a (List.range 9) = a := Cert.Inv.range_map_getD l
    obtain ⟨r, v⟩ := in_range (x := a) i1 (.cons (number_holds (w.symm ▸ lt)) .nil)
    obtain ⟨r, e⟩ := out_signed h1 sides.1 (x := a) ((whole a l).symm ▸ r)
    have a0 : At startOuts 0 0 0 := by decide +kernel
    have a1 : At startOuts 18 0 1 := by decide +kernel
    have a2 : At startOuts 36 0 2 := by decide +kernel
    have a3 : At startOuts 54 0 3 := by decide +kernel
    simp only [whole a l, v, w, startOut, side, List.map, valWith_limbs, one_mul, a0.num, a1.num, a2.num, a3.num, List.drop_zero, e1, List.cons.injEq, and_true] at e
    simp only [startOut, side, within_append] at r
    have fl {s z} (h : Cert.Inv.Within (first n s) z) : Cert.Inv.Within (loose n s) z ∧ ∀ i < 2, 0 ≤ sAt z (s + i) ∧ sAt z (s + i) < 2 ^ 30 := by
      have b0 := h _ (.head _); have b1 := h _ (.tail _ (.head _))
      simp only [small] at b0 b1
      refine ⟨fun e he => ?_, fun i hi => by interval_cases i <;> [rw [Nat.add_zero]; skip] <;> omega⟩
      rcases he with _ | ⟨_, _ | ⟨_, he⟩⟩
      · dsimp only; rw [if_pos (by omega)]; simp only [Nat.add_zero]; omega
      · dsimp only; rw [if_pos (by omega)]; dsimp only; omega
      · exact h e (.tail _ (.tail _ he))
    have lo {k j} (h : At startOuts k 0 j) (w : Cert.Inv.Within (loose n k) (Lanes.pick startOuts (S a))) :
        (∀ i, i + 1 < n → -2 ^ 30 ≤ limb (S a) j i ∧ limb (S a) j i < 2 ^ 31) ∧ |limb (S a) j (n - 1)| ≤ 2 ^ 20 ∧ Rest n (S a) j :=
      ⟨fun i hi => by have := ((h.within n18).1 w).1 i hi; simp only [List.drop_zero] at this; omega, abs_le.2 ((h.within n18).1 w).2.1, ((h.within n18).1 w).2.2⟩
    have b0 := abs_le.1 (val_abs (S a) 0); have b1 := abs_le.1 (val_abs (S a) 1); have b2 := abs_le.1 (val_abs (S a) 2); have b3 := abs_le.1 (val_abs (S a) 3)
    refine ⟨fun j hj => ?_, eq_of_cast (k := 700) (by rw [e.1]) (by rw [abs_lt]; omega), eq_of_cast (k := 700) (by rw [e.2.1]) (by rw [abs_lt]; omega),
      eq_of_cast (k := 700) e.2.2.1 (by rw [abs_lt]; omega), eq_of_cast (k := 700) e.2.2.2 (by rw [abs_lt]; omega), fun j hj i hi => ?_⟩
    · interval_cases j
      exacts [lo a0 (fl r.1.1.1).1, lo a1 (fl r.1.1.2).1, lo a2 r.1.2, lo a3 r.2]
    · interval_cases j
      · have := (fl r.1.1.1).2 i hi; rwa [at_part (a0 i (by omega))] at this
      · have := (fl r.1.1.2).2 i hi; rwa [at_part (a1 i (by omega))] at this
  · obtain ⟨r1, r2⟩ := hT
    have := abs_nonneg T.u; have := abs_nonneg T.v; have := abs_nonneg T.q; have := abs_nonneg T.r
    obtain ⟨t0, t1, t2, t3, rfl⟩ : ∃ a b c d, t = [a, b, c, d] := match t, (by simpa using congrArg List.length ht : t.length = 4) with | [_, _, _, _], _ => ⟨_, _, _, _, rfl⟩
    simp only [Halves, List.map, List.cons.injEq, and_true] at ht
    have dr : ([t0, t1, t2, t3] ++ x).drop 4 = x := rfl
    have u := (at_half (l := updIns) (k := 0) (z := [t0, t1, t2, t3] ++ x) rfl).trans ht.1
    have v := (at_half (l := updIns) (k := 1) (z := [t0, t1, t2, t3] ++ x) rfl).trans ht.2.1
    have q := (at_half (l := updIns) (k := 2) (z := [t0, t1, t2, t3] ++ x) rfl).trans ht.2.2.1
    have r := (at_half (l := updIns) (k := 3) (z := [t0, t1, t2, t3] ++ x) rfl).trans ht.2.2.2
    generalize [t0, t1, t2, t3] ++ x = z at *
    subst dr
    have a0 : At updIns 4 4 0 := by decide +kernel
    have a1 : At updIns 22 4 1 := by decide +kernel
    have a2 : At updIns 40 4 2 := by decide +kernel
    have a3 : At updIns 58 4 3 := by decide +kernel
    obtain ⟨w, vs⟩ := in_signed (y := Lanes.pick updIns z) sides.2.1 (by
      simp only [within_append]
      refine ⟨⟨⟨⟨?_, a0.loose n18 (by decide) hx⟩, a1.loose n18 (by decide) hx⟩, a2.loose n18 (by decide) hx⟩, a3.loose n18 (by decide) hx⟩
      simp only [Cert.Inv.Within, List.forall_mem_cons, coef, u, v, q, r, ← abs_le]
      exact ⟨by omega, by omega, by omega, by omega, nofun⟩)
    obtain ⟨w2, c2⟩ := out_signed h2 ok.1 w
    obtain ⟨w3, c3⟩ := out_signed h3 (by decide +kernel) w
    have b0 : At updOuts 1 0 0 := by decide +kernel
    have b1 : At updOuts 20 0 1 := by decide +kernel
    have b2 : At updOuts 40 0 2 := by decide +kernel
    have b3 : At updOuts 60 0 3 := by decide +kernel
    rw [show (updIn n).vals _ = _ from vs] at c2 c3
    have z0 : sAt (Lanes.pick [(37, .lo), (37, .hi)] (U z)) 0 = sAt (Lanes.pick updOuts (U z)) 39 := rfl
    have z1 : sAt (Lanes.pick [(37, .lo), (37, .hi)] (U z)) 1 = sAt (Lanes.pick updOuts (U z)) 59 := rfl
    simp only [updOut, zeroOut, side, List.map, valWith, valWith_limbs, one_mul, add_zero, a0.num, a1.num, a2.num, a3.num, b0.num, b1.num, b2.num, b3.num, List.drop_zero,
      u, v, q, r, e2, e3, List.cons.injEq, and_true, z0, z1] at c2 c3
    have k (i) (h : small i ∈ (updOut n m).words) : 0 ≤ sAt (Lanes.pick updOuts (U z)) i ∧ sAt (Lanes.pick updOuts (U z)) i < 2 ^ 30 := by
      have := w2 _ h; simp only [small] at this; omega
    have ti {s j} (b : At updOuts s 0 j) (h : tight n s ⊆ (updOut n m).words) := b.tight n18 fun e he => w2 e (h he)
    have k0 := k 0 (by simp [updOut, side]); have k19 := k 19 (by simp [updOut, side]); have k38 := k 38 (by simp [updOut, side]); have k39 := k 39 (by simp [updOut, side])
    have k58 := k 58 (by simp [updOut, side]); have k59 := k 59 (by simp [updOut, side])
    have y0 := eq_of_cast (k := 30) (b := 0) c3.1 (by rw [abs_lt]; omega)
    have y1 := eq_of_cast (k := 30) (b := 0) c3.2 (by rw [abs_lt]; omega)
    have s0 := row_abs r1 (val_abs (z.drop 4) 0) (val_abs (z.drop 4) 1); have s1 := row_abs r2 (val_abs (z.drop 4) 0) (val_abs (z.drop 4) 1)
    have s2 := row_abs r1 (val_abs (z.drop 4) 2) (val_abs (z.drop 4) 3); have s3 := row_abs r2 (val_abs (z.drop 4) 2) (val_abs (z.drop 4) 3)
    have t0 := abs_le.1 (val_abs (U z) 0); have t1 := abs_le.1 (val_abs (U z) 1); have t2 := abs_le.1 (val_abs (U z) 2); have t3 := abs_le.1 (val_abs (U z) 3)
    have m0 := times_abs (j := sAt (Lanes.pick updOuts (U z)) 38) (by omega) hm; have m1 := times_abs (j := sAt (Lanes.pick updOuts (U z)) 58) (by omega) hm
    rw [y0, y1] at c2
    refine ⟨fun j hj => take_tight le_rfl hj n18.2 ?_, _, _, _, _, k0, k19, k38, k58, ?_⟩
    · interval_cases j
      exacts [ti b0 fun _ h => by simp [updOut, side, h], ti b1 fun _ h => by simp [updOut, side, h], ti b2 fun _ h => by simp [updOut, side, h], ti b3 fun _ h => by simp [updOut, side, h]]
    · simp only [take_val le_rfl (show 0 < 4 by omega), take_val le_rfl (show 1 < 4 by omega), take_val le_rfl (show 2 < 4 by omega),
        take_val le_rfl (show 3 < 4 by omega)]
      obtain ⟨c0, c1, c2, c3⟩ := c2
      push_cast at c0 c1 c2 c3
      refine ⟨?_, ?_, ?_, ?_⟩ <;> refine eq_of_cast (k := 700) ?_ (by rw [abs_lt]; constructor <;> linarith) <;> push_cast
      exacts [by linear_combination c0, by linear_combination c1, by linear_combination c2, by linear_combination c3]
  · have dr : (word u :: x).drop 1 = x := rfl
    have u0 := at_coef (l := lastIns) (k := 0) (z := word u :: x) (u := u) rfl rfl hu
    generalize word u :: x = z at *
    subst dr
    have a2 : At lastIns 1 1 2 := by decide +kernel
    have a3 : At lastIns 19 1 3 := by decide +kernel
    obtain ⟨w, vs⟩ := in_signed (y := Lanes.pick lastIns z) sides.2.2.1 (by
      rw [within_append, ← List.singleton_append, within_append]
      refine ⟨⟨?_, a2.loose n18 (by decide) hx⟩, a3.loose n18 (by decide) hx⟩
      simp only [Cert.Inv.Within, List.forall_mem_cons, coef, u0, ← abs_le]
      exact ⟨hu, nofun⟩)
    obtain ⟨w2, c2⟩ := out_signed h4 ok.2 w
    obtain ⟨w3, c3⟩ := out_signed h5 (by decide +kernel) w
    have b2 : At lastOuts 2 0 2 := by decide +kernel
    rw [show (lastIn n).vals _ = _ from vs] at c2 c3
    have z0 : sAt (Lanes.pick [(36, .lo)] (L z)) 0 = sAt (Lanes.pick lastOuts (L z)) 1 := rfl
    simp only [lastOut, lastZero, side, List.map, valWith, valWith_limbs, one_mul, add_zero, a2.num, a3.num, b2.num, List.drop_zero, u0, e4, e5, List.cons.injEq, and_true, z0] at c2 c3
    have k0 := w2 _ (.head _); have k1 := w2 _ (.tail _ (.head _))
    simp only [small] at k0 k1
    have y0 := eq_of_cast (k := 30) (b := 0) c3 (by rw [abs_lt]; omega)
    have s2 := row_abs (v := 0) (by simpa using hu) (val_abs (z.drop 1) 2) (val_abs (z.drop 1) 3)
    have t2 := abs_le.1 (val_abs (L z) 2)
    have m0 := times_abs (j := sAt (Lanes.pick lastOuts (L z)) 0) (by omega) hm
    rw [y0] at c2
    refine ⟨take_tight le_rfl (by omega) n18.2 (b2.tight n18 fun e he => w2 e (.tail _ (.tail _ he))), _, k0.1, by omega, ?_⟩
    rw [take_val le_rfl (by omega)]
    refine eq_of_cast (k := 700) ?_ (by rw [abs_lt]; constructor <;> linarith)
    push_cast at c2 ⊢; linear_combination c2
  · have a2 : At (parts 0 2) 0 0 2 := by decide +kernel
    have top : 0 ≤ limb x 2 (n - 1) := by
      obtain ⟨-, b⟩ := num_bounds (b := 30) (s := 0) (n := n - 1) (v := limb x 2) fun i hi => by rw [Nat.zero_add]; exact hx.1 i (by omega)
      rw [val_top hn hx.2] at h0
      by_contra c; have : (0 : ℤ) < 2 ^ (30 * (n - 1)) := by positivity
      nlinarith
    obtain ⟨w, vs⟩ := in_signed (y := Lanes.pick (parts 0 2) x) sides.2.2.2
      ((a2.within n18).2 ⟨fun i hi => by have := hx.1 i hi; simp only [List.drop_zero]; omega, ⟨top, by have := (sval_abs (x.getD (2 * (n - 1) + 2 / 2) 0 >>> (32 * (2 % 2)))).2; simp only [List.drop_zero, limb]; omega⟩, hx.2⟩)
    obtain ⟨r, e⟩ := h6 x w
    rw [whole _ (len.2.2.2 x)] at r e
    obtain ⟨_, _ | ⟨s, _ | _⟩, v⟩ := out_range o6 r
    rw [Cert.Inv.range_map_getD (len.2.2.2 x)] at s
    have s := (result_holds s).1
    rw [show words (V x) (List.range 9) = V x from Cert.Inv.range_map_getD (len.2.2.2 x)] at s
    subst s
    simp only [Side.res, v, show (leaveIn n).vals _ = _ from vs, List.map, valWith_limbs, one_mul, a2.num, List.drop_zero, e6, List.cons.injEq, and_true] at e
    have := abs_le.1 (val_abs x 2)
    have lt : number (V x) < 2 ^ (64 * 9) := len.2.2.2 x ▸ number_lt (V x)
    exact eq_of_cast (k := 700) e (by rw [abs_lt]; omega)

end NistP.Small.Lag
