import Proof.Bridge.X86.Three

/-! # Permutations by a vector of indices -/

namespace FrodoAsm.Bridge.X86

open Isa Isa.Core Isa.X86 Isa.X86.Vec FrodoAsm.X86

variable {nx : W} {reg : Loc → W} {ld : Nat → W}

theorem Els.at {O n x} (h : Els nx reg ld O n x) {w q : Nat} (hw : Elem w) (hq : w * q < n) :
    (ev nx reg ld (el O w q)).setWidth w = x.extractLsb' (w * q) w := by
  rw [h w q hw hq, back (by omega)]

theorem Els.lane {O n x} (h : Els nx reg ld O n x) {l : Nat} (hl : 64 * l < n) :
    ev nx reg ld (lane O 64 l) = x.extractLsb' (64 * l) 64 :=
  (h 64 l (by decide) hl).trans (BitVec.setWidth_eq _)

theorem Els.table {O n x} (h : Els nx reg ld O n x) {k l : Nat} (hk : l < k) (hl : 64 * l < n) :
    ((table O k).getD l (.c 0)).eval reg ld = x.extractLsb' (64 * l) 64 := by
  rw [← h.lane hl]
  simp only [Vec.table, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, Option.getD_some]
  cases O <;> first | rfl | (simp only [Vec.lane]; split <;> rfl)

/-- The element of a table whose number is `len` bits of a word. -/
theorem pick_eval {n w len lo : Nat} {t : List Core.Src} {x : E} (T : BitVec n)
    (h : w = 8 ∧ len = 4 ∨ w = 16 ∧ (len = 5 ∨ len = 6))
    (ht : ∀ l, 64 * l < w * 2 ^ len → (t.getD l (.c 0)).eval reg ld = T.extractLsb' (64 * l) 64) :
    (ev nx reg ld (pick t w x lo len)).setWidth w =
      T.extractLsb' (w * ((ev nx reg ld x).toNat >>> lo % 2 ^ len)) w := by
  have e (X : W) (a b) (hb : b ≤ 6) : (X.ext a b).toNat = X.toNat >>> a % 2 ^ b := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hb
    have := Nat.mod_lt (X.toNat >>> a) (Nat.two_pow_pos b)
    rw [W.ext, BitVec.toNat_ofNat]; omega
  have l1 : Nat.log2 8 = 3 := by decide
  have l2 : Nat.log2 4 = 2 := by decide
  have l3 : Nat.log2 16 = 4 := by decide
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
  all_goals
    simp only [pick, Nat.reduceEqDiff, ite_false, Nat.reduceDiv, Nat.reduceSub, l1, l2, l3, E.ext, E.shl,
      E.op1, E.op2, E.nat, E.eval]
    rw [Op.eval.eq_def (.ext 0 _), Op.eval.eq_def .shr, Op.eval.eq_def .shl]
    simp (disch := decide) only [Op.eval, Src.eval.eq_3, BitVec.toNat_shiftLeft, e, Nat.shiftRight_add, BitVec.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod, Nat.reduceLT, ite_true, Nat.shiftLeft_eq]
    generalize (E.eval _ nx reg ld x).toNat >>> lo = v
    simp only [Nat.shiftRight_eq_div_pow]
    rw [ht _ (by omega), ite_eq_left (by omega), ext_eq, back (by decide)]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp (disch := omega) only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, decide_eq_true, Bool.true_and]
    congr 1; omega

theorem sim_VPSHUFB {a b c i} (h : tr (VPSHUFB a b c) = some i)
    (cl : wide_class (VPSHUFB a b c) = true) : Sim (VPSHUFB a b c) i := by
  refine sim_bin (w := 8)
    (f := fun _ a b j => .mux ((lane b 64 (j / 8)).ext (j % 8 * 8 + 7) 1) zero
      (pick ((table a 8).drop (j / 16 * 2) |>.take 2) 8 (lane b 64 (j / 8)) (j % 8 * 8) 4))
    (fun _ => pshufb) h cl (by decide) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    fun z hz nx reg ld _ A B _ x y _ hA hB _ q hq => ?_
  obtain rfl := List.mem_singleton.1 hz
  rw [el_wmap3 (k := 16) rfl _ _ _ _ hq]
  simp only [vbits] at hq hA hB
  have p := pick_eval (nx := nx) (reg := reg) (ld := ld) (lo := q % 8 * 8) (x := lane B 64 (q / 8))
    (t := (table A 8).drop (q / 16 * 2) |>.take 2) (x.extractLsb' (128 * (q / 16)) 128) (.inl ⟨rfl, rfl⟩)
    fun l hl => by
      rw [field_field _ (by omega), show 128 * (q / 16) + 64 * l = 64 * (q / 16 * 2 + l) by omega,
        ← hA.table (k := 8) (by omega) (by omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show l < 2 by omega), List.getElem?_drop]
  have e (x ix : BitVec 128) (j) (hj : j < 16) : (pshufb x ix).extractLsb' (8 * j) 8 =
      if (ix.extractLsb' (8 * j) 8).toNat < 128 then
        x.extractLsb' (8 * ((ix.extractLsb' (8 * j) 8).toNat % 16)) 8 else 0#8 := by
    simpa only [bits_at, BitVec.setWidth_eq, pshufb] using bits_at_of_lanes 16 (fun j =>
      let c := (bits_at ix (8 * j) 8 : BitVec 8).toNat
      if c < 128 then (bits_at x (8 * (c % 16)) 8 : BitVec 8) else 0#8) (M := 128) (by decide) j hj
  rw [e _ _ _ (by omega),
    ← el_of_lane y (k := 16) rfl, E.mux, ev, E.eval, Op.eval, apply_ite (BitVec.setWidth 8), p, E.ext, E.op1,
    E.eval, Op.eval, show E.eval _ nx reg ld (lane B 64 (q / 8)) = _ from hB.lane (by omega), ext_eq,
    field_field y (by omega)]
  have b : (y.extractLsb' (64 * (q / 8) + (q % 8 * 8 + 7)) 1).setWidth 64 = 0 ↔
      (y.extractLsb' (8 * q) 8).toNat < 128 := by
    rw [show 64 * (q / 8) + (q % 8 * 8 + 7) = 8 * q + 7 by omega, ← field_field (n := 8) _ (by decide)]
    generalize y.extractLsb' (8 * q) 8 = v
    revert v; decide
  have n : (y.extractLsb' (64 * (q / 8)) 64).toNat >>> (q % 8 * 8) % 2 ^ 4 =
      (y.extractLsb' (8 * q) 8).toNat % 16 := by
    rw [show ∀ v : BitVec 8, v.toNat % 16 = (v.extractLsb' 0 4).toNat from fun _ => rfl,
      ← BitVec.extractLsb'_toNat, field_field _ (by omega), field_field _ (by omega)]
    congr 2; omega
  simp only [b, n, hB.lane (show 64 * (q / 8) < 256 by omega)]
  rfl

theorem sim_VPERMI2W {a b c i} (h : tr (VPERMI2W a b c) = some i)
    (cl : wide_class (VPERMI2W a b c) = true) : Sim (VPERMI2W a b c) i := by
  obtain ⟨r, x, z, O, hz, rfl, rfl, src, n, rfl⟩ := v3_inv h
  obtain rfl : z = V512 := by cases z <;> first | rfl | cases cl
  refine sim_three (w := 16) (d := r) (a := x) permi2w cl src n (by decide)
    (f := fun j => pick (table (.v x.toNat 512) 8 ++ table O 8) 16
      (lane (.v r.toNat 512) 64 (j * 16 / 64)) (j * 16 % 64) 6) ?_ (fun _ => rfl) (fun _ _ _ => above_512 _)
    fun nx reg ld u v y hD hA hB _ q hq => ?_
  · have e (l) : (Dec.vI .vpermi2w l).effect = perm2 (Dec.vI .vpermi2w l) 16 true := rfl
    rw [e, perm2, noNarrowBcast, ite_eq_right (fun k => by cases src.whole.symm.trans k.2), src.bin r x n]
    rfl
  simp only [vbits] at hD hA hB hq
  rw [pick_eval (y ++ v) (.inr ⟨rfl, .inr rfl⟩) fun l hl => ?_, permi2w,
    el_of_lane _ (k := 8) rfl, lane_lanes128 _ _ _ (by decide) (by omega),
    el_each8 _ _ (by decide) (by omega), ← el_of_lane u (k := 8) rfl,
    hD.lane (by omega), ← BitVec.extractLsb'_toNat, field_field _ (by omega),
    show 64 * (q * 16 / 64) + q * 16 % 64 = 16 * q + 0 by omega, ← field_field (n := 16) _ (by omega)]
  · generalize u.extractLsb' (16 * q) 16 = j
    simp only [bits_at, BitVec.setWidth_eq, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    split
    · rw [field_high _ _ (by omega)]; exact congrArg (y.extractLsb' · 16) (by omega)
    · rw [field_low _ _ (by omega)]; exact congrArg (v.extractLsb' · 16) (by omega)
  · have len (O k) : (table O k).length = k := by simp [table]
    by_cases k : l < 8
    · rw [field_low _ _ (by omega), ← hA.table k (by omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append, len, k, ite_true]
    · rw [field_high _ _ (by omega), show 64 * l - 512 = 64 * (l - 8) by omega,
        ← hB.table (k := 8) (by omega) (by omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append, len, k, ite_false]

end FrodoAsm.Bridge.X86
