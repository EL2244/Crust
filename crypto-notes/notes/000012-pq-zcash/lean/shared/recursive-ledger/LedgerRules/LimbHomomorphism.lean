import LedgerRules.GateAlgebra
import LedgerRules.FormValues
/-! Evaluation of limb terms is a homomorphism into the value algebra; zero terms vanish iff the check holds. -/
set_option linter.unusedSimpArgs false
namespace CompiledCircuits
open TowerField RowChecker Leaf LedgerRules.ChainCircuits
variable {ρ : Env}
theorem v_ap (o l) : (ap o l).v ρ = (sem ρ o (l.map (·.v ρ))).getD 0 0 := by rw [Tm.v, ev_ap]
theorem v_out (j o l) : (Tm.out j (ap o l)).v ρ = (sem ρ o (l.map (·.v ρ))).getD j 0 := by rw [← ev_ap]; rfl
@[simp] theorem v_cs (k) : (cs k).v ρ = k := rfl
@[simp] theorem v_cst (k) : (Tm.app (.cst k) .nil).v ρ = k := rfl
@[simp] theorem bitK_one (b) : bitK b = 1#64 ↔ b = true := by cases b <;> decide
@[simp] theorem bitK_zero (b) : bitK b = 0#64 ↔ b = false := by cases b <;> decide
@[simp] theorem v_x2 (x y) : (x2 x y).v ρ = x.v ρ ^^^ y.v ρ := by unfold x2; split <;> (try split) <;> simp_all [v_ap, sem]
@[simp] theorem v_nt (b) : (nt b).v ρ = bitK (b.v ρ ≠ 1) := by unfold nt; split; rfl; simp [v_ap, sem]
@[simp] theorem v_gt (x b) : (gt x b).v ρ = if b.v ρ = 1 then x.v ρ else 0 := by
  unfold gt; split
  · split <;> simp_all
  · split; · simp_all
    by_cases e : b.v ρ = 1#64 <;> split <;> simp_all [v_ap, sem, bitK]
  · simp [v_ap, sem]
@[simp] theorem v_mux (b x y) : (mux b x y).v ρ = if b.v ρ = 1 then x.v ρ else y.v ρ := by
  rw [mux, v_x2, v_gt, v_x2]; split
  · rw [BitVec.xor_comm (x.v ρ), ← BitVec.xor_assoc]; simp
  · simp
abbrev V4 (ρ : Env) (x : D Tm) : Dg := mapD (·.v ρ) x
@[simp] theorem v4_cs (d) : V4 ρ (mapD cs d) = d := rfl
theorem v4_mux (b x y) : V4 ρ (zip (mux b) x y) = if b.v ρ = 1 then V4 ρ x else V4 ρ y := by simp only [V4, mapD, zip, v_mux]; split <;> rfl
theorem v4_call (n fl k p q) : V4 ρ (callT n fl k p q) = cmpC ρ.c n fl (V4 ρ k) (V4 ρ p) (V4 ρ q) := by simp only [V4, mapD, callT, outs, v_out]; rfl
theorem v4_chain : ∀ k xs, V4 ρ (chain callT (mapD cs Z) k xs) = chain (cmpC ρ.c) Z (V4 ρ k) (xs.map (V4 ρ))
  | _, [] => rfl
  | _, [_] => v4_call ..
  | _, [_, _] => v4_call ..
  | k, a :: b :: c :: l => (v4_chain (callT 64 0 k a b) (c :: l)).trans (by rw [v4_call]; rfl)
theorem grp_flat (xs : List (D Tm)) : grp ((xs.flatMap D.l).map (·.v ρ)) = xs.map (V4 ρ) := by induction xs with
  | nil => rfl
  | cons a l ih => exact congrArg _ ih
theorem v_carry (x y c) : (Tm.out 1 (sbc x y c)).v ρ = 1#64 ↔ (y.v ρ).toNat < (x.v ρ).toNat ∨ (y.v ρ).toNat = (x.v ρ).toNat ∧ c.v ρ = 1#64 := by
  have := (y.v ρ).isLt
  simp only [sbc, alu, v_out, sem, List.map, List.getD_cons_succ, List.getD_cons_zero, v_x2, v_cs, BitVec.xor_allOnes, BitVec.toNat_not, bitK_one, decide_eq_true_eq]
  by_cases e : c.v ρ = 1#64 <;> simp only [e, BitVec.ofNat_eq_ofNat, ite_true, ite_false, decide_true, decide_false, bitK, Bool.false_eq_true, BitVec.toNat_ofNat, and_true, and_false, or_false] <;> constructor <;> intro <;> omega
theorem bits_ok (bs : List Tm) : ∀ i, ((bitsT i bs).map (·.v ρ)).foldr (· ^^^ ·) 0 = BitVec.ofNat 64 (ofBits (bs.map fun t => decide (t.v ρ = 1))) <<< i := by
  induction bs with
  | nil => intro i; simp [bitsT, ofBits]
  | cons b l ih =>
    intro i; simp only [bitsT, List.map_cons, List.foldr_cons, ih, v_gt, v_cs, ofBits]
    generalize List.foldr _ 0 _ = n
    apply BitVec.eq_of_getLsbD_eq; intro j h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, h, decide_true, Bool.true_and]
    rcases Nat.lt_trichotomy j i with k | rfl | k
    · split <;> simp [k, Nat.lt_succ_of_lt k, k.ne']
    · split <;> simp only [*, decide_true, decide_false] <;> simp [Nat.testBit_zero, Nat.add_mod, h]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt k
      rw [show i + m + 1 - i = m + 1 by omega, show i + m + 1 - (i + 1) = m by omega, Nat.testBit_succ]
      have : ∀ z : Bool, (2 * n + z.toNat) / 2 = n := fun z => by cases z <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
      rw [this]; split <;> simp [show m + 1 < 64 by omega, show m < 64 by omega, show ¬ i + m + 1 < i by omega, show i ≠ i + m + 1 by omega]
variable {W} {o : LedgerRules.Ops W} {cv dec enc} (h : RealOn o ρ.c cv dec enc) (hx : ρ.x = extH o dec enc)
include h hx
theorem hT (t xs) : dec (V4 ρ (HT cv t xs)) = o.H t (xs.map (evF ρ dec).w) := by
  rw [show xs.map (evF ρ dec).w = (xs.map (V4 ρ)).map dec from by rw [List.map_map]; rfl]
  unfold HT; split
  · next k => rw [Bool.and_eq_true] at k; rw [v4_chain, h.H _ _ (by simpa [short] using k.1) k.2]; rfl
  split
  · next k => obtain ⟨l, rfl, n⟩ := k; obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 l; rw [v4_call]; exact (h.M _ n).symm
  · rw [← grp_flat, ← h.de (o.H _ _)]; simp only [V4, mapD, outs, v_out, sem, hx, extH]; rfl
theorem hom : Hom (evF ρ dec) (tmAlg cv) (val o) where
  H := hT h hx
  Hb b s t xs := by
    show dec (V4 ρ (ite _ _ _)) = o.H (if decide (b.v ρ = 1) = true then s else t) _
    rw [← hT h hx]; split
    · next k =>
      simp only [Bool.and_eq_true] at k
      rw [v4_chain, v4_mux]; by_cases e : b.v ρ = 1 <;> simp only [e, ite_true, ite_false, decide_true, decide_false, Bool.false_eq_true, HT, k, Bool.and_self, v4_chain]
    · rw [v4_mux]; by_cases e : b.v ρ = 1 <;> simp only [e, ite_true, ite_false, decide_true, decide_false, Bool.false_eq_true]
  nd t b c s := by
    show dec (V4 ρ (ite _ _ _)) = o.H t (if decide (b.v ρ = 1) = true then [dec (V4 ρ s), dec (V4 ρ c)] else [dec (V4 ρ c), dec (V4 ρ s)])
    split; swap
    · rw [v4_mux]; by_cases e : b.v ρ = 1 <;> simp only [e, ite_true, ite_false, decide_true, decide_false, Bool.false_eq_true] <;> exact hT h hx ..
    have := fun x y : D Tm => h.H t [V4 ρ x, V4 ρ y] rfl ‹_›
    simp only [V4, mapD, outs, v_out, sem, D.l, List.map, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
    by_cases e : b.v ρ = 1 <;> simp only [e, ite_true, ite_false, decide_true, decide_false, Bool.false_eq_true] <;> exact (this _ _).symm
  pk a b c d := (h.num _).symm
  cN x := rfl
  cB x := by cases x <;> rfl
  sel b x y := by
    show dec (V4 ρ (zip _ _ _)) = if decide (b.v ρ = 1) = true then _ else _
    rw [v4_mux]; by_cases e : b.v ρ = 1 <;> simp only [e, ite_true, ite_false, decide_true, decide_false, Bool.false_eq_true] <;> rfl
  selN b x y := by by_cases e : b.v ρ = 1#64 <;> simp [evF, tmAlg, val, e]
  ltW x y := by
    refine Eq.trans ?_ (h.lt _ _).symm
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    have := (x.a.v ρ).isLt; have := (x.b.v ρ).isLt; have := (x.c.v ρ).isLt; have := (y.a.v ρ).isLt; have := (y.b.v ρ).isLt; have := (y.c.v ρ).isLt
    simp only [evF, tmAlg, decide_eq_decide, v_nt, BitVec.ofNat_eq_ofNat, bitK_one, ne_eq, decide_eq_true_eq, v_carry, v_cs, nat, limbs, mapD, UInt64.toNat, and_true]
    constructor <;> intro <;> omega
  lt x y := by
    simp only [evF, tmAlg, val, decide_eq_decide, v_nt, BitVec.ofNat_eq_ofNat, bitK_one, ne_eq, decide_eq_true_eq, v_carry, v_cs, UInt64.lt_iff_toNat_lt, UInt64.toNat, and_true]
    omega
  add x y := by simp [evF, tmAlg, val, alu, v_out, sem, bitK]
  sub x y := by
    apply UInt64.toBitVec_inj.1; show (Tm.out 0 (sbc x y (cs 1))).v ρ = x.v ρ - y.v ρ
    simp [sbc, alu, v_out, sem, bitK, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]; exact BitVec.xor_allOnes
  bits bs := by
    apply UInt64.toBitVec_inj.1; show (ap .xor _).v ρ = _
    rw [v_ap]; exact (bits_ok bs 0).trans (by simp [val, evF]; rfl)
  odd x := by
    show decide ((ap (.tst 0) [x]).v ρ = 1#64) = ((⟨x.v ρ⟩ : UInt64) % 2 == 1)
    rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_mod]; simp [v_ap, sem, UInt64.toNat, BitVec.getLsbD, Nat.testBit_zero, -BitVec.getLsbD_eq_getElem]
  and x y := by by_cases e : y.v ρ = 1#64 <;> simp [evF, tmAlg, val, e]
  or x y := by by_cases e : y.v ρ = 1#64 <;> by_cases d : x.v ρ = 1#64 <;> simp [evF, tmAlg, val, e, d, bitK]
  not x := by simp [evF, tmAlg, val]
omit hx in
theorem zeros_iff [DecidableEq W] (c) : (∀ z ∈ zeros c, z.v ρ = 0) ↔ (c.map (evF ρ dec)).ok = true := by
  have inj : ∀ a b, dec a = dec b ↔ a = b := fun a b => ⟨fun e => by rw [← h.ed a, e, h.ed], congrArg _⟩
  cases c with
  | eqW g x y => by_cases e : g.v ρ = 1#64 <;> simp [zeros, zip, D.l, Chk.map, Chk.ok, evF, e, inj, mapD]
  | eqN g x y => by_cases e : g.v ρ = 1#64 <;> simp [zeros, Chk.map, Chk.ok, evF, e]
  | isT g b => by_cases e : g.v ρ = 1#64 <;> simp [zeros, Chk.map, Chk.ok, evF, e]
#print axioms hom
#print axioms zeros_iff
end CompiledCircuits
