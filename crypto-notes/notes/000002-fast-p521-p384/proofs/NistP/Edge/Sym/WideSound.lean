import NistP.Edge.Sym.BaseSound
import NistP.Edge.Sym.BitsSound
/-!
# Numbers of 64 and 128 bits
-/
namespace NistP.Edge.Sym
open Isa Isa.Sym NistP.Word

variable {F : Calls} {σ : Nat → W} {Γ : Ctx} {s : S} {E : Env}

theorem le_top (x : W) : x.toNat ≤ top := by have := x.isLt; unfold top; omega
theorem den_cst {n : Nat} (h : n ≤ top) : (den σ (cst n)).toNat = n := by
  unfold top at h; simp only [cst, den, BitVec.toNat_ofNat]; omega
theorem cst_is {n : Nat} (h : n ≤ top) : Num.Is σ ⟨cst n, n, n⟩ n := ⟨(den_cst h).symm, Nat.le_refl _⟩
theorem top_is (v : SV) (k : Nat) : Num.Is σ ⟨v, top, k⟩ (den σ v).toNat := ⟨rfl, le_top _⟩
theorem toNat_ofBool (b : Bool) : (W.ofBool b).toNat = b.toNat := by cases b <;> rfl
theorem toNat_ne (x : W) : (x.toNat != 0) = decide (x ≠ 0) := by
  by_cases h : x = 0
  · subst h; rfl
  · have : x.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
    rw [decide_eq_true h]; exact bne_iff_ne.2 this

theorem ev_mux (c a b : W) : Isa.Op.eval .mux c a b = if c ≠ 0 then a else b := by
  rw [Isa.Op.eval]; by_cases z : c = 0
  · rw [if_pos z, if_neg (not_not_intro z)]
  · rw [if_neg z, if_pos z]

theorem ofNum_is {a : Num} {n : Nat} (h : a.Is σ n) : (ofNum a).Is Γ σ s (.int n) := by
  unfold ofNum
  split
  · rename_i v e
    show _ = _
    rw [h.1, e]; rfl
  · exact ⟨n, rfl, h⟩
theorem mk_is {v : SV} {most weak : Nat} (h : (den σ v).toNat ≤ most) : (mk v most weak).Is Γ σ s (.int (den σ v).toNat) :=
  ofNum_is ⟨rfl, Nat.le_min.2 ⟨h, le_top _⟩⟩
theorem pair_is {a b : Num} {n i : Nat} (h : a.Is σ n) (k : b.Is σ i) : (pair a b).Is Γ σ s (.int (n + 2 ^ 64 * i)) := by
  unfold pair
  split
  · rename_i x y e1 e2
    show _ = _
    rw [h.1, k.1, e1, e2]; rfl
  · cases e : b.v == .c 0
    · exact ⟨n, i, rfl, h, k⟩
    · refine ⟨n, ?_, h⟩
      rw [k.1, eq_of_beq e]; rfl
theorem mkD_is (a b : SV) : (mkD a b).Is Γ σ s (.int (C.pair (den σ a) (den σ b)).toNat) := by
  rw [C.toNat_pair]; exact pair_is (top_is ..) (top_is ..)

theorem num_good (v : V) : Good F σ (num v) fun a => ∀ Γ s x, v.Is Γ σ s x → ∃ n, x = .int n ∧ a.Is σ n := by
  unfold num
  split
  · exact .cond' (fun h => .pure' fun _ _ _ e => ⟨_, e, cst_is (Nat.le_of_ble_eq_true h)⟩) fun _ => .fail'
  · exact .pure' fun _ _ _ e => e
  · exact .pure' fun _ _ _ ⟨n, _, e, k, _⟩ => ⟨n, e, k⟩
  · exact .pure' fun _ _ _ ⟨n, e, k, _⟩ => ⟨n, e, k⟩
  · rename_i a
    refine (op_good _ _ _ _).bind' fun r => .pure' fun h _ _ _ e => ⟨_, e, ?_, ?_⟩
    · show _ = (den σ r).toNat
      rw [h, ev_mux]; split <;> rename_i z
      · rw [decide_eq_true z]; rfl
      · rw [decide_eq_false z]; rfl
    · exact Bool.toNat_le _
  · rename_i a
    refine (op_good _ _ _ _).bind' fun r => .pure' fun h _ _ _ e => ⟨_, e, ?_, ?_⟩
    · show _ = (den σ r).toNat
      rw [h, Isa.Op.eval, toNat_ofBool]; by_cases z : den σ a = 0
      · rw [decide_eq_true z, decide_eq_false (not_not_intro z)]; rfl
      · rw [decide_eq_false z, decide_eq_true z]; rfl
    · exact Bool.toNat_le _
  · rename_i a n
    refine .check' fun c => (op_good _ _ _ _).bind' fun u => (op_good _ _ _ _).bind' fun r => .pure' fun e2 e1 _ _ _ ⟨i, h, e⟩ =>
      ⟨_, e, ?_, by have := h.2; show _ ≤ min _ _; omega⟩
    have c := den_cst (σ := σ) (Nat.le_of_ble_eq_true c)
    show _ = (den σ r).toNat
    rw [e2, ev_mux, e1, Isa.Op.eval, c, ← h.1]
    by_cases z : n < i
    · rw [decide_eq_true z, if_pos (by decide), c]; omega
    · rw [decide_eq_false z, if_neg (by decide), ← h.1]; omega
  · exact .fail'

theorem wide_good (v : V) : Good F σ (wide v) fun a => ∀ Γ s x, v.Is Γ σ s x →
    x = .int ((den σ a.1).toNat + 2 ^ 64 * (den σ a.2).toNat) := by
  unfold wide
  split
  · exact .pure' fun _ _ _ ⟨n, i, e, h, k⟩ => by rw [e, h.1, k.1]
  · refine .cond' (fun h => .pure' fun _ _ _ e => ?_) fun _ => .fail'
    have := Nat.blt_eq ▸ h
    rw [show _ = _ from e]
    simp only [cst, den, BitVec.toNat_ofNat, Val.int.injEq]; omega
  · refine (num_good _).bind' fun a => .pure' fun h _ _ _ e => ?_
    obtain ⟨n, e, k⟩ := h _ _ _ e
    rw [e, k.1]; rfl

theorem wide_pair (v : V) : Good F σ (wide v) fun a => ∀ Γ s x, v.Is Γ σ s x → x = .int (C.pair (den σ a.1) (den σ a.2)).toNat :=
  (wide_good v).mono fun _ h Γ s x e => by rw [C.toNat_pair]; exact h Γ s x e

theorem den_small {n : Nat} (h : n < 64) : (den σ (cst n)).toNat = n := den_cst (by unfold top; omega)
theorem ev_shr (x z : W) {n : Nat} (h : n < 64) : Isa.Op.eval .shr x (den σ (cst n)) z = x >>> n := by
  simp only [Isa.Op.eval, den_small h, h, ite_true]
theorem ev_shl (x z : W) {n : Nat} (h : n < 64) : Isa.Op.eval .shl x (den σ (cst n)) z = x <<< n := by
  simp only [Isa.Op.eval, den_small h, h, ite_true]
theorem ev_sar (x z : W) {n : Nat} (h : n < 64) : Isa.Op.eval .sar x (den σ (cst n)) z = x.sshiftRight n := by
  simp only [Isa.Op.eval, den_small h]; rw [Nat.min_eq_left (by omega)]

theorem funnel_good (lo hi : SV) {n : Nat} (h0 : 0 < n) (h : n < 64) :
    Good F σ (funnel lo hi n) fun r => den σ r = den σ lo >>> n ||| den σ hi <<< (64 - n) :=
  (op_good _ _ _ _).bind' fun _ => (op_good _ _ _ _).bind' fun _ => (op_good _ _ _ _).mono fun _ e e2 e1 => by
    rw [e, e1, e2, ev_shr _ _ h, ev_shl _ _ (by omega)]; rfl

theorem shift128_good (left signed : Bool) (lo hi : SV) {n : Nat} (h : n < 128) :
    Good F σ (shift128 left signed lo hi n) fun r => r.Is Γ σ s (.int (
      let x := C.pair (den σ lo) (den σ hi)
      if left then x <<< n else if signed then x.sshiftRight n else x >>> n).toNat) := by
  unfold shift128
  refine .cond' (fun z => .pure' ?_) fun z => ?_
  · rw [Nat.eq_of_beq_eq_true z]
    simpa using mkD_is lo hi
  have h0 : 0 < n := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false z)
  refine .cond' (fun l => ?_) fun l => .cond' (fun g => ?_) fun g => ?_ <;>
    refine .cond' (fun c => ?_) fun c => ?_ <;>
    simp only [Nat.blt_eq, Bool.eq_false_iff, ne_eq, Nat.not_lt] at c <;> simp only [*, ite_true, Bool.false_eq_true, ite_false]
  · refine (op_good _ _ _ _).bind' fun _ => (funnel_good lo hi (by omega) (by omega)).bind' fun _ => .pure' fun e2 e1 => ?_
    rw [C.shl128_low h0 c, ← e2, ← ev_shl (σ := σ) _ _ c, ← e1]; exact mkD_is ..
  · refine (op_good _ _ _ _).bind' fun _ => .pure' fun e1 => ?_
    rw [C.shl128_high c, ← ev_shl (σ := σ) _ _ (by omega), ← e1]; exact mkD_is (cst 0) _
  · refine (funnel_good lo hi h0 c).bind' fun _ => (op_good _ _ _ _).bind' fun _ => .pure' fun e2 e1 => ?_
    rw [C.sar128_low h0 c, ← e1, ← ev_sar (σ := σ) _ _ c, ← e2]; exact mkD_is ..
  · refine (op_good _ _ _ _).bind' fun _ => (op_good _ _ _ _).bind' fun _ => .pure' fun e2 e1 => ?_
    rw [C.sar128_high c, ← ev_sar (σ := σ) (n := n - 64) _ _ (by omega), ← e1, ← ev_sar (σ := σ) (n := 63) _ _ (by omega), ← e2]; exact mkD_is ..
  · refine (funnel_good lo hi h0 c).bind' fun _ => (op_good _ _ _ _).bind' fun _ => .pure' fun e2 e1 => ?_
    rw [C.shr128_low h0 c, ← e1, ← ev_shr (σ := σ) _ _ c, ← e2]; exact mkD_is ..
  · refine (op_good _ _ _ _).bind' fun _ => .pure' fun e1 => ?_
    rw [C.shr128_high c, ← ev_shr (σ := σ) _ _ (by omega), ← e1]; exact mkD_is _ (cst 0)

/-- What an operation gives. -/
def Evals (Γ : Ctx) (σ : Nat → W) (s : S) (o : Edge.Op) (t : Ty) (x y r : V) : Prop :=
  ∀ X Y, x.Is Γ σ s X → y.Is Γ σ s Y → ∃ a b n, X = .int a ∧ Y = .int b ∧ o.eval t a b = some n ∧ r.Is Γ σ s (.int n)

theorem isZero_den {v : SV} (h : isZero v = true) : den σ v = 0 := by rw [eq_of_beq h]; rfl

theorem bin128'_good (o : Edge.Op) {t : Ty} (ht : t.bits = 128) (x y : V) : Good F σ (bin128' o t x y) (Evals Γ σ s o t x y) := by
  unfold bin128'
  refine (wide_pair x).bind' fun ⟨a, b⟩ => ?_
  dsimp only
  split
  · split
    · refine .check' fun c => (shift128_good (Γ := Γ) (s := s) _ _ a b (by simp at c; exact c.1)).mono fun r h hx X Y e1 e2 => ?_
      simp at c
      exact ⟨_, _, _, hx _ _ _ e1, e2, shl_bv ht c.2 _ c.1, h⟩
    · exact .fail'
  · split
    · refine .check' fun c => (shift128_good (Γ := Γ) (s := s) _ _ a b (by simp at c; exact c)).mono fun r h hx X Y e1 e2 => ?_
      simp at c
      cases g : t.signed <;> rw [g] at h
      · exact ⟨_, _, _, hx _ _ _ e1, e2, shr_bv ht g _ c, h⟩
      · exact ⟨_, _, _, hx _ _ _ e1, e2, sar_bv ht g _ c, h⟩
    · exact .fail'
  refine (wide_pair y).bind' fun ⟨c, d⟩ => ?_
  dsimp only
  split
  · refine (op_good _ _ _ _).bind' fun p => (op_good _ _ _ _).bind' fun q => .pure' fun e2 e1 hy hx X Y k1 k2 =>
      ⟨_, _, _, hx _ _ _ k1, hy _ _ _ k2, rfl, ?_⟩
    rw [← BitVec.toNat_and, pair_bits and (· &&& ·) (fun _ _ _ => BitVec.getLsbD_and ..)]
    have := mkD_is (Γ := Γ) (σ := σ) (s := s) p q
    rwa [e1, e2] at this
  · refine (op_good _ _ _ _).bind' fun p => (op_good _ _ _ _).bind' fun q => .pure' fun e2 e1 hy hx X Y k1 k2 =>
      ⟨_, _, _, hx _ _ _ k1, hy _ _ _ k2, rfl, ?_⟩
    rw [← BitVec.toNat_or, pair_bits or (· ||| ·) (fun _ _ _ => BitVec.getLsbD_or ..)]
    have := mkD_is (Γ := Γ) (σ := σ) (s := s) p q
    rwa [e1, e2] at this
  · refine (op_good _ _ _ _).bind' fun p => (op_good _ _ _ _).bind' fun q => .pure' fun e2 e1 hy hx X Y k1 k2 =>
      ⟨_, _, _, hx _ _ _ k1, hy _ _ _ k2, rfl, ?_⟩
    rw [← BitVec.toNat_xor, pair_bits xor (· ^^^ ·) (fun _ _ _ => BitVec.getLsbD_xor ..)]
    have := mkD_is (Γ := Γ) (σ := σ) (s := s) p q
    rwa [e1, e2] at this
  · refine .check' fun w => (op_good _ _ _ _).bind' fun p => (op_good _ _ _ _).bind' fun _ => (op_good _ _ _ _).bind' fun q =>
      .pure' fun e3 e2 e1 hy hx X Y k1 k2 => ⟨_, _, _, hx _ _ _ k1, hy _ _ _ k2, add_bv ht w .., ?_⟩
    have := mkD_is (Γ := Γ) (σ := σ) (s := s) p q
    rw [e1, e3, e2] at this
    rwa [C.add128_ok]
  · refine .check' fun w => (op_good _ _ _ _).bind' fun p => (op_good _ _ _ _).bind' fun _ => (op_good _ _ _ _).bind' fun q =>
      .pure' fun e3 e2 e1 hy hx X Y k1 k2 => ⟨_, _, _, hx _ _ _ k1, hy _ _ _ k2, sub_bv ht w .., ?_⟩
    have := mkD_is (Γ := Γ) (σ := σ) (s := s) p q
    rw [e1, e3, e2] at this
    rwa [C.sub128_ok]
  · refine .check' fun w => .cond' (fun z => ?_) fun _ => ?_
    · refine (op_good _ _ _ _).bind' fun p => (op_good _ _ _ _).bind' fun q => .pure' fun e2 e1 hy hx X Y k1 k2 =>
        ⟨_, _, _, hx _ _ _ k1, hy _ _ _ k2, mul_bv ht w .., ?_⟩
      have := mkD_is (Γ := Γ) (σ := σ) (s := s) p q
      rw [e1, e2] at this
      rw [Bool.and_eq_true] at z
      rwa [isZero_den z.1, isZero_den z.2, ← C.zext_ok, ← C.zext_ok, C.mulw_ok]
    · refine (op_good _ _ _ _).bind' fun _ => (same_good _ _).bind' fun _ => .check' fun z1 =>
        (op_good _ _ _ _).bind' fun _ => (same_good _ _).bind' fun _ => .check' fun z2 =>
        (op_good _ _ _ _).bind' fun p => (op_good _ _ _ _).bind' fun q => .pure' fun e2 e1 s2 r2 s1 r1 hy hx X Y k1 k2 =>
        ⟨_, _, _, hx _ _ _ k1, hy _ _ _ k2, mul_bv ht w .., ?_⟩
      have := mkD_is (Γ := Γ) (σ := σ) (s := s) p q
      rw [e1, e2] at this
      rw [s1 z1, s2 z2, r1, r2]
      exact (congrArg (fun x : C.U128 => V.Is Γ σ s _ (.int x.toNat))
        ((congr (congrArg HMul.hMul (C.sext_ok _).symm) (C.sext_ok _).symm).trans (C.smulw_ok ..))).mpr this
  · exact .fail'

theorem upTo_is {x : V} {n : Nat} (h : x.Is Γ σ s (.int n)) (l : upTo x < 2 ^ 128) : n ≤ upTo x := by
  cases x <;> simp only [upTo] at l ⊢ <;> try omega
  · cases (h : Val.int n = _); exact Nat.le_refl _
  · obtain ⟨_, e, k⟩ := h; cases e; exact k.2
  · obtain ⟨_, _, e, k, _⟩ := h; cases e; exact k.2
  · obtain ⟨_, _, e, k, k'⟩ := h; cases e; exact Nat.add_le_add k.2 (Nat.mul_le_mul_left _ k'.2)
  · cases (h : Val.int n = _); exact Bool.toNat_le _
  · obtain ⟨_, e, k, _⟩ := h; cases e; exact k.2

theorem within128_is {r : V} {n m : Nat} (h : r.Is Γ σ s (.int n)) (l : n ≤ m) : (within128 m r).Is Γ σ s (.int n) := by
  cases r <;> try exact h
  · obtain ⟨_, e, k⟩ := h; cases e; exact ⟨_, rfl, k.1, Nat.le_min.2 ⟨k.2, l⟩⟩
  · obtain ⟨a, b, e, k, k'⟩ := h; cases e
    exact ⟨a, b, rfl, k, k'.1, Nat.le_min.2 ⟨k'.2, (Nat.le_div_iff_mul_le (by decide)).2 (by omega)⟩⟩

theorem bounded128_good (o : Edge.Op) {t : Ty} (ht : t.bits = 128) (x y : V) : Good F σ (bounded128 o t x y) (Evals Γ σ s o t x y) := by
  refine (bin128'_good (Γ := Γ) (s := s) o ht x y).bind' fun r => .pure' fun h X Y k1 k2 => ?_
  obtain ⟨a, b, n, rfl, rfl, e, k⟩ := h X Y k1 k2
  refine ⟨a, b, n, rfl, rfl, e, ?_⟩
  split
  case h_2 => exact k
  rename_i m hm
  unfold bound128 at hm
  generalize hc : (_ && _) = c at hm
  cases c
  · cases hm
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
  have a1 := upTo_is k1 hc.1.1
  have b1 := upTo_is k2 hc.1.2
  refine within128_is k ?_
  simp only [cond_true] at hm
  split at hm <;> cases hm
  · cases e
    exact le_ones (Nat.or_lt_two_pow (lt_ones (by omega)) (lt_ones (by omega)))
  · cases (k2 : Val.int b = _)
    simp only [Edge.Op.eval, Ty.val_unsigned hc.2, Option.ite_none_right_eq_some, Option.some.injEq] at e
    rw [← e.2, show (a : Int) >>> b = ((a >>> b : Nat) : Int) from rfl, Ty.pat_nat]
    simp only [Nat.shiftRight_eq_div_pow]
    exact Nat.le_trans (Nat.mod_le ..) (Nat.div_le_div_right a1)
  · cases (k2 : Val.int b = _)
    simp only [Edge.Op.eval, Ty.val_unsigned hc.2, Ty.fit, Option.ite_none_right_eq_some, Option.some.injEq] at e
    rw [← e.2.2, show (a : Int) * 2 ^ b = ((a * 2 ^ b : Nat) : Int) by simp, Ty.pat_nat, Nat.shiftLeft_eq]
    exact Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul_right _ a1)

theorem smul_fits {t : Ty} (ht : t.bits = 128) (g : t.signed = true) (a c : W) :
    Edge.Op.eval .mul t (a.signExtend 128).toNat (c.signExtend 128).toNat = some (a.signExtend 128 * c.signExtend 128).toNat := by
  have h := mul_bv (t := { t with wraps := true }) ht rfl (a.signExtend 128) (c.signExtend 128)
  have e : ∀ x : W, t.val (x.signExtend 128).toNat = x.toInt := fun x => by
    rw [val_signed ht g, BitVec.toInt_signExtend_of_le (by decide)]
  have e' : ∀ n, Ty.val { t with wraps := true } n = t.val n := fun _ => rfl
  simp only [Edge.Op.eval, Ty.fit, e', e, true_or, ite_true, Option.some.injEq] at h ⊢
  have p : t.pat (a.toInt * c.toInt) = (a.signExtend 128 * c.signExtend 128).toNat := h
  have a1 := BitVec.toInt_lt (x := a); have a2 := BitVec.le_toInt (x := a)
  have c1 := BitVec.toInt_lt (x := c); have c2 := BitVec.le_toInt (x := c)
  have b : (a.toInt * c.toInt).natAbs ≤ 2 ^ 63 * 2 ^ 63 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
  rw [if_pos (Or.inr ?_), p]
  rw [pat_eq ht, val_signed ht g, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem exact128_good (o : Edge.Op) {t : Ty} (ht : t.bits = 128) (ho : o = .add ∨ o = .mul) (x y : V) :
    Good F σ (exact128 o t x y) (Evals Γ σ s o t x y) := by
  unfold exact128
  refine .cond' (fun g => .check' fun c => (wide_pair x).bind' fun ⟨a, b⟩ => (wide_pair y).bind' fun ⟨c', d⟩ => ?_) fun g => .check' fun c => ?_
  · refine (op_good _ _ _ _).bind' fun _ => (same_good _ _).bind' fun _ => .check' fun z1 =>
      (op_good _ _ _ _).bind' fun _ => (same_good _ _).bind' fun _ => .check' fun z2 =>
      (op_good _ _ _ _).bind' fun p => (op_good _ _ _ _).bind' fun q => .pure' fun e2 e1 s2 r2 s1 r1 hy hx X Y k1 k2 => ?_
    obtain rfl := eq_of_beq c
    have x1 : C.pair (den σ a) (den σ b) = (den σ a).signExtend 128 := by rw [s1 z1, r1]; exact (C.sext_ok _).symm
    have y1 : C.pair (den σ c') (den σ d) = (den σ c').signExtend 128 := by rw [s2 z2, r2]; exact (C.sext_ok _).symm
    refine ⟨_, _, _, hx _ _ _ k1, hy _ _ _ k2, by rw [x1, y1]; exact smul_fits ht g _ _, ?_⟩
    have := mkD_is (Γ := Γ) (σ := σ) (s := s) p q
    rw [e1, e2] at this
    exact (congrArg (fun x : C.U128 => V.Is Γ σ s _ (.int x.toNat)) (C.smulw_ok ..)).mpr this
  · refine (bin128'_good (Γ := Γ) (s := s) o (t := { t with wraps := true }) ht x y).bind' fun r => .pure' fun h X Y k1 k2 => ?_
    obtain ⟨a, b, n, rfl, rfl, e, k⟩ := h X Y k1 k2
    rw [Nat.blt_eq] at c
    rcases ho with rfl | rfl
    · have c : upTo x + upTo y < 2 ^ 128 := c
      have := upTo_is k1 (by omega); have := upTo_is k2 (by omega)
      rw [Op.add_wrap (t := { t with wraps := true }) g rfl, show Ty.bits { t with wraps := true } = 128 from ht, Nat.mod_eq_of_lt (by omega)] at e
      cases e
      exact ⟨a, b, _, rfl, rfl, Op.add_lt g (by rw [ht]; omega), within128_is k (by show _ ≤ upTo x + upTo y; omega)⟩
    · have c : upTo x * upTo y < 2 ^ 128 := c
      have l : a * b ≤ upTo x * upTo y := by
        rcases Nat.eq_zero_or_pos (upTo x) with z | z
        · have := upTo_is k1 (by omega); rw [show a = 0 by omega]; simp
        rcases Nat.eq_zero_or_pos (upTo y) with z' | z'
        · have := upTo_is k2 (by omega); rw [show b = 0 by omega]; simp
        exact Nat.mul_le_mul (upTo_is k1 (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ z') c))
          (upTo_is k2 (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ z) c))
      rw [Op.mul_wrap (t := { t with wraps := true }) g rfl, show Ty.bits { t with wraps := true } = 128 from ht, Nat.mod_eq_of_lt (by omega)] at e
      cases e
      exact ⟨a, b, _, rfl, rfl, Op.mul_lt g (by rw [ht]; omega), within128_is k l⟩

theorem bin128_good (o : Edge.Op) {t : Ty} (ht : t.bits = 128) (x y : V) : Good F σ (bin128 o t x y) (Evals Γ σ s o t x y) := by
  unfold bin128
  refine .cond' (fun c => exact128_good o ht (by simp at c; exact c.2) x y) fun _ => ?_
  split
  · refine .cond' (fun c => .pure' fun X Y ⟨n, i, e, h, k⟩ e2 => ?_) fun _ => bounded128_good o ht _ _
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true, Nat.beq_eq] at c
    obtain ⟨⟨rfl, g⟩, rfl⟩ := c
    have := h.1 ▸ (den σ _).isLt
    have := k.1 ▸ (den σ _).isLt
    refine ⟨_, _, i, e, e2, ?_, ofNum_is k⟩
    rw [Op.shr_unsigned g (by omega) (by rw [ht]; omega), Nat.shiftRight_eq_div_pow]
    congr 1; omega
  · exact bounded128_good o ht _ _

end NistP.Edge.Sym
