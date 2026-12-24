import NistP.Machine.Safe.ValueSound
/-! # Soundness of the abstract operations -/
namespace Isa.Safe
open Isa.Core X86 Sym

variable {cx : Cx} {γ : Nat → W} {n : Nat} {N : Names}

theorem factAdd_holds {M f h r} {x y : W} (a : Fact.Holds M γ n f x) (b : Fact.Holds M γ n h y)
    (e : factAdd f h = some r) : r.Holds M γ n (x + y) := by
  unfold factAdd at e
  split at e
  · cases e
    have := a.lo; have := a.hi; have := b.lo; have := b.hi
    have s : (x + y).toNat = x.toNat + y.toNat := by rw [BitVec.toNat_add]; omega
    refine Fact.plain (by simp only; omega) (by simp only; omega) ?_ rfl rfl rfl
    rw [s]
    exact ((a.res.of_dvd (Nat.gcd_dvd_left _ _)).add (b.res.of_dvd (Nat.gcd_dvd_right _ _))).trans (Nat.mod_modEq _ _).symm
  · cases e

theorem factSub_holds {M f h r} {x y : W} (a : Fact.Holds M γ n f x) (b : Fact.Holds M γ n h y)
    (e : factSub f h = some r) : r.Holds M γ n (x - y) := by
  unfold factSub at e
  split at e
  · cases e
    rename_i hc
    have := a.lo; have := a.hi; have := b.lo; have := b.hi
    have s : (x - y).toNat + y.toNat = x.toNat := by
      have := x.isLt
      rw [BitVec.toNat_sub]; omega
    refine ⟨by simp only; omega, by simp only; omega, ?_, fun k => ?_, fun k => ?_, by simp, by simp, by simp, bits_all _⟩
    · simp only
      have z := hc.2
      generalize hg : Nat.gcd f.m h.m = g at z
      have ax : x.toNat ≡ f.r [MOD g] := a.res.of_dvd (hg ▸ Nat.gcd_dvd_left _ _)
      have ay : y.toNat ≡ h.r [MOD g] := b.res.of_dvd (hg ▸ Nat.gcd_dvd_right _ _)
      refine Nat.ModEq.trans ?_ (Nat.mod_modEq _ _).symm
      · apply Nat.ModEq.add_right_cancel' (h.r % g)
        have := Nat.mod_lt h.r z
        have e1 : f.r % g + (g - h.r % g) + h.r % g = f.r % g + g := by omega
        rw [e1]
        have l : (x - y).toNat + h.r % g ≡ x.toNat [MOD g] := by
          conv => rhs; rw [← s]
          exact Nat.ModEq.add_left _ ((Nat.mod_modEq _ _).trans ay.symm)
        refine l.trans (ax.trans ((Nat.mod_modEq _ _).symm.trans ?_))
        simp [Nat.ModEq]
    · simp only at k
      have := a.le (by split at k <;> omega)
      omega
    · simp only at k
      split at k
      · omega
      · have := a.le (by omega)
        split at k
        · omega
        · have := a.lt k; omega
  · cases e

theorem factScale_holds {M f c r} {x y : W} (a : Fact.Holds M γ n f x) (e : factScale f c = some r)
    (hy : y.toNat = x.toNat * c % 2 ^ 64) : r.Holds M γ n y := by
  unfold factScale at e
  split at e
  · cases e
    rename_i k
    have h1 := Nat.mul_le_mul_right c a.lo
    have h2 := Nat.mul_le_mul_right c a.hi
    have s : y.toNat = x.toNat * c := by rw [hy]; omega
    exact Fact.plain (by simp only; omega) (by simp only; omega) (by rw [s]; exact a.res.mul_right' c) rfl rfl rfl
  · cases e

theorem factJoin_left {M f h} {x : W} (a : Fact.Holds M γ n f x) : (factJoin f h).Holds M γ n x := by
  have := a.lo; have := a.hi
  refine ⟨by simp only [factJoin]; omega, by simp only [factJoin]; omega, ?_, fun k => a.le ?_, fun k => a.lt ?_,
    by simp [factJoin], by simp [factJoin], by simp [factJoin],
    bits_of fun i t => by simp [factJoin, bit_of a.bits t]⟩
  · exact (a.res.of_dvd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))).trans (Nat.mod_modEq _ _).symm
  · simp only [factJoin] at k; omega
  · simp only [factJoin] at k; omega

theorem factJoin_right {M f h} {x : W} (a : Fact.Holds M γ n h x) : (factJoin f h).Holds M γ n x := by
  have := a.lo; have := a.hi
  refine ⟨by simp only [factJoin]; omega, by simp only [factJoin]; omega, ?_, fun k => a.le ?_, fun k => a.lt ?_,
    by simp [factJoin], by simp [factJoin], by simp [factJoin],
    bits_of fun i t => by simp [factJoin, bit_of a.bits t]⟩
  · refine (a.res.of_dvd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))).trans
      (Nat.ModEq.trans ?_ (Nat.mod_modEq _ _).symm)
    have d := Nat.gcd_dvd_right (Nat.gcd f.m h.m) (max f.r h.r - min f.r h.r)
    rcases Nat.le_total f.r h.r with l | l
    · rw [Nat.max_eq_right l, Nat.min_eq_left l] at d ⊢
      exact ((Nat.modEq_iff_dvd' l).2 d).symm
    · rw [Nat.max_eq_left l, Nat.min_eq_right l] at d ⊢
      exact (Nat.modEq_iff_dvd' l).2 d
  · simp only [factJoin] at k; omega
  · simp only [factJoin] at k; omega

theorem res_orAny (h : N.Ok cx γ) {r : Option Fact} {x : W} (k : ∀ f, r = some f → f.Holds cx.M γ N.next x) :
    Res cx γ N (orAny N r) x := by
  cases r with
  | none => exact res_any h x
  | some f => exact res_range h (k f rfl)

theorem holds_default {M} (x : W) : Fact.Holds M γ n {} x :=
  Fact.plain (Nat.zero_le _) (by have := x.isLt; simp only; omega) Nat.modEq_one rfl rfl rfl

theorem subOff_sound (h : N.Ok cx γ) {a b : Off} (i : a.In N.next) (j : b.In N.next) :
    Res cx γ N (subOff N a b) (a.val γ - b.val γ) := by
  unfold subOff
  split
  · exact Res.same h ⟨trivial, rfl⟩
  · split
    · rename_i e; subst e; exact Res.same h ⟨trivial, by simp [Off.val]⟩
    have f : Fact.Holds cx.M γ N.next ((factSub (N.fact a) (N.fact b)).getD {}) (a.val γ - b.val γ) := by
      cases e : factSub (N.fact a) (N.fact b) with
      | none => exact holds_default _
      | some r => exact factSub_holds (h.fact a) (h.fact b) e
    refine res_fresh h ⟨f.lo, f.hi, f.res, f.le, f.lt, fun x y e => ?_, fun x y e _ => by cases e; rfl, fun x c e => ?_, f.bits⟩
    · cases e
      exact ⟨i, j, BitVec.sub_eq_iff_eq_add.trans (by simp)⟩
    · cases b with
      | k d => cases e; exact ⟨i, by simp [Off.val, BitVec.sub_add_cancel]⟩
      | g d => cases e

theorem addOff_sound (h : N.Ok cx γ) {a b : Off} (i : a.In N.next) (j : b.In N.next) :
    Res cx γ N (addOff N a b) (a.val γ + b.val γ) := by
  unfold addOff
  split
  · exact Res.same h ⟨trivial, rfl⟩
  · rename_i y _
    split
    · rename_i e; subst e; exact Res.same h ⟨i, by simp [Off.val]⟩
    · split
      · have := subOff_sound h i (b := .k (-y)) trivial
        simpa [Off.val, BitVec.sub_eq_add_neg] using this
      · exact res_orAny h fun f e => factAdd_holds (h.fact a) (h.fact (.k y)) e
  · rename_i x _
    split
    · have := subOff_sound h j (b := .k (-x)) trivial
      rw [BitVec.add_comm]
      simpa [Off.val, BitVec.sub_eq_add_neg] using this
    · exact res_orAny h fun f e => factAdd_holds (h.fact _) (h.fact _) e
  · exact res_orAny h fun f e => factAdd_holds (h.fact a) (h.fact b) e

theorem res_toPtr {r : AV × Names} {x : W} (b : Nat) (h : Res cx γ N r x) : Res cx γ N (toPtr b r) (cx.β b + x) := by
  obtain ⟨γ', e, o, i⟩ := h
  obtain ⟨v, N'⟩ := r
  cases v <;> first | exact ⟨γ', e, o, trivial⟩ | exact ⟨γ', e, o, i.1, by rw [i.2]⟩

theorem ext_toNat (x : W) (lo len : Nat) : (W.ext x lo len).toNat = (x.toNat >>> lo) % 2 ^ len := by
  have : x.toNat >>> lo ≤ x.toNat := Nat.shiftRight_le _ _
  have := Nat.mod_le (x.toNat >>> lo) (2 ^ len)
  have := x.isLt
  simp only [W.ext, BitVec.toNat_ofNat]; omega

theorem shiftRight_mono {a b : Nat} (h : a ≤ b) (k : Nat) : a >>> k ≤ b >>> k := by
  simp only [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right h

theorem extOff_sound (h : N.Ok cx γ) {a : Off} (i : a.In N.next) (lo len : Nat) :
    Res cx γ N (extOff N a lo len) (W.ext (a.val γ) lo len) := by
  have f := h.fact a
  have := f.hi
  simp only [extOff]
  split
  · rename_i k
    refine Res.same h ⟨i, BitVec.eq_of_toNat_eq ?_⟩
    rw [ext_toNat, k.1, Nat.shiftRight_zero, Nat.mod_eq_of_lt (by omega)]
  · have bt : (W.ext (a.val γ) lo len).toNat ||| (N.fact a).bits >>> lo % 2 ^ len = (N.fact a).bits >>> lo % 2 ^ len :=
      bits_of fun j t => by
        rw [ext_toNat] at t
        simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true] at t ⊢
        exact ⟨t.1, bit_of f.bits t.2⟩
    refine res_fresh h ⟨Nat.zero_le _, ?_, Nat.modEq_one, by simp, by simp, fun x y e => ?_, by simp, by simp, bt⟩
    · have h1 := shiftRight_mono f.hi lo
      have h2 := Nat.mod_le ((a.val γ).toNat >>> lo) (2 ^ len)
      have h3 := le_of_bits bt
      rw [ext_toNat] at h3 ⊢; simp only; omega
    · simp only at e
      split at e
      · rename_i x' y' z
        split at e
        · cases e
          rename_i k
          obtain ⟨i1, i2, _⟩ := f.zeq x y z
          obtain ⟨rfl, k1, k2, k3, k4⟩ := k
          have d := f.full x y z k1
          have hx := (h.fact x).hi
          have hy := (h.fact y).hi
          refine ⟨i1, i2, fun t => ?_, fun t => by rw [d, t]; simp [W.ext]⟩
          have t := congrArg BitVec.toNat t
          rw [ext_toNat, d, Nat.shiftRight_zero, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 k4)] at t
          apply BitVec.eq_of_toNat_eq
          have q : 2 ^ 64 - (y.val γ).toNat + (x.val γ).toNat + (y.val γ).toNat ≡ 0 + (y.val γ).toNat [MOD 2 ^ len] :=
            Nat.ModEq.add_right _ t
          have := (y.val γ).isLt
          rw [show 2 ^ 64 - (y.val γ).toNat + (x.val γ).toNat + (y.val γ).toNat = 2 ^ 64 + (x.val γ).toNat by omega] at q
          have q2 : 2 ^ 64 + (x.val γ).toNat ≡ 0 + (x.val γ).toNat [MOD 2 ^ len] :=
            Nat.ModEq.add_right _ ((Nat.modEq_zero_iff_dvd).2 (Nat.pow_dvd_pow 2 k4))
          simp only [Nat.zero_add] at q q2
          exact Nat.ModEq.eq_of_lt_of_lt (q2.symm.trans q) (by omega) (by omega)
        · cases e
      · cases e

def place (β : Nat → W) : Option Nat → W → W
  | some b, y => β b + y
  | none, y => y

theorem under_none (h : N.Ok cx γ) {c : Cond} (i : c.In N.next) {v : AV} (e : under N c v = none) : ¬ c.Holds γ := fun t => by
  obtain ⟨N', a, _⟩ := assume_keeps h i t
  simp [under, a] at e

theorem under_some (h : N.Ok cx γ) {c : Cond} (i : c.In N.next) (t : c.Holds γ) {v : AV} {x : W} (hv : v.Is cx γ N.next x)
    {b f} (e : under N c v = some (some (b, f))) :
    ∃ y, f.Holds cx.M γ N.next y ∧ x = place cx.β b y := by
  obtain ⟨N', a, o, k⟩ := assume_keeps h i t
  simp only [under, a, Option.map_some, Option.some.injEq] at e
  cases v <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at e
  · obtain ⟨rfl, rfl⟩ := e; exact ⟨_, k ▸ o.fact _, hv.2⟩
  · obtain ⟨rfl, rfl⟩ := e; exact ⟨_, k ▸ o.fact _, hv.2⟩

theorem muxA_sound (h : N.Ok cx γ) {c : Cond} (i : c.In N.next) {a b : AV} {x y z : W}
    (ha : a.Is cx γ N.next x) (hb : b.Is cx γ N.next y) (h1 : c.Holds γ → z = x) (h2 : ¬ c.Holds γ → z = y) :
    Res cx γ N (muxA N c a b) z := by
  unfold muxA
  split
  · rename_i e; rw [h2 (under_none h i e)]; exact Res.same h hb
  · rename_i e _
    have := under_none h (Cond.not_in i) e
    rw [Cond.not_holds, Classical.not_not] at this
    rw [h1 this]; exact Res.same h ha
  · rename_i p f p' f' e1 e2
    split
    · rename_i e; subst e
      have : ∃ w, (factJoin f f').Holds cx.M γ N.next w ∧ z = place cx.β p w := by
        by_cases t : c.Holds γ
        · obtain ⟨w, k, r⟩ := under_some h i t ha e1
          exact ⟨w, factJoin_left k, (h1 t).trans r⟩
        · obtain ⟨w, k, r⟩ := under_some h (Cond.not_in i) (Cond.not_holds.2 t) hb e2
          exact ⟨w, factJoin_right k, (h2 t).trans r⟩
      obtain ⟨w, k, r⟩ := this
      cases p with
      | none => rw [r]; exact res_range h k
      | some p => rw [r]; exact res_toPtr p (res_range h k)
    · exact res_top h _
  · exact res_top h _

theorem le_ones (a : Nat) : a < 2 ^ (a.log2 + 1) := Nat.lt_log2_self

theorem popAux_le : ∀ n x, popAux n x ≤ n
  | 0, _ => Nat.le_refl _
  | n + 1, x => by have := popAux_le n (x / 2); simp only [popAux]; omega

theorem tzAux_le : ∀ n x, tzAux n x ≤ n
  | 0, _ => Nat.le_refl _
  | n + 1, x => by have := tzAux_le n (x / 2); simp only [tzAux]; split <;> omega

theorem ofNat_le (k : Nat) : (BitVec.ofNat 64 k).toNat ≤ k := by rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _

theorem is_cond {c : Cond} (i : c.In n) {b : Bool} (h : b = true ↔ c.Holds γ) : AV.Is cx γ n (.cond c) (W.ofBool b) :=
  ⟨i, fun t => by rw [h.2 t]; rfl, fun t => by
    have : b = false := by cases b; rfl; exact absurd (h.1 rfl) t
    rw [this]; rfl⟩

theorem below_val {rs : List Region} (nw : ∀ r ∈ rs, (cx.β r.base).toNat + r.hi ≤ 2 ^ 64) {b hi : Nat} {x : W}
    (h : below rs b hi = true) (l : x.toNat ≤ hi) : (cx.β b + x).toNat = (cx.β b).toNat + x.toNat := by
  obtain ⟨r, hr, k⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at k
  have := nw r hr
  rw [k.1] at this
  rw [BitVec.toNat_add]; omega

theorem orxor_le {x y z : W} {a b : Nat} (hx : x.toNat ≤ a) (hy : y.toNat ≤ b)
    (hz : ∀ k, x.toNat < 2 ^ k → y.toNat < 2 ^ k → z.toNat < 2 ^ k) : z.toNat ≤ min (ones (max a b)) (2 ^ 64 - 1) := by
  have := le_ones (max a b)
  have := hz ((max a b).log2 + 1) (by omega) (by omega)
  have := z.isLt
  simp only [ones]; omega

theorem ext_le (x : W) (lo len : Nat) : (W.ext x lo len).toNat ≤ min (2 ^ len - 1) (2 ^ 64 - 1) := by
  have := (W.ext x lo len).isLt
  have := Nat.mod_lt (x.toNat >>> lo) (Nat.two_pow_pos len)
  rw [ext_toNat] at *; omega

theorem sext_small {x : W} {a w : Nat} (h : x.toNat ≤ a) (k : 2 * a < 2 ^ w) : BitVec.ofInt 64 (W.sval x w) = x := by
  have l : x.toNat % 2 ^ w = x.toNat := Nat.mod_eq_of_lt (by omega)
  simp only [W.sval, l]
  rw [ite_eq_left (by omega)]; simp

theorem shl_sound (h : N.Ok cx γ) (a : Off) (c : Nat) :
    Res cx γ N (N.range { (factScale (N.fact a) (2 ^ c)).getD {} with bits := ((N.fact a).bits <<< c) % 2 ^ 64 }) (a.val γ <<< c) := by
  have f : Fact.Holds cx.M γ N.next ((factScale (N.fact a) (2 ^ c)).getD {}) (a.val γ <<< c) := by
    cases e : factScale (N.fact a) (2 ^ c) with
    | none => exact holds_default _
    | some r => exact factScale_holds (h.fact a) e (by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq])
  refine res_range h ⟨f.lo, f.hi, f.res, f.le, f.lt, f.zeq, f.full, f.plus, bits_of fun j t => ?_⟩
  simp only [BitVec.toNat_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Bool.and_eq_true] at t ⊢
  exact ⟨t.1, t.2.1, bit_of (h.fact a).bits t.2.2⟩

theorem mul52lo_small {x c z : W} {a : Nat} (h : x.toNat ≤ a) (k : a * c.toNat < 2 ^ 52) (l : c.toNat < 2 ^ 52) :
    (Op.mul52lo.eval x c z).toNat = x.toNat * c.toNat % 2 ^ 64 := by
  have p := Nat.mul_le_mul_right c.toNat h
  simp only [Op.eval, BitVec.toNat_ofNat]
  rcases Nat.eq_zero_or_pos c.toNat with e | e
  · simp [e]
  · have : x.toNat ≤ x.toNat * c.toNat := Nat.le_mul_of_pos_right _ e
    rw [Nat.mod_eq_of_lt l, Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt (a := x.toNat * c.toNat) (by omega)]

theorem tern_bits {imm : Nat} (k : imm &&& 0x55 = 0) (x y z : W) : ((Op.tern imm).eval x y z).toNat ||| z.toNat = z.toNat := by
  have b : ∀ i, (0x55 : Nat).testBit i = true → imm.testBit i = false := fun i t => by
    have := congrArg (·.testBit i) k
    simpa [Nat.testBit_and, t] using this
  refine bits_of fun j t => ?_
  change BitVec.getLsbD _ j = true at t ⊢
  simp only [Op.eval, ternBit, b 0 (by decide), b 2 (by decide), b 4 (by decide), b 6 (by decide)] at t
  cases e : z.getLsbD j
  · revert t
    cases imm.testBit 1 <;> cases imm.testBit 3 <;> cases imm.testBit 5 <;> cases imm.testBit 7 <;> simp [e]
  · rfl

/-- An abstract value other than `top` describes one word. -/
theorem AV.Is.unique {v : AV} {x y : W} (t : ¬ v.loose = true) (a : v.Is cx γ n x) (b : v.Is cx γ n y) : x = y := by
  cases v with
  | top => exact absurd rfl t
  | w o => exact a.2.trans b.2.symm
  | p _ o => exact a.2.trans b.2.symm
  | code i => exact Eq.trans a (Eq.symm b)
  | cond c => by_cases k : c.Holds γ
              · exact (a.2.1 k).trans (b.2.1 k).symm
              · exact (a.2.2 k).trans (b.2.2 k).symm
  | q => exact absurd rfl t
  | pair _ _ =>
    have h1 := congrArg BitVec.toNat (a.2.1.trans b.2.1.symm)
    have h2 := congrArg BitVec.toNat (a.2.2.trans b.2.2.symm)
    have := x.isLt; have := y.isLt
    simp only [ext_toNat, Nat.shiftRight_eq_div_pow] at h1 h2
    exact BitVec.eq_of_toNat_eq (by omega)

theorem opA_sound {rs : List Region} {al : Aligns} (nw : ∀ r ∈ rs, (cx.β r.base).toNat + r.hi ≤ 2 ^ 64) (ak : al.Ok cx.β)
    (h : N.Ok cx γ) {o : Op} {a b c : AV} {x y z : W}
    (ha : a.Is cx γ N.next x) (hb : b.Is cx γ N.next y) (hc : c.Is cx γ N.next z) :
    Res cx γ N (opA rs al N o a b c) (o.eval x y z) := by
  unfold opA
  split
  · rw [ha.2, hb.2]; exact addOff_sound h ha.1 hb.1
  · rw [ha.2, hb.2]; simp only [Op.eval, BitVec.add_assoc]; exact res_toPtr _ (addOff_sound h ha.1 hb.1)
  · rw [ha.2, hb.2]; simp only [Op.eval]; rw [BitVec.add_comm, BitVec.add_assoc]; exact res_toPtr _ (addOff_sound h hb.1 ha.1)
  · rw [ha.2, hb.2]; exact subOff_sound h ha.1 hb.1
  · rw [ha.2, hb.2]; simp only [Op.eval]
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; exact res_toPtr _ (addOff_sound h (b := .k _) ha.1 trivial)
  · rw [ha.2, hb.2]; simp only [Op.eval]
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg]; exact res_toPtr _ (subOff_sound h ha.1 hb.1)
  · split
    · rename_i e; subst e
      rw [ha.2, hb.2]; simp only [Op.eval]
      rw [show ∀ p q r : W, p + q - (p + r) = q - r from fun p q r => by bv_omega]
      exact subOff_sound h ha.1 hb.1
    · exact res_any h _
  · rw [ha.2, hb.2]
    exact res_orAny h fun f e => factScale_holds (h.fact _) e (by simp only [Op.eval, Off.val, BitVec.toNat_mul])
  · split
    · rename_i k
      rw [ha.2, hb.2]
      simp only [Op.eval, show ∀ c, Off.val γ (.k c) = c from fun _ => rfl, k, ite_true]
      exact shl_sound h _ _
    · exact res_any h _
  · split
    · rename_i k
      rw [ha.2, hb.2]
      refine res_range h (Fact.plain ?_ ?_ Nat.modEq_one rfl rfl rfl ?_) <;>
        simp only [Op.eval, Off.val, k, ite_true, BitVec.toNat_ushiftRight]
      · exact shiftRight_mono (h.fact _).lo _
      · exact shiftRight_mono (h.fact _).hi _
      · exact bits_of fun j t => by rw [Nat.testBit_shiftRight] at t ⊢; exact bit_of (h.fact _).bits t
    · exact res_any h _
  · split
    · rename_i e; subst e
      exact Res.same h ⟨ha.1, by rw [ha.2, hb.2]; simp [Op.eval]⟩
    · rename_i p q _
      have h1 := (h.fact p).hi; have h2 := (h.fact q).hi
      rw [← ha.2] at h1; rw [← hb.2] at h2
      have bt : (x &&& y).toNat ||| (N.fact p).bits &&& (N.fact q).bits = (N.fact p).bits &&& (N.fact q).bits :=
        bits_of fun j t => by
          rw [BitVec.toNat_and] at t
          simp only [Nat.testBit_and, Bool.and_eq_true] at t ⊢
          exact ⟨bit_of (h.fact p).bits (ha.2 ▸ t.1), bit_of (h.fact q).bits (hb.2 ▸ t.2)⟩
      refine res_bits h ?_ bt
      have := le_of_bits bt
      have := @Nat.and_le_left x.toNat y.toNat
      have := @Nat.and_le_right x.toNat y.toNat
      simp only [Op.eval, BitVec.toNat_and] at *; omega
  · refine res_bits h (Nat.and_le_right.trans (hb.2 ▸ (h.fact _).hi)) (bits_of fun j t => ?_)
    simp only [Op.eval, BitVec.toNat_and, Nat.testBit_and, Bool.and_eq_true] at t
    exact bit_of (h.fact _).bits (hb.2 ▸ t.2)
  · refine res_bits h (Nat.and_le_left.trans (ha.2 ▸ (h.fact _).hi)) (bits_of fun j t => ?_)
    simp only [Op.eval, BitVec.toNat_and, Nat.testBit_and, Bool.and_eq_true] at t
    exact bit_of (h.fact _).bits (ha.2 ▸ t.1)
  · split
    · rename_i k
      rw [ha.2, hb.2]
      exact res_orAny h fun f e => factScale_holds (h.fact _) e (mul52lo_small (h.fact _).hi k.1 k.2)
    · exact res_any h _
  · split
    · rename_i v lo len e hm
      split
      · rename_i r hr
        split
        · rename_i k
          refine Res.same h ⟨trivial, ?_⟩
          have ev := h.exact e
          subst ev
          simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hr ⊢
          rw [ha.2, hb.2]
          show _ &&& _ = _ + (_ - _)
          refine (and_high_mask hm k).trans ?_
          rw [residue_sound ak hr, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
        · exact res_any h _
      · exact res_any h _
    · exact res_any h _
  · refine res_bits h (orxor_le (ha.2 ▸ (h.fact _).hi) (hb.2 ▸ (h.fact _).hi) fun k p q => by
      simp only [Op.eval, BitVec.toNat_or]; exact Nat.or_lt_two_pow p q) (bits_of fun j t => ?_)
    simp only [Op.eval, BitVec.toNat_or, Nat.testBit_or, Bool.or_eq_true] at t ⊢
    exact t.imp (fun t => bit_of (h.fact _).bits (ha.2 ▸ t)) fun t => bit_of (h.fact _).bits (hb.2 ▸ t)
  · refine res_bits h (orxor_le (ha.2 ▸ (h.fact _).hi) (hb.2 ▸ (h.fact _).hi) fun k p q => by
      simp only [Op.eval, BitVec.toNat_xor]; exact Nat.xor_lt_two_pow p q) (bits_of fun j t => ?_)
    simp only [Op.eval, BitVec.toNat_xor, Nat.testBit_xor] at t
    rw [Nat.testBit_or, Bool.or_eq_true]
    cases e : x.toNat.testBit j
    · exact Or.inr (bit_of (h.fact _).bits (hb.2 ▸ (by simpa [e] using t)))
    · exact Or.inl (bit_of (h.fact _).bits (ha.2 ▸ e))
  · split
    · rename_i e; subst e
      rw [ha.2]; exact Res.same h (by simpa [Op.eval, Off.val] using hb)
    · exact res_any h _
  · rename_i p q j
    have hx : x = 0 ∨ x = 1 := by by_cases t : (Cond.lt p q).Holds γ; exact Or.inr (ha.2.1 t); exact Or.inl (ha.2.2 t)
    have hy : y = 0 ∨ y = 1 := by by_cases t : (Cond.z j).Holds γ; exact Or.inr (hb.2.1 t); exact Or.inl (hb.2.2 t)
    split
    · rename_i e
      obtain ⟨_, _, k⟩ := (h.fact j).zeq p q e
      refine Res.same h ⟨⟨ha.1.2, ha.1.1⟩, fun t => ?_, fun t => ?_⟩
      · by_cases u : (Cond.lt p q).Holds γ
        · rw [ha.2.1 u]; rcases hy with r | r <;> rw [r] <;> rfl
        · have : p.val γ = q.val γ := BitVec.eq_of_toNat_eq (by simp only [Cond.Holds] at t u; omega)
          rw [ha.2.2 u, hb.2.1 (k.2 this)]; rfl
      · have u : ¬ (Cond.lt p q).Holds γ := by simp only [Cond.Holds] at t ⊢; omega
        have v : ¬ (Cond.z j).Holds γ := fun v => t (by simp only [Cond.Holds]; rw [k.1 v])
        rw [ha.2.2 u, hb.2.2 v]; rfl
    · refine res_hi h ?_
      rcases hx with r | r <;> rcases hy with s | s <;> rw [r, s] <;> simp only [Op.eval] <;> decide
  · split
    · exact res_top h _
    · rw [ha.2]; exact extOff_sound h ha.1 _ _
  · split
    · rename_i k; obtain ⟨rfl, rfl⟩ := k
      show Res _ _ _ _ (W.ext x 0 32)
      rw [ha.2.1]; exact extOff_sound h ha.1.1 _ _
    · split
      · rename_i k; obtain ⟨rfl, rfl⟩ := k
        show Res _ _ _ _ (W.ext x 32 32)
        rw [ha.2.2]; exact extOff_sound h ha.1.2 _ _
      · exact res_any h _
  · split
    · rename_i k; subst k
      refine Res.same h ⟨ha.1, fun e => by rw [ha.2.1 e]; simp [Op.eval], fun e => ?_⟩
      rw [(hb.2.2 e).1.trans (ha.2.2 e).1.symm]; simpa [Op.eval] using ha.2.2 e
    · exact res_any h _
  · split
    · rename_i k
      have := k.1.trans (h.fact _).lo
      refine Res.same h (is_cond (c := .ge (.k _) _) ⟨trivial, ha.1.1⟩ ?_)
      simp only [Cond.Holds, decide_eq_true_eq, show ∀ c, Off.val γ (.k c) = c from fun _ => rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt k.2]
      exact ⟨fun z => Nat.le_of_not_lt fun d => (ha.2.2 d).2 z, fun z => ha.2.1 (by omega)⟩
    · exact res_any h _
  · split
    · rename_i k
      obtain ⟨rfl, k⟩ := k
      refine Res.same h ⟨ha.1, fun t => ?_, fun t => ?_⟩
      · rw [ha.2.1 t]
        apply BitVec.eq_of_toNat_eq
        simp only [Op.eval, ext_toNat]
        exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
      · rw [ha.2.2 t]; simp [Op.eval, W.ext]
    · exact res_any h _
  · refine res_bits h (ext_le x _ _) (bits_of fun j t => ?_)
    simp only [Op.eval, ext_toNat, Nat.testBit_mod_two_pow, Bool.and_eq_true] at t
    rw [Nat.testBit_two_pow_sub_one]; exact t.1
  · split
    · rename_i k
      refine Res.same h ⟨ha.1, ?_⟩
      rw [ha.2]
      exact sext_small (h.fact _).hi k.1
    · exact res_any h _
  · exact Res.same h (is_cond (c := .z _) ha.1 (by rw [ha.2]; simp [Cond.Holds]))
  · refine Res.same h (is_cond (Cond.not_in ha.1) ?_)
    rw [Cond.not_holds]
    exact ⟨fun e t => by rw [ha.2.1 t] at e; simp at e, fun t => by rw [ha.2.2 t]; simp⟩
  · exact Res.same h (is_cond (c := .lt _ _) ⟨ha.1, hb.1⟩ (by rw [ha.2, hb.2]; simp [Cond.Holds]))
  · split
    · rename_i w p q k0 k
      have h1 := (h.fact p).hi; have h2 := (h.fact q).hi
      refine Res.same h (is_cond (c := .lt _ _) ⟨ha.1, hb.1⟩ ?_)
      rw [ha.2, hb.2, hc.2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (a := (q.val γ).toNat) (by omega)]
      simp [Cond.Holds, Off.val, k.1]
    · exact res_top h _
  · split
    · rename_i k
      obtain ⟨rfl, rfl, rfl, k1, k2⟩ := k
      refine Res.same h (is_cond (c := .lt _ _) ⟨ha.1, hb.1⟩ ?_)
      rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt, ha.2, hb.2, hc.2, below_val nw k1 (h.fact _).hi,
        below_val nw k2 (h.fact _).hi]
      simp [Cond.Holds, Off.val]
    · exact res_top h _
  · exact res_top h _
  · exact res_top h _
  · exact res_top h _
  · exact res_top h _
  · split
    · rename_i k e
      obtain ⟨i, t⟩ := test_spec ha e
      exact muxA_sound h i hb hc (fun u => ite_eq_right (t.1 u)) fun u => by
        have : x = 0 := Classical.byContradiction fun d => u (t.2 d)
        simp [Op.eval, this]
    · exact res_any h _
  · split
    · rename_i k
      have bt := tern_bits k x y z
      exact res_bits h ((le_of_bits bt).trans (hc.2 ▸ (h.fact _).hi)) (bits_of fun j t => bit_of (h.fact _).bits (hc.2 ▸ bit_of bt t))
    · exact res_any h _
  · exact res_hi h ((ofNat_le _).trans (tzAux_le _ _))
  · exact res_hi h ((ofNat_le _).trans (by split <;> omega))
  · exact res_hi h ((ofNat_le _).trans (popAux_le _ _))
  · exact res_any h _

theorem norm_is (h : N.Ok cx γ) {v : AV} {x : W} (i : v.Is cx γ N.next x) : (norm N v).Is cx γ N.next x := by
  unfold norm
  split
  · split
    · rename_i e
      split
      · exact ⟨trivial, by rw [i.2, ← h.exact e]; simp [Off.val]⟩
      · exact i
    · exact i
  · rename_i a e b o
    have := (h.fact a).lo
    split
    · exact ⟨i.1.2, (i.2.2 (by omega)).1⟩
    · split
      · exact ⟨trivial, i.2.1 (h.exact ‹_›)⟩
      · exact i
  · rename_i c
    split
    · rename_i e
      refine ⟨trivial, i.2.2 fun t => ?_⟩
      obtain ⟨N', a, _⟩ := assume_keeps h i.1 t
      simp [a] at e
    · split
      · rename_i e
        refine ⟨trivial, i.2.1 (Classical.byContradiction fun t => ?_)⟩
        obtain ⟨N', a, _⟩ := assume_keeps h (Cond.not_in i.1) (Cond.not_holds.2 t)
        simp [a] at e
      · exact i
  · exact i

theorem mkA_sound {rs : List Region} {al : Aligns} (nw : ∀ r ∈ rs, (cx.β r.base).toNat + r.hi ≤ 2 ^ 64) (ak : al.Ok cx.β)
    (h : N.Ok cx γ) {o : Op} {a b c : AV} {x y z : W}
    (ha : a.Is cx γ N.next x) (hb : b.Is cx γ N.next y) (hc : c.Is cx γ N.next z) :
    Res cx γ N (mkA rs al N o a b c) (o.eval x y z) := by
  have ha := norm_is h ha; have hb := norm_is h hb; have hc := norm_is h hc
  unfold mkA
  generalize norm N a = a at *; generalize norm N b = b at *; generalize norm N c = c at *
  split
  · exact Res.same h ⟨trivial, by rw [ha.2, hb.2, hc.2]; rfl⟩
  · split
    · exact opA_sound nw ak h ha hb hc
    · rename_i nt
      split
      · rename_i e f
        have k := List.find?_some f
        simp only [decide_eq_true_eq] at k
        obtain ⟨k1, k2, k3, k4⟩ := k
        exact Res.same h (k1 ▸ h.memo e (List.mem_of_find?_eq_some f) x y z (k2 ▸ ha) (k3 ▸ hb) (k4 ▸ hc))
      · obtain ⟨γ', e, ok, i⟩ := opA_sound (o := o) nw ak h ha hb hc
        simp only [not_or] at nt
        refine ⟨γ', e, ⟨ok.facts, fun m hm x' y' z' p q r => ?_, fun m hm => ?_⟩, i⟩
        · rcases List.mem_cons.1 hm with rfl | hm
          · rw [AV.Is.unique nt.2.1 p (ha.ext e), AV.Is.unique nt.2.2.1 q (hb.ext e), AV.Is.unique nt.2.2.2 r (hc.ext e)]
            exact i
          · exact ok.memo m hm x' y' z' p q r
        · rcases List.mem_cons.1 hm with rfl | hm
          · exact ⟨(ha.ext e).in_, (hb.ext e).in_, (hc.ext e).in_⟩
          · exact ok.memoIn m hm

end Isa.Safe
