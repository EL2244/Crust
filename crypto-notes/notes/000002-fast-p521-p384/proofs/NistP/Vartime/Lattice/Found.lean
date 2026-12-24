import NistP.Vartime.Lattice.Ops
import NistP.Vartime.LatticeSpec
import NistP.Cert.Shell.HalfMath
/-! # The shorter vector as a proposal -/
namespace NistP.Vartime.Lattice
open Isa NistP.Shell

theorem Large.quotient {n e l : ℕ} (h : Large n e l) : LargeQuotient n e l (2 ^ 27) := by
  obtain ⟨v, r, v0, r0, k, c⟩ := h
  lift v to ℕ using v0.le
  lift r to ℕ using le_trans (by positivity) r0
  refine ⟨v, r, by exact_mod_cast v0, by exact_mod_cast r0, by rw [mul_assoc]; exact_mod_cast k, ?_⟩
  rw [← Int.natCast_modEq_iff, ← Int.natCast_modEq_iff]
  exact_mod_cast c

theorem Result.found {C : Curve} {l e B : ℕ} {t : ℤ} (hl : 3 ≤ l) (h : Result C.n e l B t) :
    ∃ p : Hint, p.Found C l e ∧ B = p.u ∧ t = p.sign * p.v := by
  have et : t = Hint.sign ⟨B, t.natAbs, decide (t < 0)⟩ * t.natAbs := by
    simp only [Hint.sign, decide_eq_true_eq]; split <;> omega
  have v := h.v
  have uv := h.uv
  have odd := h.odd
  rw [← Int.natCast_natAbs] at v uv odd
  have p : (2 : ℤ) ^ 3 ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hl
  have vn : (t.natAbs : ℤ) < C.n := by nlinarith [Int.natCast_nonneg t.natAbs]
  have co : B.Coprime t.natAbs := by
    obtain ⟨A, s, d⟩ := h.det
    have dv : ((B.gcd t.natAbs : ℕ) : ℤ) ∣ C.n := by
      rw [← d, dvd_abs]
      exact dvd_sub ((Int.natCast_dvd.2 (Nat.gcd_dvd_right ..)).mul_right _) ((Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left ..)).mul_left _)
    refine ((Nat.dvd_prime C.n_prime).1 (Int.natCast_dvd_natCast.1 dv)).resolve_right fun c => ?_
    have := Nat.le_of_dvd (Int.natAbs_pos.2 h.t0) (Nat.gcd_dvd_right B t.natAbs)
    omega
  refine ⟨⟨B, t.natAbs, decide (t < 0)⟩, ⟨⟨Int.natAbs_pos.2 h.t0, by exact_mod_cast vn, by exact_mod_cast h.Bn, ?_⟩, by exact_mod_cast v,
    by exact_mod_cast uv, by exact_mod_cast odd, fun k => by exact_mod_cast h.u.resolve_left fun c => k c.quotient,
    by exact_mod_cast h.cut, co⟩, rfl, et⟩
  have c : ((t * e : ℤ) : C.S) = ((B : ℤ) : C.S) := (ZMod.intCast_eq_intCast_iff ..).2 h.cong
  have t0 := h.t0
  simp only [Hint.sign]
  rcases Int.natAbs_eq t with e1 | e1
  · have : ¬ t < 0 := by omega
    rw [e1] at c
    generalize t.natAbs = m at c ⊢
    simp only [this, decide_false, Bool.false_eq_true, ite_false, one_mul]
    push_cast at c ⊢
    exact c
  · have : t < 0 := by omega
    rw [e1] at c
    generalize t.natAbs = m at c ⊢
    simp only [this, decide_true, ite_true]
    push_cast at c ⊢
    linear_combination -c

theorem Reduces.rel {C : Curve} {l w h : ℕ} {x y : List W} (hl : 3 ≤ l) (r : Reduces C.n l w h x y) : LatticeRel C l w h x y := fun a b c d => by
  obtain ⟨t, e, k⟩ := r a b c d
  obtain ⟨p, f, u, rfl⟩ := k.found hl
  refine ⟨p, f, u, ?_⟩
  have := wv_lt (sub y (2 * w + h) h)
  rw [length_sub] at this
  rw [← e, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast this)]

theorem target_of' {C : Curve} {u v w t e : ℕ} {minus : Bool} (g : Hint.Good ⟨u, v, minus⟩ (e : C.S)) (ht : (t : C.S) = v * e + w) (tn : t < C.n)
    (hw : w = if minus then u else 0) : t = if minus then 0 else u := by
  obtain ⟨-, -, un, ge⟩ := g
  simp only [Hint.sign] at ge
  have inj {a b : ℕ} (ha : a < C.n) (hb : b < C.n) (e : (a : C.S) = b) : a = b := by
    have := congrArg ZMod.val e
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
  cases minus <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw ge ⊢ <;> subst hw <;> push_cast at ge ht
  · exact inj tn un (by rw [ht, ge, one_mul, add_zero])
  · exact inj tn (lt_of_le_of_lt (Nat.zero_le _) un) (by rw [ht, ge, Nat.cast_zero]; ring)

theorem target_of {C : Curve} {p : Hint} {w t e : ℕ} (g : p.Good (e : C.S)) (ht : (t : C.S) = p.v * e + w) (tn : t < C.n)
    (hw : w = if p.minus then p.u else 0) : t = if p.minus then 0 else p.u := by
  obtain ⟨u, v, minus⟩ := p
  exact target_of' g ht tn hw

theorem wv_seg_inj (σ : ℕ → W) : ∀ {k o o' : ℕ}, wv (seg σ o k) = wv (seg σ o' k) → ∀ i < k, σ (o + i) = σ (o' + i)
  | 0, _, _, _, i, h => absurd h (Nat.not_lt_zero i)
  | k + 1, o, o', e, i, h => by
    simp only [seg, wv, val] at e
    have a := (σ o).isLt
    have b := (σ o').isLt
    have e1 : (σ o).toNat = (σ o').toNat := by omega
    have l1 := wv_lt (seg σ (o + 1) k)
    have l2 := wv_lt (seg σ (o' + 1) k)
    simp only [wv] at l1 l2
    have e2 : val 64 (seg σ (o + 1) k) = val 64 (seg σ (o' + 1) k) := by omega
    rcases i with _ | i
    · exact BitVec.eq_of_toNat_eq e1
    · have := wv_seg_inj σ e2 i (by omega)
      rwa [show o + 1 + i = o + (i + 1) by omega, show o' + 1 + i = o' + (i + 1) by omega] at this

theorem wv_seg_zero (σ : ℕ → W) : ∀ {k o : ℕ}, wv (seg σ o k) = 0 → ∀ i < k, σ (o + i) = 0
  | 0, _, _, i, h => absurd h (Nat.not_lt_zero i)
  | k + 1, o, e, i, h => by
    simp only [seg, wv, val] at e
    rcases i with _ | i
    · exact BitVec.eq_of_toNat_eq (by simp; omega)
    · have := wv_seg_zero σ (k := k) (o := o + 1) (show val 64 _ = 0 by omega) i (by omega)
      rwa [show o + 1 + i = o + (i + 1) by omega] at this

theorem rows_of {C : Curve} {c : SlotParams} {h : ℕ} {y : List W} {signs mw : W} {p : Hint} {s e T : ℕ} (hm : mw = mask p.minus)
    (sg : Sel (mw.toNat ≠ 0) signs.toNat 2 3) (r0 : wv (sub y 0 (c.W + 2)) = p.u) (r1 : wv (sub y c.stride (c.W + 2)) + 1 = p.v)
    (r23 : wv (sub y (2 * c.stride) (c.W + 2)) + 2 ^ h * wv (sub y (3 * c.stride) (c.W + 2)) = T) (r2 : wv (sub y (2 * c.stride) (c.W + 2)) < 2 ^ h)
    (tv : ((p.v : C.S) * s).val = T) (A R : C.Point) : HalfRows c h y signs (plainSetup p s e A R) := by
  unfold HalfRows plainSetup
  simp only [tv, Hint.sign]
  have e2 : signs.toNat = if p.minus then 2 else 3 := by
    cases k : p.minus <;> rw [k] at hm <;> subst hm
    · exact sg.2 (by decide)
    · exact sg.1 (by decide)
  rw [signOf_eq e2, signOf_eq e2]
  have m2 : T % 2 ^ h = wv (sub y (2 * c.stride) (c.W + 2)) := by rw [← r23, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r2]
  have b1 : Nat.testBit 3 1 = true := by decide
  have b2 : Nat.testBit 2 1 = true := by decide
  have b3 : Nat.testBit 3 0 = true := by decide
  have b4 : Nat.testBit 2 0 = false := by decide
  refine ⟨?_, ?_, by rw [e2]; split <;> decide, m2.symm, ?_⟩
  · cases p.minus <;> simp [r0, b3, b4]
  · cases p.minus <;> simp only [b1, b2, Bool.false_eq_true, ite_true, ite_false] <;> push_cast <;> omega
  · have : T / 2 ^ h = wv (sub y (3 * c.stride) (c.W + 2)) := by
      rw [← r23, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt r2, zero_add]
    exact this.symm

theorem shl_lit' {r a c : W} {k : ℕ} (e : r = Op.eval .shl a (BitVec.ofNat 64 k) c) (h : k < 64 := by decide) : r = a <<< k := by
  subst e; simp only [Op.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]; rw [ite_eq_left h]

theorem piece_nat {r a b c d e : W} (h1 : c = Op.eval .shr a 4#64 0) (h2 : d = Op.eval .shl b 60#64 0) (h3 : r = Op.eval .or c d e) :
    r.toNat = a.toNat / 16 + b.toNat % 16 * 2 ^ 60 := by
  have e1 : c = a >>> 4 := shr_lit h1
  have e2 : d = b <<< 60 := shl_lit' h2
  subst h3 e1 e2
  have ha := a.isLt; have hb := b.isLt
  simp only [Op.eval, BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have lt : a.toNat / 2 ^ 4 < 2 ^ 60 := Nat.div_lt_of_lt_mul (by omega)
  rw [show b.toNat * 2 ^ 60 % 2 ^ 64 = 2 ^ 60 * (b.toNat % 16) by omega, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt lt]
  omega

theorem low4_nat {r a : W} (h : r = Op.eval .and a 15#64 0) : r.toNat = a.toNat % 16 := by
  subst h; simp only [Op.eval, BitVec.toNat_and, BitVec.toNat_ofNat]; exact Nat.and_two_pow_sub_one_eq_mod _ 4

theorem high4_nat {r a : W} (h : r = Op.eval .shr a 4#64 0) : r.toNat = a.toNat / 16 := by
  rw [shr_lit h, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem neg_mod {v M : ℤ} (h0 : 0 < v) (h1 : v < M) : (-v) % M = M - v := by
  rw [show -v = (M - v) + (-1) * M by ring, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]

theorem pos_mod {v M : ℤ} (h0 : 0 ≤ v) (h1 : v < M) : v % M = v := Int.emod_eq_of_lt h0 h1

theorem sbb_fact {r k a b c d : W} (h1 : r = Op.eval .sbb a b c) (h2 : k = Op.eval (.borrow 64) a b d) (e' : d = c) :
    r.toNat + b.toNat + c.toNat % 2 = a.toNat + 2 ^ 64 * k.toNat ∧ k.toNat ≤ 1 := by
  rw [e'] at h2
  subst h1 h2
  have := a.isLt; have := b.isLt
  simp only [Op.eval, W.ofBool, BitVec.toNat_sub, BitVec.toNat_and]
  have c1 : c.toNat &&& 1 = c.toNat % 2 := Nat.and_one_is_mod _
  split <;> rename_i h <;> simp at h ⊢ <;> omega

end NistP.Vartime.Lattice
