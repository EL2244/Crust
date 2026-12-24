import Refine.PingoHelped.Proof.Dealt.EntriesLoops
import Refine.Glaze.Proof.Retry
/-! # Shells and limbs -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt
open Rust.Scalar Finset ControlFlow
open Refine.Pingo.En (c128 b128 mul_abs)
namespace Pr
variable {C : Prop} {G : ℕ → ℤ} {D : ℕ → Prop}

theorem limb_bits : attempt.LIMB_BITS.val = 17 := by simp [attempt.LIMB_BITS]
theorem limits_spec : attempt.LIMITS ⦃ a => ∀ (t : Fin 2), ∀ l < 16, (((a.val[t.val]!).val[l]!).val : ℤ) = limit t l ⦄ := by
  unfold attempt.LIMITS attempt.limits attempt.limits_loop
  have lb := limb_bits
  have key : ∀ (n : ℕ) (x : Std.Array (Std.Array U32 16#usize) 2#usize) (l : Usize), l.val + n = 13 →
      (∀ (t : Fin 2), ∀ j < 16, (((x.val[t.val]!).val[j]!).val : ℤ) = if j < l.val then limit t j else 2) →
      loop (fun (out1, l1) => attempt.limits_loop.body out1 l1) (x, l) ⦃ a =>
        ∀ (t : Fin 2), ∀ j < 16, (((a.val[t.val]!).val[j]!).val : ℤ) = if j < 13 then limit t j else 2 ⦄ := by
    intro n
    induction n with
    | zero =>
      intro x l hl h
      rw [Glaze.loop_turn]
      simp only [attempt.limits_loop.body, if_neg (show ¬ l < 13#usize by scalar_tac), bind_tc_ok, spec_ok]
      rwa [show l.val = 13 by omega] at h
    | succ n ih =>
      intro x l hl h
      suffices b : attempt.limits_loop.body x l ⦃ r => ∃ y l1, r = cont (y, l1) ∧ l1.val = l.val + 1 ∧
          ∀ (t : Fin 2), ∀ j < 16, (((y.val[t.val]!).val[j]!).val : ℤ) = if j < l1.val then limit t j else 2 ⦄ by
        obtain ⟨_, e, y, l1, rfl, e1, e2⟩ := spec_imp_exists b
        rw [Glaze.loop_turn]
        simp only [e, bind_tc_ok]
        exact ih y l1 (by omega) e2
      simp only [attempt.limits_loop.body, if_pos (show l < 13#usize by scalar_tac)]
      step with tails_spec as ⟨tl, htl⟩
      step with Sq.get_spec tl l (by simp; omega) as ⟨u, hu⟩
      step as ⟨v, hv, _⟩
      step as ⟨a1, b1, ha1, hb1⟩
      step as ⟨w, hw⟩
      step with Sq.upd_spec a1 l w (by simp; omega) as ⟨a2, ha2⟩
      step as ⟨a3, b3, ha3, hb3⟩
      step as ⟨z, hz, _⟩
      step with Sq.upd_spec a3 l z (by simp; omega) as ⟨a4, ha4⟩
      step as ⟨l1, hl1⟩
      refine ⟨_, l1, rfl, hl1, fun t j hj => ?_⟩
      have bt : ∀ l < 13, Scores.start l / 2 ^ 15 < 2 ^ 32 := by decide +kernel
      have vw : (w.val : ℤ) = limit 0 l.val := by
        rw [hw, UScalar.cast_val_eq, hv, hu, htl _ (by omega), Nat.shiftRight_eq_div_pow, limit, if_pos (by omega), if_pos rfl]
        rw [show UScalarTy.U32.numBits = 32 from rfl, Nat.mod_eq_of_lt (bt _ (by omega))]; push_cast; rfl
      have vz : (z.val : ℤ) = limit 1 l.val := by
        rw [hz, lb, limit, if_pos (by omega), if_neg (by decide)]; simp [U32.size, U32.numBits]
      have h0 := h 0 j hj
      have h1 := h 1 j hj
      have e1 : a1 = x.val[0]! := by rw [ha1]; simp
      have e3 : a3 = x.val[1]! := by rw [ha3, hb1]; simp
      subst hb3 hb1
      fin_cases t
      · show ((((((x.set 0#usize a2).set 1#usize a4).val[0]!).val[j]!).val : ℕ) : ℤ) = if j < l1.val then limit 0 j else 2
        rw [Sq.set_get _ _ _ _ (by simp), if_neg (by simp), Sq.set_get _ _ _ _ (by simp), if_pos (by simp), ha2, Sq.set_get _ _ _ _ (by simp; omega)]
        by_cases c : j = l.val
        · rw [if_pos c, if_pos (by omega), vw, c]
        · rw [if_neg c, e1]; exact h0.trans (by congr 1; apply propext; omega)
      · show ((((((x.set 0#usize a2).set 1#usize a4).val[1]!).val[j]!).val : ℕ) : ℤ) = if j < l1.val then limit 1 j else 2
        rw [Sq.set_get _ _ _ _ (by simp), if_pos (by simp), ha4, Sq.set_get _ _ _ _ (by simp; omega)]
        by_cases c : j = l.val
        · rw [if_pos c, if_pos (by omega), vz, c]
        · rw [if_neg c, e3]; exact h1.trans (by congr 1; apply propext; omega)
  step with key 13 (Array.repeat 2#usize (Array.repeat 16#usize 2#u32)) 0#usize (by simp) (fun t j hj => by
    rw [Sq.rep_get _ _ (by simpa using t.2), Sq.rep_get _ _ (by simpa using hj)]; simp) as ⟨x, hx⟩
  step as ⟨a1, b1, ha1, hb1⟩
  step as ⟨u, hu, _⟩
  step with Sq.upd_spec a1 13#usize u (by simp) as ⟨a2, ha2⟩
  step as ⟨a3, b3, ha3, hb3⟩
  step as ⟨v, hv, _⟩
  step with Sq.upd_spec a3 14#usize v (by simp) as ⟨a4, ha4⟩
  intro t j hj
  have e1 : a1 = x.val[1]! := by rw [ha1]; simp
  have e3 : a3 = a2 := by rw [ha3, hb1]; simp
  have vu : u.val = 2 ^ 16 := by rw [hu]; simp [U32.size, U32.numBits]
  have vv : v.val = 2 ^ 10 := by rw [hv]; simp [U32.size, U32.numBits]
  subst hb3 hb1
  have h0 := hx 0 j hj
  have h1 := hx 1 j hj
  fin_cases t
  · show ((((((x.set 1#usize a2).set 1#usize a4).val[0]!).val[j]!).val : ℕ) : ℤ) = limit 0 j
    rw [Sq.set_get _ _ _ _ (by simp), if_neg (by simp), Sq.set_get _ _ _ _ (by simp), if_neg (by simp)]
    refine h0.trans ?_
    split
    · rfl
    · rw [limit, if_neg (by omega), if_pos rfl]
  · show ((((((x.set 1#usize a2).set 1#usize a4).val[1]!).val[j]!).val : ℕ) : ℤ) = limit 1 j
    rw [Sq.set_get _ _ _ _ (by simp), if_pos (by simp), ha4, Sq.set_get _ _ _ _ (by simp), e3, ha2, Sq.set_get _ _ _ _ (by simp), e1]
    split_ifs with c1 c2
    · obtain rfl : j = 14 := by simpa using c1
      rw [vv]; rfl
    · obtain rfl : j = 13 := by simpa using c2
      rw [vu]; rfl
    · refine h1.trans ?_
      split
      · rfl
      · obtain rfl : j = 15 := by simp at c1 c2; omega
        rfl
theorem limit_mem : ∀ (t : Fin 2), ∀ l < 16, 1 ≤ limit t l ∧ limit t l ≤ 2 ^ 17 := by decide +kernel

theorem same (s l : Usize) (hs : s.val < 2 ^ 32) (hl : l.val < 16) :
    ¬ ((UScalar.hcast .I64 (s ^^^ l) ||| (⟨-(UScalar.hcast .I64 (s ^^^ l)).bv⟩ : I64)).val < 0) ↔ s.val = l.val := by
  have x16 : (s ^^^ l).val < 2 ^ 32 := by rw [UScalar.val_xor]; exact Nat.xor_lt_two_pow hs (by omega)
  have x0 : (s ^^^ l).val = 0 ↔ s.val = l.val := by rw [UScalar.val_xor, Nat.xor_eq_zero_iff]
  generalize s ^^^ l = z at x16 x0 ⊢
  have vo : (UScalar.hcast .I64 z).val = z.val := by rw [UScalar.hcast_val_eq]; exact Sq.b64 (by omega) (by omega)
  generalize UScalar.hcast .I64 z = ot at vo ⊢
  have vn : (⟨-ot.bv⟩ : I64).val = -ot.val := by
    show (-ot.bv).toInt = _
    rw [BitVec.toInt_neg]; exact Sq.b64 (by show _ ≤ -ot.val; omega) (by show -ot.val < _; omega)
  rw [Sq.or_neg, vn, vo, ← x0]; omega
theorem zero128 (x : I64) : (IScalar.hcast .U128 x).val = 0 ↔ x.val = 0 := by
  have := x.hBounds
  simp only [IScalarTy.numBits] at this
  rw [IScalar.hcast_val_eq]; show (x.val % 2 ^ 128).toNat = 0 ↔ _; omega
theorem or_zero (x y : U128) : (x ||| y).val = 0 ↔ x.val = 0 ∧ y.val = 0 := by rw [UScalar.val_or, Nat.or_eq_zero_iff]

/-- The largest limbs and the end of the shell s, or zeros. -/
def most (s k : ℕ) (i : ℕ) : ℤ := if s < k then (if i = 0 then limit 0 s - 1 else if i = 1 then limit 1 s - 1 else Scores.ends s) else 0
theorem shell_spec (out : Slice I128) (h : Ag C G out.val D) (s : Usize) (hs : s.val < 2 ^ 32) (bad : U128)
    (hG : C → ∀ l < 15, G (293 + l) = if l + 1 = s.val then 1 else 0) : relation.shell out s bad ⦃ m o bad' =>
      Ag C G o.val (fun j => D j ∨ (293 ≤ j ∧ j < 308)) ∧ (∀ i < 3, (m.val[i]!).val = most s.val 16 i) ∧ (bad'.val = 0 ↔ bad.val = 0 ∧ s.val < 16) ⦄ := by
  unfold relation.shell relation.shell_loop
  have n : pingo.params.SHELLS.val = 16 := by simp [pingo.params.SHELLS]
  have sh : relation.at.SHELL.val = 293 := by simp [relation.at.SHELL]
  have := @usize_big
  refine spec_bind (index_loop _ (fun k (y : Slice I128 × Std.Array I64 3#usize × I64) => Ag C G y.1.val (fun j => D j ∨ (293 ≤ j ∧ j + 1 < 293 + k)) ∧
    (∀ i < 3, (y.2.1.val[i]!).val = most s.val k i) ∧ y.2.2.val = if s.val < k then -1 else 0)
    (fun y : Slice I128 × Std.Array I64 3#usize × I64 => Ag C G y.1.val (fun j => D j ∨ (293 ≤ j ∧ j < 308)) ∧
      (∀ i < 3, (y.2.1.val[i]!).val = most s.val 16 i) ∧ y.2.2.val = if s.val < 16 then -1 else 0) _ _ _ (by simp)
    ⟨h.mono fun j hj => hj.resolve_right (by simp; omega), fun i hi => by rw [Sq.rep_get _ _ (by simpa using hi)]; simp [most], by simp⟩ ?_ ?_) ?_
  · rintro l it it' ⟨o, m, nd⟩ hl e ⟨h0, h1, h3⟩
    rw [n] at hl
    dsimp only at h0 h1 h3
    simp only [relation.shell_loop.body, e, bind_tc_ok, lift, core.num.I64.wrapping_neg, uncurry_apply_pair]
    step with Sq.sign64 as ⟨i4, e4⟩
    have e5 := Sq.sign_not e4
    step as ⟨here, eh⟩
    have vh : here.val = if s.val = l.val then -1 else 0 := by
      rw [eh, e5]; congr 1; exact propext (same s l hs hl)
    have pick (y x : I64) (i : ℕ) (hy : y.val = most s.val l.val i) (hx : s.val = l.val → x.val = most s.val (l.val + 1) i) :
        (y ||| here &&& x).val = most s.val (l.val + 1) i := by
      have a := (sign_and vh x).1
      by_cases c : s.val = l.val
      · rw [(Sq.zero_or (x := y) (by rw [hy, most, if_neg (by omega)]) _).1, a, if_pos c, hx c]
      · rw [(Sq.zero_or (x := here &&& x) (by rw [a, if_neg c]) y).2, hy, most, most]; congr 1; apply propext; omega
    have cast (x : U32) : (UScalar.hcast .I64 x).val = x.val := by
      have : x.val < 2 ^ 32 := x.hBounds
      rw [UScalar.hcast_val_eq]; exact Sq.b64 (by omega) (by omega)
    step with limits_spec as ⟨a, ha⟩
    step with Sq.get_spec a 0#usize (by simp) as ⟨a0, e0⟩
    step with Sq.get_spec a0 l (by simpa using hl) as ⟨t0, f0⟩
    have v0 : (UScalar.hcast .I64 t0).val = limit 0 l.val := by rw [cast, f0, e0]; exact ha 0 _ hl
    have := limit_mem 0 _ hl
    step as ⟨u0, g0⟩
    step with Sq.get_spec m 0#usize (by simp) as ⟨m0, k0⟩
    step with Sq.upd_spec m 0#usize (m0 ||| here &&& u0) (by simp) as ⟨ma, ka⟩
    step with limits_spec as ⟨b, hb⟩
    step with Sq.get_spec b 1#usize (by simp) as ⟨a1, e1⟩
    step with Sq.get_spec a1 l (by simpa using hl) as ⟨t1, f1⟩
    have v1 : (UScalar.hcast .I64 t1).val = limit 1 l.val := by rw [cast, f1, e1]; exact hb 1 _ hl
    have := limit_mem 1 _ hl
    step as ⟨u1, g1⟩
    step with Sq.get_spec ma 1#usize (by simp) as ⟨m1, k1⟩
    step with Sq.upd_spec ma 1#usize (m1 ||| here &&& u1) (by simp) as ⟨mb, kb⟩
    step with Sq.get_spec pingo.params.ENDS l (by simpa using hl) as ⟨u2, g2⟩
    step with Sq.get_spec mb 2#usize (by simp) as ⟨m2, k2⟩
    step as ⟨_, back, _, hback⟩
    have p3 : (nd ||| here).val = if s.val < l.val + 1 then -1 else 0 := by
      rw [Sq.sign_or h3 vh]; congr 1; apply propext; omega
    have pm : ∀ i < 3, ((back (m2 ||| here &&& u2)).val[i]!).val = most s.val (l.val + 1) i := fun i hi => by
      rw [hback]
      show (((mb.set 2#usize _).val[i]!)).val = _
      rw [Sq.set_get _ _ _ _ (by simp), kb, Sq.set_get _ _ _ _ (by simp), ka, Sq.set_get _ _ _ _ (by simp)]
      interval_cases i
      · rw [if_neg (by simp), if_neg (by simp), if_pos (by simp)]
        exact pick _ _ 0 (k0 ▸ h1 0 (by omega)) fun c => by rw [g0, v0, most, if_pos (by omega), if_pos rfl, c]
      · rw [if_neg (by simp), if_pos (by simp)]
        refine pick _ _ 1 ?_ fun c => by rw [g1, v1, most, if_pos (by omega), if_neg (by omega), if_pos rfl, c]
        rw [k1, ka, Sq.set_get _ _ _ _ (by simp), if_neg (by simp)]; exact h1 1 (by omega)
      · rw [if_pos (by simp)]
        refine pick _ _ 2 ?_ fun c => by rw [g2, ends_val _ hl, most, if_pos (by omega), if_neg (by omega), if_neg (by omega), c]
        rw [k2, kb, Sq.set_get _ _ _ _ (by simp), if_neg (by simp), ka, Sq.set_get _ _ _ _ (by simp), if_neg (by simp)]; exact h1 2 (by omega)
    split
    · have : 0 < l.val := by scalar_tac
      step as ⟨j, hj⟩
      step as ⟨j1, hj1⟩
      step with h0.update j1 (IScalar.cast .I128 (here &&& 1#i64)) (by omega) (fun c => by
        rw [c128, (sign_and vh _).1, show j1.val = 293 + (l.val - 1) by omega, hG c _ (by omega), show l.val - 1 + 1 = l.val by omega]
        by_cases d : s.val = l.val
        · rw [if_pos d, if_pos d.symm]; rfl
        · rw [if_neg d, if_neg (Ne.symm d)]) as ⟨o1, h4⟩
      exact ⟨_, rfl, h4.mono fun j hj => by by_cases d : D j <;> simp only [d, true_or, false_or] at hj ⊢; omega, pm, p3⟩
    · have : l.val = 0 := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, h0.mono fun j hj => by by_cases d : D j <;> simp only [d, true_or, false_or] at hj ⊢; omega, pm, p3⟩
  · rintro it it' ⟨o, m, nd⟩ e ⟨h0, h1, h3⟩
    simp only [relation.shell_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [n] at h0 h1 h3
    exact (spec_ok _).2 ⟨_, rfl, h0.mono fun j hj => by by_cases d : D j <;> simp only [d, true_or, false_or] at hj ⊢; omega, h1, h3⟩
  · rintro ⟨o, m, nd⟩ ⟨h0, h1, h3⟩
    simp only [lift, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨h0, h1, ?_⟩
    rw [or_zero, zero128, Sq.sign_not h3]
    by_cases c : s.val < 16 <;> simp [c]

theorem limbs_spec (hw : Words64) (out : Slice I128) (h : Ag C G out.val D) (u sh : Std.Array U32 2#usize) (m : Std.Array I64 3#usize) (bad : U128)
    (U S : ℕ → ℕ) (M : ℕ → ℤ) (hu : ∀ t < 2, (u.val[t]!).val = U t ∧ U t < 2 ^ 17) (hs : ∀ t < 2, (sh.val[t]!).val = S t ∧ S t < 2 ^ 17)
    (hm : ∀ t < 2, (m.val[t]!).val = M t ∧ |M t| ≤ 2 ^ 17) (R : ℕ → ℤ) (hR : ∀ t, R t = ((U t : ℤ) + S t) % 2 ^ 17)
    (hG : C → ∀ t < 2, G (257 + t) = U t ∧ G (291 + t) = ((U t + S t) / 2 ^ 17 : ℕ) ∧ Fine (R t * (M t - R t)) 34 51 ∧
      ∀ i : Fin 3, Squares.scan (4 * (R t * (M t - R t)) + 1) 34 51 i = G (264 + 3 * (1 + t) + i)) :
    relation.limbs out u sh m bad ⦃ o bad' => Ag C G o.val (fun j => D j ∨ j = 257 ∨ j = 258 ∨ j = 291 ∨ j = 292 ∨ (267 ≤ j ∧ j < 273)) ∧
      (bad'.val = 0 ↔ bad.val = 0 ∧ ∀ t < 2, Fine (R t * (M t - R t)) 34 51) ⦄ := by
  unfold relation.limbs relation.limbs_loop
  have aU : relation.at.U.val = 257 := by simp [relation.at.U]
  have aW : relation.at.WRAP.val = 291 := by simp [relation.at.WRAP]
  have lb := limb_bits
  have := @usize_big
  refine index_loop _ (fun k (y : Slice I128 × U128) => Ag C G y.1.val (fun j => D j ∨ (257 ≤ j ∧ j < 257 + k) ∨ (291 ≤ j ∧ j < 291 + k) ∨
    (267 ≤ j ∧ j < 267 + 3 * k)) ∧ (y.2.val = 0 ↔ bad.val = 0 ∧ ∀ t < k, Fine (R t * (M t - R t)) 34 51)) _ _ _ _ (by simp)
    ⟨h.mono fun j hj => hj.resolve_right (by simp), by simp⟩ ?_ ?_
  · rintro t it it' ⟨o, b⟩ ht e ⟨h0, h1⟩
    have ht : t.val < 2 := by simpa using ht
    dsimp only at h0 h1
    obtain ⟨u1, u2⟩ := hu _ ht
    obtain ⟨s1, s2⟩ := hs _ ht
    obtain ⟨m1, m2⟩ := hm _ ht
    simp only [relation.limbs_loop.body, e, bind_tc_ok, lift, uncurry_apply_pair]
    step with Sq.get_spec u t (by simpa using ht) as ⟨x, hx⟩
    step with Sq.get_spec sh t (by simpa using ht) as ⟨y, hy⟩
    have vs : (UScalar.hcast .I128 (core.num.U32.wrapping_add x y)).val = (U t.val + S t.val : ℕ) := by
      have : (core.num.U32.wrapping_add x y).val = U t.val + S t.val := by
        rw [core.num.U32.wrapping_add_val_eq, hx, hy, u1, s1]; exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)
      rw [En.i128 _ (by omega), this]
    generalize UScalar.hcast .I128 (core.num.U32.wrapping_add x y) = sum at vs ⊢
    step with one128 attempt.LIMB_BITS (by omega) as ⟨p, hp⟩
    rw [lb] at hp
    step as ⟨q, hq⟩
    have vr : (sum &&& q).val = R t.val := by rw [low128 sum q (k := 17) (by omega) (by omega), vs, hR]; push_cast; rfl
    generalize sum &&& q = rank at vr ⊢
    step with Sq.get_spec u t (by simpa using ht) as ⟨x', hx'⟩
    step as ⟨j, hj⟩
    step with h0.update j (UScalar.hcast .I128 x') (by omega) (fun c => by
      rw [En.i128 _ (by rw [hx', u1]; omega), hx', u1, hj, aU, (hG c _ ht).1]) as ⟨o1, h2⟩
    step as ⟨k, hk⟩
    step as ⟨w, hw', _⟩
    step with h2.update k w (by omega) (fun c => by rw [hw', lb, shr_eq, vs, hk, aW, (hG c _ ht).2.1]; push_cast; rfl) as ⟨o2, h3⟩
    step as ⟨g, hg⟩
    step with Sq.get_spec m t (by simp; omega) as ⟨z, hz⟩
    have bR : 0 ≤ R t.val ∧ R t.val < 2 ^ 17 := by rw [hR]; omega
    rw [abs_le] at m2
    have d := sub128 (IScalar.cast .I128 z) rank (by rw [c128, hz, m1, vr, abs_lt]; omega)
    rw [c128, vr, show z.val = M t.val from hz ▸ m1] at d
    have b1 := mul_abs (show |R t.val| ≤ 2 ^ 17 by rw [abs_le]; omega) (show |M t.val - R t.val| ≤ 2 ^ 19 by rw [abs_le]; omega)
    have pr := mul128 rank (core.num.I128.wrapping_sub (IScalar.cast .I128 z) rank) (by rw [d, vr]; omega)
    rw [d, vr] at pr
    step with roots_spec hw o2 h3 g _ relation.LIMB_SCAN b (b := 34) (J := 51) (by simp [relation.LIMB_SCAN]) (by decide) (by omega) (by omega) (by omega)
      (by omega) _ (fun _ => pr) (fun c => ⟨(hG c _ ht).2.2.1, fun i => by rw [hg]; exact (hG c _ ht).2.2.2 i⟩) as ⟨o3, b3, h4, h5⟩
    refine ⟨_, rfl, h4.mono fun j hj => by by_cases d : D j <;> simp only [d, true_or, false_or] at hj ⊢; omega, ?_⟩
    rw [h5, h1, pr, Nat.forall_lt_succ_right, and_assoc]
  · rintro it it' ⟨o, b⟩ e ⟨h0, h1⟩
    simp only [relation.limbs_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h0.mono fun j hj => by by_cases d : D j <;> simp only [d, true_or, false_or] at hj ⊢; simp; omega, h1⟩

theorem carry_bit (x m : I64) (hm : m.val = 2 ^ 13) : (x &&& ~~~m).val = 0 ↔ x.val = 0 ∨ x.val = 2 ^ 13 := by
  have e : m.bv = 8192#64 := BitVec.eq_of_toInt_eq (hm.trans (by decide))
  show (x.bv &&& ~~~m.bv).toInt = 0 ↔ x.bv.toInt = 0 ∨ x.bv.toInt = 2 ^ 13
  rw [e]
  generalize x.bv = v
  constructor
  · intro h
    have z : v &&& ~~~8192#64 = 0#64 := BitVec.eq_of_toInt_eq h
    have b : ∀ i < 64, i ≠ 13 → v.getLsbD i = false := fun i hi hn => by
      have := congrArg (·.getLsbD i) z
      have k : ∀ i < 64, i ≠ 13 → (~~~8192#64).getLsbD i = true := by decide
      simp only [BitVec.getLsbD_and, k i hi hn, Bool.and_true] at this
      simpa using this
    have k0 : ∀ i < 64, i ≠ 13 → (8192#64).getLsbD i = false := by decide
    cases c : v.getLsbD 13
    · refine .inl ?_
      rw [show v = 0#64 from BitVec.eq_of_getLsbD_eq fun i hi => by
        by_cases d : i = 13
        · rw [d, c]; rfl
        · rw [b i hi d]; simp]; rfl
    · refine .inr ?_
      rw [show v = 8192#64 from BitVec.eq_of_getLsbD_eq fun i hi => by
        by_cases d : i = 13
        · rw [d, c]; rfl
        · rw [b i hi d, k0 i hi d]]; rfl
  · rintro (h | h)
    · rw [show v = 0#64 from BitVec.eq_of_toInt_eq h]; rfl
    · rw [show v = 8192#64 from BitVec.eq_of_toInt_eq (h.trans (by decide))]; rfl

end Pr
end Refine.PingoHelped.Dealt
