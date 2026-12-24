import Refine.GraupelKeygen.Proof.Rounds
import Refine.Graupel.Proof.Gate
import Refine.Graupel.Proof.Fips
import Graupel.Keygen.Checks.Proof.Digits
/-! # src/upload.rs: digits, Γ, seeds and the trial block -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
open Rust.Scalar
variable [X : graupel_keygen.Ext] {U : Outside}
omit X

theorem ints_at {ty : IScalarTy} {l : List (IScalar ty)} {n} {f : ℕ → ℤ} (h : ints l = upTo n f) :
    l.length = n ∧ ∀ i (hi : i < l.length), l[i].val = f i := by
  have hl : l.length = n := by simpa using congrArg List.length h
  refine ⟨hl, fun i hi => ?_⟩
  have := congrArg (·[i]?) h
  simpa [ints, upTo, hi, hl ▸ hi] using this
theorem ints_of {ty : IScalarTy} {l : List (IScalar ty)} {n} {f : ℕ → ℤ} (hl : l.length = n)
    (h : ∀ i (hi : i < l.length), l[i].val = f i) : ints l = upTo n f :=
  List.ext_getElem (by simp [hl]) fun i h1 _ => by simpa [ints] using h i (by simpa using h1)
theorem b64 (x : ℤ) (h0 : -2 ^ 63 ≤ x) (h1 : x < 2 ^ 63) : x.bmod (2 ^ 64) = x := Int.bmod_eq_of_le (by omega) (by omega)
theorem b128 (x : ℤ) (h0 : -2 ^ 127 ≤ x) (h1 : x < 2 ^ 127) : x.bmod (2 ^ 128) = x := Int.bmod_eq_of_le (by omega) (by omega)

theorem s128 : I128.size = 2 ^ 128 := by simp [I128.size, I128.numBits]
theorem vec_deref' {T} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp
/-- A loop that pushes one value in each turn. -/
theorem pushes {T : Type} (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (P : ℕ → T → Prop) (n : Usize) (v₀ : alloc.vec.Vec T) (h0 : v₀.val = [])
    (hs : ∀ (i : Usize) it it' v, i.val < n.val → nextOf it = .ok (some i, it') → v.val.length = i.val →
      body (it, v) ⦃ r => ∃ y v', r = .cont (it', v') ∧ v'.val = v.val ++ [y] ∧ P i.val y ⦄)
    (hd : ∀ it it' v, nextOf it = .ok (none, it') → body (it, v) ⦃ r => r = .done v ⦄) :
    loop body (⟨0#usize, n⟩, v₀) ⦃ v => v.val.length = n.val ∧ ∀ j (h : j < v.val.length), P j v.val[j] ⦄ := by
  refine index_loop body (fun k v => v.val.length = k ∧ ∀ j (h : j < v.val.length), P j v.val[j]) _ _ _ _ (by simp)
    (by simp [h0]) ?_ ?_
  · rintro i it it' v hi e ⟨h1, h2⟩
    refine spec_mono (hs i it it' v hi e h1) ?_
    rintro r ⟨y, v', rfl, e', p⟩
    refine ⟨_, rfl, by simp [e', h1], fun j h => ?_⟩
    simp only [e', List.getElem_append]
    split
    · exact h2 _ _
    · rename_i c
      have : j = i.val := by simp [e'] at h; omega
      subst this
      simpa using p
  · rintro it it' v e h
    exact spec_mono (hd it it' v e) fun _ e => ⟨v, e, h⟩

/-- Digit j of v is digit j of v + (3^K - 1)/2 in base 3, less 1. -/
theorem digit_shift : ∀ (j K : ℕ) (v h : ℤ), j < K → 2 * h + 1 = 3 ^ K → digit v j = (v + h) / 3 ^ j % 3 - 1
  | _, 0, _, _, hj, _ => by omega
  | j, K + 1, v, h, hj, e => by
    have odd : (3 : ℤ) ^ K % 2 = 1 := Int.odd_iff.1 (Odd.pow ⟨1, rfl⟩)
    rw [pow_succ] at e
    obtain ⟨h', rfl⟩ : ∃ h', h = 3 * h' + 1 := ⟨(h - 1) / 3, by omega⟩
    cases j with
    | zero => simp only [Graupel.Keygen.Checks.digit_zero, Graupel.Keygen.Checks.bal, pow_zero, Int.ediv_one]; omega
    | succ j =>
      rw [Graupel.Keygen.Checks.digit_succ, digit_shift j K _ h' (by omega) (by omega), pow_succ', ← Int.ediv_ediv_of_nonneg (by norm_num)]
      congr 3
      unfold Graupel.Keygen.Checks.step Graupel.Keygen.Checks.bal
      omega

theorem joined_spec (x : Slice I64) (p : U64) (n : ℕ) (v : ℕ → ℤ) (hx : ints x.val = upTo n v) (hv : ∀ i < n, |v i| < 2 ^ 46)
    (hp : 2 < p.val ∧ p.val < 2 ^ 30) : upload.joined x p ⦃ r => r.val = ((∑ i ∈ Finset.range n, 3 ^ i * v i : ℤ) : ZMod p.val).val ⦄ := by
  obtain ⟨hl, hg⟩ := ints_at hx
  have : NeZero p.val := ⟨by omega⟩
  unfold upload.joined upload.joined_loop
  refine index_loop _ (fun k (s : U32) => s.val = ((∑ i ∈ Finset.range k, 3 ^ i * v (n - k + i) : ℤ) : ZMod p.val).val) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro k it it' s hk e hs
    have hk : k.val < n := by simpa [hl] using hk
    have lt : s.val < p.val := hs ▸ ZMod.val_lt _
    simp only [upload.joined_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    have hd' : d.val = n - 1 - k.val := by scalar_tac
    have ey : y.val = v (n - 1 - k.val) := by rw [hy, hg, hd']
    have sv := abs_lt.1 (hv (n - 1 - k.val) (by omega))
    have ea : a.val = s.val := by rw [ha, UScalar.hcast_val_eq]; exact b64 _ (by omega) (by omega)
    have eb : b.val = s.val * 3 := by rw [hb, core.num.I64.wrapping_mul_val_eq, ea]; exact b64 _ (by simp; omega) (by simp; omega)
    have ez : z.val = s.val * 3 + v (n - 1 - k.val) := by
      rw [hz, core.num.I64.wrapping_add_val_eq, eb, ey]; exact b64 _ (by omega) (by omega)
    step as ⟨t, ht⟩
    have et : t.val = [z] := by rw [ht]; rfl
    step with residues_spec t p hp (by rw [et]; intro u hu; rw [List.mem_singleton.1 hu, ez, abs_lt]; omega) as ⟨w, hw⟩
    rw [Refine.Graupel.Residues.zz_get, bind_tc_ok]
    have lw : w.val.val.length = 1 := by simpa [et] using congrArg List.length hw
    step as ⟨r, hr⟩
    refine ⟨_, rfl, ?_⟩
    have : r.val = (z.val : ZMod p.val).val := by
      have := congrArg (·[0]?) hw
      simpa [nats, ints, et, hr, lw] using this
    rw [this, ez, Finset.sum_range_succ', show n - (k.val + 1) + 0 = n - 1 - k.val by omega]
    congr 1
    push_cast
    rw [hs, ZMod.natCast_zmod_val]
    push_cast
    rw [Finset.sum_mul, one_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [show n - (k.val + 1) + (i + 1) = n - k.val + i by omega]; ring
  · intro it it' s e hs
    simp only [upload.joined_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simpa [hl] using hs

theorem adjust_loop_spec (x : Slice I64) (n : Usize) (v : ℕ → ℤ) (hx : ints x.val = upTo n.val v) (hv : ∀ i < n.val, |v i| < 2 ^ 46) (r : U64) :
    upload.adjust_loop ⟨0#usize, n⟩ x r ⦃ y => ints y.val = upTo n.val fun j => v j + 1 - (r.val : ℤ) / 3 ^ j % 3 ⦄ := by
  obtain ⟨hl, hg⟩ := ints_at hx
  unfold upload.adjust_loop
  refine index_loop _ (fun k (s : Slice I64 × U64) => s.1.val.length = n.val ∧ (s.2.val : ℤ) = r.val / 3 ^ k ∧
    ∀ j (h : j < s.1.val.length), s.1.val[j].val = if j < k then v j + 1 - (r.val : ℤ) / 3 ^ j % 3 else v j) _ _ _ _
    (by simp) ⟨hl, by simp, by simpa using hg⟩ ?_ ?_
  · rintro k it it' ⟨s, t⟩ hk e ⟨l, ht, g⟩
    dsimp only at l ht g
    simp only [upload.adjust_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨f, hf⟩
    step as ⟨s', hs'⟩
    step as ⟨t', ht'⟩
    have sv := abs_lt.1 (hv k.val hk)
    have ea : a.val = v k.val := by rw [ha, g, if_neg (by omega)]
    have eb : b.val = v k.val + 1 := by rw [hb, core.num.I64.wrapping_add_val_eq, ea]; exact b64 _ (by simp; omega) (by simp; omega)
    have ed : d.val = (t.val : ℤ) % 3 := by rw [hd, UScalar.hcast_val_eq, hc]; exact b64 _ (by omega) (by omega)
    have ef : f.val = v k.val + 1 - (t.val : ℤ) % 3 := by
      rw [hf, core.num.I64.wrapping_sub_val_eq, eb, ed]; exact b64 _ (by omega) (by omega)
    refine ⟨_, rfl, by simp [hs', l], ?_, fun j h => ?_⟩
    · show (t'.val : ℤ) = _
      rw [ht', pow_succ, ← Int.ediv_ediv_of_nonneg (by positivity), ← ht]; simp
    · simp only [hs', Slice.set_val_eq, List.getElem_set]
      split
      · rename_i c; rw [← c, if_pos (by omega), ef, ht]
      · rw [g]; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨s, t⟩ e ⟨l, -, g⟩
    simp only [upload.adjust_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ints_of l fun j h => by rw [g j h, if_pos (l ▸ h)]⟩
theorem adjust_spec (x : Slice I64) (c : upload.Claim) (n : ℕ) (hc : ClaimIs c n) (hn : n < 248) (v : ℕ → ℤ)
    (hx : ints x.val = upTo (target n).digits v) (hv : ∀ i, |v i| < 2 ^ 46) : upload.adjust x c ⦃ y => ints y.val =
      upTo (target n).digits fun j => v j - if 188 ≤ n then 0 else
        digit ((∑ i ∈ Finset.range (target n).digits, 3 ^ i * v i : ℤ) : ZMod (target n).p).valMinAbs j ⦄ := by
  obtain ⟨e1, e2, e3⟩ := hc
  obtain ⟨f1, f2, f3, -⟩ := target_fine n hn
  obtain ⟨-, p1, p2⟩ := chain_fine _ f1
  have big : (target n).p ≤ 3 ^ (target n).digits := Nat.le_pow_clog (by norm_num) _
  unfold upload.adjust
  split
  · rename_i t
    have : 188 ≤ n := by simpa [e3] using t
    simp only [spec_ok, if_pos this, sub_zero]
    exact hx
  rename_i t
  have lt : ¬ 188 ≤ n := by simpa [e3] using t
  simp only [if_neg lt]
  generalize (target n).digits = K at *
  subst e2
  generalize (target n).p = pp at *
  subst e1
  have : NeZero c.prime.val := ⟨by omega⟩
  step with joined_spec x c.prime _ v hx (fun i _ => hv i) (by omega) as ⟨s, hs⟩
  generalize ((∑ i ∈ Finset.range c.digits.val, 3 ^ i * v i : ℤ) : ZMod c.prime.val) = σ at *
  have ls : s.val < c.prime.val := hs ▸ ZMod.val_lt _
  step as ⟨sum, hsum⟩
  have es : sum.val = s.val := by rw [hsum]; scalar_tac
  step as ⟨h, hh⟩
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have eb : b.val = (h.val : ℤ) - s.val := by
    rw [hb, UScalar.hcast_val_eq, ha, core.num.U64.wrapping_sub_val_eq, es]
    simp only [UScalar.size, UScalarTy.numBits, IScalarTy.numBits, Int.bmod]
    omega
  step as ⟨d, hd⟩
  have ed : d.val = if h.val < s.val then -1 else 0 := by
    rw [hd, shr_sign b (by rfl), eb]; exact if_congr (by omega) rfl rfl
  step as ⟨m, hm⟩
  step as ⟨m', hm'⟩
  step as ⟨k, hk⟩
  have ek : k.val = c.digits.val := by rw [hk]; scalar_tac
  have pw : (3 : ℤ) ^ c.digits.val ≤ 3 ^ 19 := pow_le_pow_right₀ (by norm_num) f3
  have pz : (c.prime.val : ℤ) ≤ 3 ^ c.digits.val := by exact_mod_cast big
  step with core.num.I64.pow_spec 3#i64 k (by rw [ek]; simp only [IScalar.ofInt_val_eq]; omega) as ⟨w, hw⟩
  have ew : w.val = 3 ^ c.digits.val := by rw [hw, ek]
  step as ⟨u, hu⟩
  have eu : (u.val : ℤ) = 3 ^ c.digits.val := by
    rw [hu, IScalar.hcast_val_eq, ew]
    simp only [UScalarTy.numBits]
    omega
  step as ⟨u1, h1⟩
  step as ⟨u2, h2⟩
  have odd : (3 : ℤ) ^ c.digits.val % 2 = 1 := Int.odd_iff.1 (Odd.pow ⟨1, rfl⟩)
  have e2' : 2 * (u2.val : ℤ) + 1 = 3 ^ c.digits.val := by omega
  step as ⟨u3, h3⟩
  step as ⟨u4, h4⟩
  step as ⟨r, hr⟩
  have e4 : u4.val = if h.val < s.val then c.prime.val else 0 := by rw [h4, hm', hm]; exact (mask_of_sign ed .U64).and_right _
  have er : (r.val : ℤ) = σ.valMinAbs + u2.val := by
    rw [hr, core.num.U64.wrapping_sub_val_eq, h3, core.num.U64.wrapping_add_val_eq, es, e4, ZMod.valMinAbs_def_pos, ← hs, ← hh]
    simp only [U64.size, U64.numBits, UScalar.size, UScalarTy.numBits]
    split <;> split <;> omega
  refine spec_mono (adjust_loop_spec x c.digits v hx (fun i _ => hv i) r) fun y hy => hy.trans (upTo_congr fun j hj => ?_)
  rw [digit_shift j _ _ _ hj e2', er]; ring
theorem firstDigit_top {c : ℕ} (h : c ≤ 248) : firstDigit c ≤ 4364 :=
  firstDigit_end.2 ▸ Finset.sum_le_sum_of_subset (Finset.range_mono h)
theorem adjust_digits_spec (x : Slice I64) (c : Slice upload.Claim) (f : Lines) (hc : ClaimsAre c.val)
    (hx : ints x.val = upTo 4364 fun d => drawnDigit f (ofDigit d).1 (ofDigit d).2) (small : ∀ c j, |drawnDigit f c j| < 2 ^ 40) :
    upload.adjust_digits x c ⦃ v => ints v.val = upTo 4364 fun d => digitMask f (ofDigit d).1 (ofDigit d).2 ⦄ := by
  obtain ⟨hl, hg⟩ := ints_at hx
  have lc : c.val.length = 248 := by simpa using hc.length_eq
  unfold upload.adjust_digits upload.adjust_digits_loop
  refine index_loop _ (fun k (s : Slice I64 × Usize) => s.1.val.length = 4364 ∧ s.2.val = firstDigit k ∧ ∀ d (h : d < s.1.val.length),
    s.1.val[d].val = if d < firstDigit k then digitMask f (ofDigit d).1 (ofDigit d).2 else drawnDigit f (ofDigit d).1 (ofDigit d).2) _ _ _ _
    (by simp) ⟨hl, by simp [firstDigit], by simpa [firstDigit] using hg⟩ ?_ ?_
  · rintro k it it' ⟨s, a⟩ hk e ⟨l, ha, g⟩
    dsimp only at l ha g
    have hk : k.val < 248 := by simpa [lc] using hk
    have ck : ClaimIs (c.val[k.val]'(by omega)) k.val := by simpa using hc.get (i := k.val) (by omega) (by simpa using hk)
    have up := firstDigit_top (c := k.val + 1) (by omega)
    rw [firstDigit_succ] at up
    simp only [upload.adjust_digits_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    rw [← hy] at ck
    have dy := ck.2.1
    step as ⟨b, hb⟩
    step as ⟨t, back, ht, lt, hback⟩
    step as ⟨y2, hy2⟩
    have : y2 = y := by rw [hy2, hy]
    subst this
    have et : ints t.val = upTo (target k.val).digits (drawnDigit f k.val) := ints_of (by scalar_tac) fun j h => by
      have hj : j < (target k.val).digits := by scalar_tac
      have := g (a.val + j) (by omega)
      rw [if_neg (by omega), show ofDigit (a.val + j) = (k.val, j) from ha ▸ ofDigit_first hk hj] at this
      rw [← this]
      simp only [ht, List.slice, List.getElem_take, List.getElem_drop]
    step with adjust_spec t y2 k.val ck hk _ et (fun i => (small _ i).trans (by norm_num)) as ⟨u, hu⟩
    obtain ⟨lu, gu⟩ := ints_at hu
    step as ⟨y3, hy3⟩
    have : y3 = y2 := by rw [hy3, hy2]
    subst this
    step as ⟨a', ha'⟩
    have hb' : (back u).val = s.val.setSlice! a.val u.val := by rw [hback, Slice.setSlice!_val]
    refine ⟨_, rfl, by simp [hb', l], by simp only [firstDigit_succ]; omega, fun d h => ?_⟩
    have hd : d < s.val.length := by simpa [hb'] using h
    simp only [firstDigit_succ]
    have e0 : (back u).val[d]'h = (back u).val[d]! := (getElem!_pos (back u).val d h).symm
    rw [e0, hb']
    by_cases c1 : d < a.val
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ c1, getElem!_pos s.val _ hd, g, if_pos (by omega), if_pos (by omega)]
    by_cases c2 : d < a.val + u.val.length
    · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), getElem!_pos u.val (d - a.val) (by omega), gu, if_pos (show d < firstDigit k.val + (target k.val).digits by omega)]
      have := ofDigit_first hk (j := d - a.val) (by omega)
      rw [show firstDigit k.val + (d - a.val) = d by omega] at this
      rw [this]; dsimp only; rw [digitMask]
    · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega), getElem!_pos s.val _ hd, g, if_neg (by omega), if_neg (by omega)]
  · rintro it it' ⟨s, a⟩ e ⟨l, -, g⟩
    simp only [upload.adjust_digits_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ints_of l fun d h => ?_⟩
    have e' : c.len.val = 248 := by simpa using lc
    rw [g d h, e', firstDigit_end.2, if_pos (l ▸ h)]

theorem weight_spec (k : Usize) : upload.weight k ⦃ w => w.val = weight k.val ⦄ := by
  unfold upload.weight upload.GAMMA_WEIGHT weight
  step as ⟨i, hi⟩
  by_cases h : k.val = 0
  · have : i = 0#usize := by scalar_tac
    subst this
    step as ⟨w, hw⟩
    simp [hw, h]
  · have : i = 1#usize := by scalar_tac
    subst this
    step as ⟨w, hw⟩
    simp [hw, h]
theorem weight_size (k : ℕ) : 0 < weight k ∧ weight k < 2 ^ 32 := by unfold weight; split <;> norm_num
theorem gamma_val : draws.places.GAMMA.val = 128 := by simp [draws.places.GAMMA]
theorem mul_size {a b : ℤ} {m n : ℕ} (ha : |a| < 2 ^ m) (hb : |b| < 2 ^ n) : |a * b| < 2 ^ (m + n) := by
  rw [abs_mul, pow_add]; exact mul_lt_mul'' ha hb (abs_nonneg _) (abs_nonneg _)

theorem gamma_share_spec (a ν : Slice I128) (α e : ℕ → ℤ) (ha : ints a.val = upTo 128 α) (hν : ints ν.val = upTo 128 e)
    (sa : ∀ k, |α k| < 2 ^ 45) (se : ∀ k, |e k| < 2 ^ 60) : upload.gamma_share a ν ⦃ v =>
      ints v.val = upTo 128 fun k => (2 ^ 30 * weight k * α k + e k + 2 ^ 53) / 2 ^ 54 ⦄ := by
  obtain ⟨la, ga⟩ := ints_at ha
  obtain ⟨lν, gν⟩ := ints_at hν
  have hG := gamma_val
  unfold upload.gamma_share upload.gamma_share_loop
  refine spec_mono (pushes _ (fun k (y : I64) => y.val = (2 ^ 30 * weight k * α k + e k + 2 ^ 53) / 2 ^ 54) _ _
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_) fun v h => ints_of (h.1.trans hG) h.2
  · intro k it it' v hk en hl
    simp only [upload.gamma_share_loop.body, en, bind_tc_ok]
    step with weight_spec as ⟨w, hw⟩
    step as ⟨x, hx⟩
    step as ⟨m, hm⟩
    have sw := weight_size k.val
    have sm := abs_lt.1 (mul_size (m := 32) (n := 45) (a := weight k.val) (by rw [abs_lt]; omega) (sa k.val))
    have s2 := abs_lt.1 (se k.val)
    have em : m.val = weight k.val * α k.val := by
      rw [hm, core.num.I128.wrapping_mul_val_eq, hw, hx, ga]; exact b128 _ (by omega) (by omega)
    step as ⟨s, hs⟩
    have es : s.val = weight k.val * α k.val * 2 ^ 30 := by
      rw [hs, em, Int.shiftLeft_eq, s128]; exact b128 _ (by omega) (by omega)
    step as ⟨n, hn⟩
    step as ⟨t, ht⟩
    step as ⟨o, ho⟩
    have eo : o.val = 2 ^ 53 := by rw [ho, Int.shiftLeft_eq, s128, one_mul]; exact b128 _ (by norm_num) (by norm_num)
    step as ⟨u, hu⟩
    have et : t.val = weight k.val * α k.val * 2 ^ 30 + e k.val := by
      rw [ht, core.num.I128.wrapping_add_val_eq, es, hn, gν]; exact b128 _ (by omega) (by omega)
    have eu : u.val = weight k.val * α k.val * 2 ^ 30 + e k.val + 2 ^ 53 := by
      rw [hu, core.num.I128.wrapping_add_val_eq, et, eo]; exact b128 _ (by omega) (by omega)
    step as ⟨r, hr⟩
    step as ⟨c, hc⟩
    step as ⟨v', hv'⟩
    refine ⟨c, v', rfl, hv', ?_⟩
    have er : r.val = (weight k.val * α k.val * 2 ^ 30 + e k.val + 2 ^ 53) / 2 ^ 54 := by rw [hr, eu, shr_eq]
    rw [hc, IScalar.cast_val_eq, er, show 2 ^ 30 * weight k.val * α k.val = weight k.val * α k.val * 2 ^ 30 by ring]
    exact b64 _ (by omega) (by omega)
  · intro it it' v en
    simp [upload.gamma_share_loop.body, en]

theorem opened_size (v : Public) (k : ℕ) : |v.opened k| < 2 ^ 43 := by
  have := ZMod.natAbs_valMinAbs_le (v.came.getD k 0)
  unfold Public.opened
  rw [Int.abs_eq_natAbs]
  simp only [Moulin.P] at this
  omega
theorem opened_sizes (v : Public) (k : ℕ) : |v.opened k| < 2 ^ 43 ∧ |v.gamma k| < 2 ^ 51 ∧
    ∀ j : Fin 128, |tie v.gamma (fun k => v.opened (At.a + k)) j| ≤ 2 ^ 23 := by
  refine ⟨opened_size v k, ?_, fun j => ?_⟩
  · have := ZMod.natAbs_valMinAbs_le (v.came.getD (At.a + k) 0)
    simp only [Moulin.P] at this
    unfold Public.gamma Public.opened weight
    rw [abs_lt]
    split <;> omega
  · unfold tie Public.gamma
    rw [abs_le]
    generalize weight j * v.opened (At.a + j) = x
    omega

theorem gamma_opened_spec (a : Slice I64) (v : Public) (ha : ints a.val = upTo 128 fun k => v.opened (At.a + k)) :
    upload.gamma_opened a ⦃ g => ints g.val = upTo 128 v.gamma ⦄ := by
  obtain ⟨la, ga⟩ := ints_at ha
  have hG := gamma_val
  unfold upload.gamma_opened upload.gamma_opened_loop
  refine spec_mono (pushes _ (fun k (y : I64) => y.val = v.gamma k) _ _
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_) fun v h => ints_of (h.1.trans hG) h.2
  · intro k it it' u hk en hl
    simp only [upload.gamma_opened_loop.body, en, bind_tc_ok]
    step with weight_spec as ⟨w, hw⟩
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have sw := weight_size k.val
    have so := opened_size v (At.a + k.val)
    have sm := abs_lt.1 (mul_size (m := 32) (n := 43) (a := weight k.val) (by rw [abs_lt]; omega) so)
    have ey : y.val = v.opened (At.a + k.val) := by
      have := abs_lt.1 so
      rw [hy, IScalar.cast_val_eq, hx, ga]; exact b64 (v.opened (At.a + k.val)) (by omega) (by omega)
    have em : w.val * y.val = weight k.val * v.opened (At.a + k.val) := by rw [hw, ey]
    step as ⟨m, hm⟩
    step as ⟨o, ho⟩
    have eo : o.val = 2 ^ 23 := by rw [ho, Int.shiftLeft_eq, s128, one_mul]; exact b128 _ (by norm_num) (by norm_num)
    step as ⟨t, ht⟩
    step as ⟨r, hr⟩
    step as ⟨c, hc⟩
    step as ⟨v', hv'⟩
    refine ⟨c, v', rfl, hv', ?_⟩
    have er : r.val = v.gamma k.val := by rw [hr, ht, hm, em, eo, shr_eq]; rfl
    have sg := abs_lt.1 (opened_sizes v k.val).2.1
    rw [hc, IScalar.cast_val_eq, er]
    exact b64 _ (by omega) (by omega)
  · intro it it' v en
    simp [upload.gamma_opened_loop.body, en]

theorem first_bound_spec (x : Slice U8) (k : Usize) (hk : k.val < 7) (hx : x.val.length = 784) :
    upload.first_bound x k ⦃ w => w.val = number (((bytes x.val).drop (112 * k.val)).take 8) ⦄ := by
  unfold upload.first_bound
  step*
  have : s1.val.length = 8 := by scalar_tac
  rw [u64_from_le, to_slice_mut_back_post, s2_post, Array.from_slice_val _ _ (by simpa using this), s1_post,
    ← bytes_drop, ← bytes_take, List.slice, show i4.val - i1.val = 8 by scalar_tac, show i1.val = 112 * k.val by scalar_tac]
theorem trial_bound (w : ℕ) : Refine.Graupel.binary64 w ≤ 2 ^ (-104.8 : ℝ) ↔ w ≤ 4134974135782270580 :=
  Refine.Graupel.Gate.threshold _ 1048 _ (by norm_num) (by decide +kernel) (by decide +kernel) w
theorem trial_passes_spec (x : Slice U8) : upload.trial_passes x upload.TRIAL_BOUND ⦃ b => b ↔ Refine.Graupel.BoundsPass (bytes x.val) ∧
    ∀ k < 7, Refine.Graupel.binary64 (number (((bytes x.val).drop (112 * k)).take 8)) ≤ 2 ^ (-104.8 : ℝ) ⦄ := by
  unfold upload.trial_passes upload.trial_passes_loop
  step as ⟨b, hb⟩
  have h7 := Refine.Graupel.Gate.attempts_val
  refine index_loop _ (fun n (s : Bool) => s ↔ Refine.Graupel.BoundsPass (bytes x.val) ∧
    ∀ k < n, Refine.Graupel.binary64 (number (((bytes x.val).drop (112 * k)).take 8)) ≤ 2 ^ (-104.8 : ℝ)) _ _ _ _ (by simp) (by simp [hb]) ?_ ?_
  · intro k it it' s hk e hs
    simp only [upload.trial_passes_loop.body, e, bind_tc_ok]
    split
    · rename_i c
      have hp := hs.1 c
      step with first_bound_spec x k (by omega) (by simpa using hp.1.1) as ⟨w, hw⟩
      refine ⟨_, rfl, ?_⟩
      rw [decide_eq_true_iff, Nat.forall_lt_succ_right, trial_bound, ← hw]
      have : upload.TRIAL_BOUND.val = 4134974135782270580 := by simp [upload.TRIAL_BOUND]
      exact ⟨fun h => ⟨hp.1, hp.2, by scalar_tac⟩, fun h => by have := h.2.2; scalar_tac⟩
    · rename_i c
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      exact fun h => c (hs.2 ⟨h.1, fun j hj => h.2 j (by omega)⟩)
  · intro it it' s e hs
    simp only [upload.trial_passes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h7 ▸ hs⟩
theorem trial_block_spec [graupel_keygen.Ext] (h : Forms U) (y : Slice U8) (hy : Fits (.bytes 32 :: limbForms) (bytes y.val)) :
    upload.trial_block y upload.TRIAL_BOUND ⦃ r => match U.load (bytes y.val) with
      | .error a => r = .Err a
      | .ok (d, b) => if Refine.Graupel.BoundsPass b ∧ ∀ k < 7,
          Refine.Graupel.binary64 (number ((b.drop (112 * k)).take 8)) ≤ 2 ^ (-104.8 : ℝ)
        then ∃ x, r = .Ok x ∧ bytes x.val = d else r = .Err .NoiseTooLarge ⦄ := by
  unfold upload.trial_block
  refine spec_bind (h.trial y hy) fun r hr => ?_
  rcases r with ⟨d, b⟩ | a <;> rcases e : U.load (bytes y.val) with a' | ⟨d', b'⟩ <;> simp only [e] at hr
  · obtain ⟨rfl, rfl⟩ := hr
    simp only [branch_ok, bind_tc_ok]
    step with trial_passes_spec as ⟨c, hc⟩
    rw [vec_deref'] at hc
    split
    · rename_i t
      exact (spec_ok _).2 (by rw [if_pos (hc.1 t)]; exact ⟨_, rfl, rfl⟩)
    · rename_i t
      exact (spec_ok _).2 (by rw [if_neg fun p => t (hc.2 p)])
  · subst hr
    simp [residual_err]
end Refine.GraupelKeygen
