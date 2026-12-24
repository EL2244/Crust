import Sylvanite.Proof.Math.Live.End
import Sylvanite.Proof.Math.Protocol.HeadlineNum
import Sylvanite.Proof.Math.Nizk.WireLink
/-! Closed forms of the liveness bounds. -/
open ENNReal Function
namespace Sylvanite
open Suite Seeding Consts

theorem Consts.codec_inj {P : Params} {C : Consts P} {N : Proofs P C.hashes} {wcl wpk}
    (hq : P.q ≤ 2 ^ C.qb) (hp : P.p ≤ 256 ^ num(fpBytes)) (hc : Injective wcl) (hk : Injective wpk) :
    (C.codec N wcl wpk).Inj where
  toOk := C.codec_ok ..
  pk := codec_pk_inj hq hk
  req := codec_req_inj hc
  resp := by
    rintro ⟨y, c⟩ ⟨y', c'⟩ e
    obtain ⟨h1, h2⟩ := List.append_inj e ((Params.length_encFs _).trans (Params.length_encFs _).symm)
    cases Params.encFs_injective hp h1
    rcases c with _ | c <;> rcases c' with _ | c'
    · rfl
    · exact absurd ((congrArg List.length h2).trans (length_encD c')) (show ¬ 0 = num(digestBytes) by omega)
    · exact absurd ((congrArg List.length h2).symm.trans (length_encD c)) (show ¬ 0 = num(digestBytes) by omega)
    · cases encD_injective h2; rfl

/-- What admissible means for the encodings of SPEC 9. -/
theorem Consts.admissible_iff {P : Params} {C : Consts P} {N : Proofs P C.hashes} {wcl wpk}
    {info : Bytes} {inputs : List Bytes} : Admissible (C.codec N wcl wpk) info inputs ↔
      info.length < 65535 ∧ (P.e = 0 → info = []) ∧ inputs.length = P.nMain ∧
        ∀ x ∈ inputs, x.length < 65535 := by
  constructor
  · rintro ⟨⟨t, rfl⟩, x, rfl⟩
    refine ⟨t.1.2, t.2, List.length_ofFn, fun y hy => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    exact (x i).2
  · rintro ⟨a, b, c, d⟩
    refine ⟨⟨⟨⟨info, a⟩, b⟩, rfl⟩, fun i => ⟨inputs[i.val]'(i.2.trans_eq c.symm), d _ (by simp)⟩, ?_⟩
    exact List.ext_getElem (List.length_ofFn.trans c.symm) fun i _ _ => List.getElem_ofFn _

theorem Seeding.YieldsPk.of_faithful {S : Suite} {Z : Seeding S} {Dcl Dpk ε}
    (hZ : Z.Faithful Dcl Dpk ε) (hD : ∀ r, r ∈ Dpk.support) : Z.YieldsPk :=
  fun H st A w m r x hx => by
    rw [hZ.pk, Comp.eval_bind, Comp.eval_coin, PMF.mem_support_bind_iff]; exact ⟨r, hD r, hx⟩

theorem Consts.mem_coinsPk {P : Params} (C : Consts P) {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod P.q) K] (c : Nizk.ClientCfg P K) (k : Nizk.KeyCfg P) (r) :
    r ∈ (C.coinsPk c k).support := PMF.mem_support_uniformOfFintype (α := k.Coins) r

/-- Above `2 ^ (digestBits / 2 + 8)` queries the bounds exceed one. -/
theorem le_of_small {x y : ℝ≥0∞} {T : ℕ} (hx : x ≤ 1) (hy : T ^ 2 / 2 ^ num(digestBits - 6) ≤ y)
    (h : T ≤ 2 ^ num(digestBits / 2 + 8) → x ≤ y) : x ≤ y := by
  refine (le_total T (2 ^ num(digestBits / 2 + 8))).elim h fun hT => hx.trans (le_trans ?_ hy)
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), one_mul]
  calc (2 : ℝ≥0∞) ^ num(digestBits - 6) ≤ (2 ^ num(digestBits / 2 + 8)) ^ 2 := by rw [← pow_mul]; gcongr <;> norm_num
    _ ≤ _ := by gcongr; exact_mod_cast hT

variable {S : Suite} (Z : Seeding S) (hS : (Fintype.card Z.Sd : ℝ≥0∞) = 2 ^ num(digestBits))
  (hb : S.P.blindTries = 32) (hp : 2 ^ num(fpBits) ≤ S.P.p) {εt : ℝ≥0∞} {n q T : ℕ} (hn : n ≤ q + 128) (hT : n ≤ T)
include hS hb hp hn hT

theorem blind_closed : n * stuckRate εt (wideMax S.P) (64 * wideMax S.P) T
    + Z.seedErr Suites.epsCoins T ≤ (q + 128 : ℕ) * εt + T ^ 2 / 2 ^ num(digestBits - 6) + 1 / 2 ^ 234 := by
  have hw := wideMax_le hp
  have h1 : (n : ℝ≥0∞) * (3 * wideMax S.P + T * (64 * wideMax S.P)) ≤ T ^ 2 * kap :=
    calc _ ≤ (T : ℝ≥0∞) * (3 * wideMax S.P + T * (64 * wideMax S.P)) := by gcongr
      _ = T * (3 * wideMax S.P) + T ^ 2 * (64 * wideMax S.P) := by ring
      _ ≤ T ^ 2 * (3 * wideMax S.P) + T ^ 2 * (64 * wideMax S.P) := by gcongr; exact nat_le_sq T
      _ = T ^ 2 * (67 * wideMax S.P) := by ring
      _ ≤ _ := by gcongr
  have num : T ^ 2 + (34 * (T + 64) + 2 ^ num(digestBits - 235)) ≤ T ^ 2 * 2 ^ 6 + 2 ^ num(digestBits - 234) := by
    have := Nat.le_self_pow two_ne_zero T; omega
  have := mul_le_mul_left (show _ ≤ ((_ : ℕ) : ℝ≥0∞) from Nat.cast_le.2 num) kap
  rw [stuckRate, add_assoc εt, mul_add, add_assoc, add_assoc]
  grw [h1]
  refine add_le_add (by gcongr) ?_
  simp only [seedErr, hS, hb, div_eq_mul_inv, Suites.epsCoins, inv_two_pow 256 num(digestBits - 256) rfl,
    inv_two_pow num(digestBits - 6) 6 rfl, inv_two_pow 234 num(digestBits - 234) rfl]
  push_cast at this ⊢
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> simp only [kap] <;> ring

theorem honest_closed (hk : S.P.keyTries = 256) {x y : ℝ≥0∞} :
    x + Z.keyErr Suites.epsCoins 0 + (y + n * stuckRate εt (wideMax S.P) (64 * wideMax S.P) T
      + Z.seedErr Suites.epsCoins T) 
      ≤ x + y + (q + 128 : ℕ) * εt + T ^ 2 / 2 ^ num(digestBits - 6) + 1 / 2 ^ 231 := by
  have h : Z.keyErr Suites.epsCoins 0 + 1 / 2 ^ 234 ≤ 1 / 2 ^ 231 := by
    have num : 2 * (768 * (2 * 768)) + (257 * 256 + 2 ^ num(digestBits - 232)) + 2 ^ num(digestBits - 234) ≤ 2 ^ num(digestBits - 231) := by norm_num
    have := mul_le_mul_left (show _ ≤ ((_ : ℕ) : ℝ≥0∞) from Nat.cast_le.2 num) kap
    simp only [keyErr, kidErr, hS, hk, div_eq_mul_inv, Suites.epsCoins, inv_two_pow 256 num(digestBits - 256) rfl,
      inv_two_pow 231 num(digestBits - 231) rfl, inv_two_pow 234 num(digestBits - 234) rfl]
    push_cast at this ⊢
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> simp only [kap] <;> ring
  rw [add_assoc y]
  grw [blind_closed Z hS hb hp hn hT, ← h]
  exact le_of_eq (by ring)

omit hS hb hp hn hT in
theorem pow_le_inv_two_pow {a n e : ℕ} (h : a ^ n * 2 ^ e ≤ 1000 ^ n) :
    ((a : ℕ) / 1000 : ℝ≥0∞) ^ n ≤ 1 / 2 ^ e := by
  rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv,
    ENNReal.div_le_iff (by simp) (by simp), one_div, mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  exact_mod_cast h

omit hS hb hp hn hT in
theorem one_sub_div {a b : ℕ} (h : a + b = 1000) :
    (1 - (a : ℕ) / 1000 : ℝ≥0∞) = (b : ℕ) / 1000 := by
  refine ENNReal.sub_eq_of_eq_add (ENNReal.div_ne_top (by simp) (by simp)) ?_
  rw [← ENNReal.add_div, add_comm, ← Nat.cast_add, h]
  exact (ENNReal.div_self (by simp) (by simp)).symm

end Sylvanite
