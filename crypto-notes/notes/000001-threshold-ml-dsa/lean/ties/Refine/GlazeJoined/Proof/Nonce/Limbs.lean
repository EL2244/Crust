import Refine.GlazeJoined.Proof.Nonce.Product
/-! # The adjoint, and products by limbs -/
noncomputable section
namespace Refine.GlazeJoined.Fast
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes q)
open Fips204 (R Rq)
open Mldsa (Gives intProduct par shifted set_get read_spec read)
open Glaze (Flow Runs Words64 Ints Vec ip rounded roundedUp)
open Glaze.Fx Glaze.Nm Rust.Scalar
open Glaze (N_val ip_get!)
open Glaze.Nonce (Wide wideOf wide_val ofFn_get mass adjoint product_get product_le)

theorem adjoint_get (a : R) (i : ℕ) (hi : i < 256) : (adjoint a)[i]! = if i = 0 then a[0]! else -a[256 - i]! := by
  rw [adjoint, ofFn_get _ i hi, Glaze.Nonce.get_fin a (-⟨i, hi⟩)]
  by_cases c : i = 0
  · subst c; rw [if_pos rfl, if_pos (show (⟨0, hi⟩ : Fin 256) = 0 from rfl), getElem!_pos a 0 (by omega)]
  · rw [if_neg c, if_neg fun e => c (congrArg Fin.val e), Fin.val_neg', Nat.mod_eq_of_lt (by simp only; omega)]
theorem shifted_le {b : R} {B : ℤ} (hb : ∀ i < 256, |b[i]!| ≤ B) {e k : ℕ} (he : e < 256) (hk : k < 256) : |Mldsa.shifted b e k| ≤ B := by
  unfold Mldsa.shifted
  split_ifs
  · exact hb _ (by omega)
  · rw [abs_neg]; exact hb _ (by omega)
theorem product_small {a b : R} {A B : ℤ} (ha : ∀ i < 256, |a[i]!| ≤ A) (hb : ∀ i < 256, |b[i]!| ≤ B) {k : ℕ} (hk : k < 256) :
    |(intProduct b a)[k]!| ≤ 256 * (B * A) := by
  refine (product_le a b k hk).trans ((sum_le_card_nsmul _ _ (B * A) fun e he => ?_).trans (by simp))
  have he := mem_range.1 he
  rw [abs_mul]; exact mul_le_mul (shifted_le hb he hk) (ha e he) (abs_nonneg _) ((abs_nonneg _).trans (hb 0 (by omega)))
theorem set2 {T : Type} [Inhabited T] (x : Std.Array T 512#usize) (i j : Usize) (u v : T) (hi : i.val < 512) (hj : j.val < 512) (k : ℕ) :
    ((x.set i u).set j v).val[k]! = if k = j.val then v else if k = i.val then u else x.val[k]! := by
  rw [set_get (x.set i u) j v k hj, set_get x i u k hi]
/-- A loop that lays out one entry in each turn. -/
theorem lay_loop (body : Span × Std.Array U64 512#usize → Result (ControlFlow (Span × Std.Array U64 512#usize) (Std.Array U64 512#usize))) (B : R)
    (hB : ∀ i < 256, |B[i]!| < 2 ^ 31) (a : Usize) (ha : a.val ≤ 256) (s : Std.Array U64 512#usize)
    (h0 : ∀ i < a.val, ((s.val[i]!).val : ℤ) = 2 ^ 31 - B[i]! ∧ ((s.val[256 + i]!).val : ℤ) = 2 ^ 31 + B[i]!)
    (hs : ∀ (i : Usize) it it' x, a.val ≤ i.val → i.val < 256 → nextOf it = ok (some i, it') → body (it, x) ⦃ r => ∃ (u v : U64) (j : Usize),
      (u.val : ℤ) = 2 ^ 31 - B[i.val]! ∧ (v.val : ℤ) = 2 ^ 31 + B[i.val]! ∧ j.val = 256 + i.val ∧ r = cont (it', (x.set i u).set j v) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (done x)) : loop body (⟨a, glaze.ring.N⟩, s) ⦃ r => Laid r B ⦄ := by
  have hN := N_val
  refine index_loop _ (fun k (x : Std.Array U64 512#usize) => a.val ≤ k ∧ ∀ i < k, ((x.val[i]!).val : ℤ) = 2 ^ 31 - B[i]! ∧
    ((x.val[256 + i]!).val : ℤ) = 2 ^ 31 + B[i]!) _ _ _ _ (by omega) ⟨le_rfl, h0⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    have hi : i.val < 256 := hN ▸ hi
    refine spec_mono (hs i it it' x h1 hi e) ?_
    rintro _ ⟨u, v, j, eu, ev, ej, rfl⟩
    refine ⟨_, rfl, by omega, fun k hk => ?_⟩
    rw [set2 _ _ _ _ _ (by omega) (by omega), set2 _ _ _ _ _ (by omega) (by omega)]
    by_cases c : k = i.val
    · rw [if_neg (by omega), if_pos c, if_pos (by omega), c]; exact ⟨eu, ev⟩
    · rw [if_neg (by omega), if_neg c, if_neg (by omega), if_neg (by omega)]; exact h2 k (by omega)
  · rintro it it' x e ⟨-, h⟩
    rw [hd it it' x e]
    exact (spec_ok _).2 ⟨_, rfl, fun i hi => ⟨(h i (by omega)).1, (h i (by omega)).2, hB i hi⟩⟩

theorem adjoint_spec (x : Ints) (h : ∀ i < 256, |(x.val[i]!).val| < 2 ^ 31) : nonce.adjoint x ⦃ r => Laid r (adjoint (ip x)) ⦄ := by
  have hN := N_val
  unfold nonce.adjoint
  step with read_spec x 0#usize (by simp) as ⟨a, ea⟩
  have ha : |a.val| < 2 ^ 31 := ea ▸ h 0 (by omega)
  step with neg_spec a ha as ⟨n, en⟩
  step with raised_spec n (by rw [en, abs_neg]; exact ha) as ⟨u, eu⟩
  step with read_spec x 0#usize (by simp) as ⟨a', ea'⟩
  step with raised_spec a' (by rw [ea', ← ea]; exact ha) as ⟨v, ev⟩
  step as ⟨o, eo⟩
  step as ⟨o', eo'⟩
  unfold nonce.adjoint_loop
  refine lay_loop _ _ (fun i hi => ?_) _ (by simp) _ (fun i hi => ?_) ?_ ?_
  · rw [adjoint_get _ _ hi]
    split_ifs
    · rw [ip_get! _ _ (by omega)]; exact h _ (by omega)
    · rw [abs_neg, ip_get! _ _ (by omega)]; exact h _ (by omega)
  · have : i = 0 := by simpa using hi
    subst this
    rw [eo', eo, adjoint_get _ _ (by omega), if_pos rfl, ip_get! _ _ (by omega)]
    rw [set2 _ _ _ _ _ (by simp) (by omega), set2 _ _ _ _ _ (by simp) (by omega), if_neg (by omega), if_pos (show 0 = (0#usize).val from rfl),
      if_pos (by omega), eu, en, ev, ea, ea']; exact ⟨rfl, rfl⟩
  · intro i it it' y h1 hi e
    have h1 : 1 ≤ i.val := h1
    simp only [nonce.adjoint_loop.body, e, bind_tc_ok]
    step as ⟨j, ej⟩
    step with read_spec x j (by simp; omega) as ⟨a, ea⟩
    have ha : |a.val| < 2 ^ 31 := ea ▸ h _ (by omega)
    step with raised_spec a ha as ⟨u, eu⟩
    step as ⟨j', ej'⟩
    step with read_spec x j' (by simp; omega) as ⟨a', ea'⟩
    have : a' = a := by rw [ea, ea', ej, ej']
    subst this
    step with neg_spec a' ha as ⟨n, en⟩
    step with raised_spec n (by rw [en, abs_neg]; exact ha) as ⟨v, ev⟩
    step as ⟨o, eo⟩
    step as ⟨m, em⟩
    step as ⟨o', eo'⟩
    have g : (adjoint (ip x))[i.val]! = -a'.val := by rw [adjoint_get _ _ hi, if_neg (by omega), ip_get! _ _ (by omega), ea, ej, hN]
    exact ⟨u, v, m, by rw [g, eu]; ring, by rw [g, ev, en], by omega, by rw [eo', eo]⟩
  · intro it it' y e
    simp only [nonce.adjoint_loop.body, e, bind_tc_ok]; rfl

/-- Limb k of each entry. The last one holds the sign. -/
def limbOf (h : R) (k : ℕ) : R := Vector.ofFn fun i => if k = 3 then h[i.val]! / 2 ^ 81 else h[i.val]! / 2 ^ (27 * k) % 2 ^ 27
theorem limb_le {h : R} (hh : ∀ i < 256, |h[i]!| < 2 ^ 111) (k i : ℕ) (hi : i < 256) : |(limbOf h k)[i]!| ≤ 2 ^ 30 := by
  have := abs_lt.1 (hh i hi)
  rw [limbOf, ofFn_get _ i hi, abs_le]; dsimp only; split_ifs <;> omega
theorem low27 (x m : I64) (h : m.val = 2 ^ 27 - 1) : (x &&& m).val = x.val % 2 ^ 27 := by
  have hm : m.bv = BitVec.ofNat 64 (2 ^ 27 - 1) := BitVec.eq_of_toInt_eq (h.trans (by decide))
  have ha : (x.bv &&& m.bv).toNat = x.bv.toNat % 2 ^ 27 := by
    rw [BitVec.toNat_and, hm]; exact Nat.and_two_pow_sub_one_eq_mod _ 27
  have l : x.bv.toNat < 2 ^ 64 := x.bv.isLt
  show (x.bv &&& m.bv).toInt = x.bv.toInt % 2 ^ 27
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, ha]
  split_ifs <;> omega
theorem limb_spec (h : Wide) (hh : ∀ i < 256, |(wideOf h)[i]!| < 2 ^ 111) (k : U32) (hk : k.val ≤ 3) : nonce.limb h k ⦃ r => Laid r (limbOf (wideOf h) k.val) ⦄ := by
  have hN := N_val; have hL := LIMB_val
  have mask : (if k = 3#u32 then ok (-1)#i64 else do let i ← 1#i64 <<< nonce.LIMB; i - 1#i64) ⦃ m => m.val = if k.val = 3 then -1 else 2 ^ 27 - 1 ⦄ := by
    split_ifs with c1 c2 c3
    · exact (spec_ok _).2 rfl
    · exact absurd (by rw [c1]; rfl) c2
    · exact absurd (UScalar.eq_of_val_eq c3) c1
    · step as ⟨i, ei⟩
      have : i.val = 2 ^ 27 := by rw [ei, hL]; simp [I64.size, I64.numBits]; rfl
      step as ⟨m, em⟩
      omega
  unfold nonce.limb
  step with mask as ⟨m, em⟩
  unfold nonce.limb_loop
  refine lay_loop _ _ (fun i hi => (limb_le hh _ i hi).trans_lt (by norm_num)) _ (by simp) _ (fun i hi => absurd hi (Nat.not_lt_zero _)) ?_ ?_
  · intro i it it' y _ hi e
    simp only [nonce.limb_loop.body, e, bind_tc_ok, lift]
    step with read_spec h i (by simpa using hi) as ⟨a, ea⟩
    step as ⟨s, es⟩
    step as ⟨t, et⟩
    have g : (IScalar.cast .I64 t &&& m).val = (limbOf (wideOf h) k.val)[i.val]! := by
      have b := abs_lt.1 (hh _ hi)
      rw [limbOf, ofFn_get _ _ hi]
      rw [wide_val _ _ hi, ← ea] at b ⊢
      rw [es, hL, shr_eq, Nat.mul_comm] at et
      split_ifs with c
      · rw [(sign_and (c := True) (by rw [em, if_pos c]; rfl) _).2, if_pos trivial, down64 _ (by rw [et, c, abs_lt]; omega), et, c]
      · rw [low27 _ _ (by rw [em, if_neg c]), IScalar.cast_val_eq, ← et]
        exact (Int.emod_emod_of_dvd _ (by norm_num : (2 : ℤ) ^ 27 ∣ ((2 ^ 64 : ℕ) : ℤ))).symm.trans
          ((congrArg (· % 2 ^ 27) Int.bmod_emod).trans (Int.emod_emod_of_dvd _ (by norm_num)))
    have hx : |(IScalar.cast .I64 t &&& m).val| < 2 ^ 31 := by rw [g]; exact (limb_le hh _ _ hi).trans_lt (by norm_num)
    step with neg_spec _ hx as ⟨n, en⟩
    step with raised_spec n (by rw [en, abs_neg]; exact hx) as ⟨u, eu⟩
    step with raised_spec _ hx as ⟨v, ev⟩
    step as ⟨o, eo⟩
    step as ⟨j, ej⟩
    step as ⟨o', eo'⟩
    exact ⟨u, v, j, by rw [eu, en, g]; ring, by rw [ev, g], by omega, by rw [eo', eo]⟩
  · intro it it' y e
    simp only [nonce.limb_loop.body, e, bind_tc_ok]; rfl

theorem limbs_sum (h x : R) (k : ℕ) (hk : k < 256) : ∑ t ∈ range 4, (intProduct (limbOf h t) x)[k]! * 2 ^ (27 * t) = (intProduct h x)[k]! := by
  have one (i : ℕ) (hi : i < 256) : ∑ t ∈ range 4, (limbOf h t)[i]! * 2 ^ (27 * t) = h[i]! := by
    simp only [limbOf, ofFn_get _ i hi, sum_range_succ, sum_range_zero]; norm_num; omega
  simp only [product_get _ _ k hk, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  have he := mem_range.1 he
  unfold Mldsa.shifted
  split_ifs
  · rw [← one _ (by omega), sum_mul]; exact sum_congr rfl fun _ _ => by ring
  · rw [← one _ (by omega), neg_mul, sum_mul, ← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring
theorem i128_shl {x y : I128} {s : ℕ} (h : y.val = (x.val <<< s).bmod I128.size) : i128 y = i128 x * 2 ^ s := by
  rw [i128, h, show I128.size = 2 ^ 128 by simp [I128.size, I128.numBits], cast_bmod, Int.shiftLeft_eq]; simp [i128]
theorem mul_limbs_spec (x : Ints) (hx : ∀ i < 256, |(x.val[i]!).val| ≤ 2 ^ 24) (h : R) (hh : ∀ i < 256, |h[i]!| < 2 ^ 111)
    (l : Std.Array (Std.Array U64 512#usize) 4#usize) (hl : ∀ t < 4, Laid l.val[t]! (limbOf h t)) :
    nonce.mul_limbs x l ⦃ r => ∀ k < 256, i128 r.val[k]! = ((intProduct h (ip x))[k]! : ℤ) ⦄ := by
  have hN := N_val; have hL := LIMB_val
  unfold nonce.mul_limbs nonce.mul_limbs_loop0
  refine index_loop _ (fun t (o : Wide) => ∀ k < 256, i128 o.val[k]! = ((∑ u ∈ range t, (intProduct (limbOf h u) (ip x))[k]! * 2 ^ (27 * u) : ℤ) : Z128))
    _ _ _ _ (by simp) (fun k hk => by rw [repeat_get _ _ _ hk]; rfl) ?_ ?_
  · intro t it it' o ht e a
    have ht : t.val < 4 := ht
    simp only [nonce.mul_limbs_loop0.body, e, bind_tc_ok]
    step with read_spec l t ht as ⟨b, eb⟩
    step with add_product_spec x (fun i hi => (hx i hi).trans_lt (by norm_num)) b _ (eb ▸ hl _ ht) as ⟨s, es⟩
    have vs (k : ℕ) (hk : k < 256) : (s.val[k]!).val = (intProduct (limbOf h t.val) (ip x))[k]! :=
      i64_eq (by rw [es k hk, repeat_get _ _ _ hk]; exact zero_add _)
        ((product_small (fun i hi => ip_get! x i hi ▸ hx i hi) (limb_le hh _) hk).trans_lt (by norm_num))
    have inner : nonce.mul_limbs_loop0_loop0 ⟨0#usize, glaze.ring.N⟩ o t s ⦃ r => ∀ k < 256,
        i128 r.val[k]! = i128 o.val[k]! + ((s.val[k]!).val : ℤ) * 2 ^ (27 * t.val) ⦄ := by
      unfold nonce.mul_limbs_loop0_loop0
      refine spec_mono (fill_loop _ (fun k v => i128 v = i128 o.val[k]! + ((s.val[k]!).val : ℤ) * 2 ^ (27 * t.val)) _ _ _ (by simp) (by simp [hN]) ?_ ?_)
        fun r h j hj => h.1 j (by simp) (by omega)
      · intro j it it' y _ hj e _ h2
        have hj : j.val < 256 := hN ▸ hj
        simp only [nonce.mul_limbs_loop0_loop0.body, e, bind_tc_ok, lift]
        step with read_spec y j hj as ⟨u, eu⟩
        step with read_spec s j hj as ⟨v, ev⟩
        have c : (UScalar.cast .U32 t).val = t.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
        step as ⟨w, ew⟩
        step as ⟨z, ez⟩
        step as ⟨y', ey⟩
        refine ⟨_, ?_, by rw [ey]⟩
        rw [i128_add, i128_shl ez, ew, c, hL, eu, h2 _ (.inr le_rfl), i128, i128, up128, ev, Nat.mul_comm]
      · intro it it' y e
        simp only [nonce.mul_limbs_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 rfl
    step with inner as ⟨r, er⟩
    exact ⟨_, rfl, fun k hk => by rw [er k hk, a k hk, vs k hk, sum_range_succ]; push_cast; rfl⟩
  · intro it it' o e a
    simp only [nonce.mul_limbs_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun k hk => by rw [a k hk, ← limbs_sum _ _ k hk]; rfl⟩

end Refine.GlazeJoined.Fast
