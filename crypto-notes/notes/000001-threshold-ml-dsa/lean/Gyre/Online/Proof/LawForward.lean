import Gyre.Online.Proof.LawRound
/-! # From the attempt: an accepted draw gives a stock nonce that signs and fits, with the same result -/
noncomputable section
namespace Gyre.Online
open Classical
open Finset hiding image
open Common hiding law
open Common.Regularity (hi lo hi_of lo_of centred_of cast16 dvd_of_cast hi_lo lo_range hi_add)
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- The value `v` of the public test. -/
def vOf (view : View) (k : Fin (6 * 256)) : ℤ := (((view.2.2 k).val + (view.1 k).val) / 16 : ℕ) - 261880
/-- The products of the challenge with the key are short. -/
structure Bounds (c : Fin 256 → ℤ) (s : Pair) (t : Vec 6 Fq) : Prop where
  (one : ∀ i, |scale c s.1 i| ≤ 196) (two : ∀ k, |scale c s.2 k| ≤ 196) (low : ∀ k, |scale c (low t) k| ≤ 200704)
theorem bounds (o : Out) {s : Pair} (hs : Short s) (t : Vec 6 Fq) : Bounds (sampleInBall o) s t :=
  ⟨fun i => (abs_scale_challenge o s.1 4 (by exact_mod_cast size_le_iff_abs.1 hs.1) i).trans (by norm_num),
   fun k => (abs_scale_challenge o s.2 4 (by exact_mod_cast size_le_iff_abs.1 hs.2) k).trans (by norm_num),
   fun k => (abs_scale_challenge o (low t) 4096 (by exact_mod_cast size_le_iff_abs.1 (size_low_le t)) k).trans
    (by norm_num)⟩
theorem scale_modq_apply {n : ℕ} (c : Fin 256 → ℤ) (v : Vec n ℤ) (i) : scale c (modq v) i = (scale c v i : ℤ) := by
  rw [← modq_scale]; rfl

variable {A : Mat} {s m : Pair} {xi y : Vec 5 Fq} {d t : Vec 6 Fq} {u : Vec 6 (ZMod 16)} {c : Fin 256 → ℤ} {v : View}
/-- `A z - c t = A y - c s₂`. -/
theorem rest_eq : A.app (y + scale c (modq s.1)) - scale c (image A s) = A.app y - scale c (modq s.2) := by
  rw [app_add, app_scale, image, scale_add]; abel
/-- The vector that the verifier rounds is `A z - c t + c t₀`. -/
theorem rounded_key (z : Vec 5 Fq) :
    A.app z - scale c (scaleUp (high t)) = A.app z - scale c t + scale c (modq (low t)) := by
  rw [← sub_scaleUp_high, scale_sub]; abel
theorem scaled_eq (k) : scaled A xi (maskSample A m) u k =
    16 * (A.app (modq (nonceOf xi m.1)) k + (m.2 k : ℤ) + 261880) + ((u k).val : Fq) := by
  have e : modq (nonceOf xi m.1) = (fun i => (((xi i).val / 8 : ℕ) : Fq) - 523776) - modq m.1 := by
    funext i; simp only [modq, nonceOf, Pi.sub_apply]; push_cast; rfl
  rw [e, app_sub, scaled, maskSample, image]
  simp only [modq, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  push_cast; ring

/-- In an accepted attempt, `A (y - m) - c s₂ + m'` is `523776 w₁ + v`, and `ψ'` is read back from `v`, `u` and `w₁`. -/
theorem near (hb : Bounds c s t) (ok : Passes t c (viewOf A s (maskSample A m) d xi u c)) (k : Fin (6 * 256)) :
    let v := viewOf A s (maskSample A m) d xi u c
    v.2.2 k = 16 * ((vOf v k : Fq) + 261880) + ((u k).val : Fq) - ((v.1 k).val : Fq) ∧
    (A.app (modq (nonceOf xi m.1)) - scale c (modq s.2)) k + (m.2 k : ℤ) = 523776 * ((v.1 k).val : Fq) + vOf v k := by
  intro v
  have h := abs_le.1 (hb.two k)
  refine psi'_val (d := d k) (x := scaled A xi (maskSample A m) u k) (s := scale c s.2 k) ?_ h.1 h.2 rfl ?_ rfl
    (ok.2.1 k).1 (ok.2.1 k).2
  · simp only [v, viewOf, Pi.sub_apply, Pi.smul_apply, scale_modq_apply]
    rw [nsmul_eq_mul]; push_cast; ring
  · simp only [v, viewOf, Pi.sub_apply, Pi.smul_apply, scaled_eq]
    rw [nsmul_eq_mul]; push_cast; ring

/-- In an accepted attempt, `z` is `⌊ψ/8⌋ - 523776 - m` over the integers. -/
theorem z_facts (hb : Bounds c s t) (hm : InRange m) (hv : v.2.1 = xi + 8 • scale c (modq s.1)) (ok : Passes t c v)
    (i : Fin (5 * 256)) : ∃ a : ℤ, -523868 ≤ a ∧ a ≤ 523868 ∧ (modq (nonceOf xi m.1) + scale c (modq s.1)) i = a ∧
    (((v.2.1 i).val / 8 : ℕ) : Fq) - 523776 - m.1 i = a ∧ 8 * (a + m.1 i + 523776) + lowOf xi i = (v.2.1 i).val := by
  have he := abs_le.1 (hb.one i)
  have hp : v.2.1 i = xi i + 8 * ((scale c s.1 i : ℤ) : Fq) := by
    rw [hv, Pi.add_apply, Pi.smul_apply, scale_modq_apply, nsmul_eq_mul]; rfl
  have h := psi_val hp he.1 he.2 (ok.1 i).1 (ok.1 i).2
  obtain ⟨l, h'⟩ := ok.1 i
  have := hm.1 i
  unfold q at h'
  refine ⟨(((v.2.1 i).val / 8 : ℕ) : ℤ) - 523776 - m.1 i, by omega, by omega, ?_, by push_cast; rfl,
    by unfold lowOf; omega⟩
  rw [Pi.add_apply, scale_modq_apply, modq, ← Int.cast_add]
  congr 1; unfold nonceOf; omega

/-- What an accepted attempt gives, for `y` its nonce, `z = y + c s₁` and `r = A y - c s₂`. -/
structure Facts (A : Mat) (m : Pair) (t r : Vec 6 Fq) (xi y z : Vec 5 Fq) (u : Vec 6 (ZMod 16)) (c : Fin 256 → ℤ)
    (v : View) : Prop where
  read : (fun i => (((v.2.1 i).val / 8 : ℕ) : Fq) - 523776 - m.1 i) = z
  short : size (centred z) < 524288 - 196
  psi : ∀ i, 8 * (centred z i + m.1 i + 523776) + lowOf xi i = (v.2.1 i).val
  nonce : highBits (A.app y) = v.1
  high : highBits r = v.1
  small : size (lowBits r) < 261888 - 196
  psi' : ∀ k, 16 * ((lowBits r k : ℤ) + (m.2 k : ℤ) + 261880) + ((u k).val : Fq) - ((v.1 k).val : Fq) = v.2.2 k
  carry : size (centred (scale c (modq (low t)))) < 261888
  few : #{k | highBits (r + scale c (modq (low t))) k ≠ v.1 k} ≤ 55

theorem facts (hb : Bounds c s t) (hm : InRange m) (ok : Passes t c (viewOf A s (maskSample A m) d xi u c)) :
    Facts A m t (A.app (modq (nonceOf xi m.1)) - scale c (modq s.2)) xi (modq (nonceOf xi m.1))
      (modq (nonceOf xi m.1) + scale c (modq s.1)) u c (viewOf A s (maskSample A m) d xi u c) := by
  have hn := near hb ok
  have hz := z_facts hb hm (show (viewOf A s (maskSample A m) d xi u c).2.1 = _ from rfl) ok
  generalize viewOf A s (maskSample A m) d xi u c = v at *
  generalize modq (nonceOf xi m.1) = y at *
  have hw (k) : (A.app y - scale c (modq s.2)) k = 523776 * ((v.1 k).val : Fq) + ((vOf v k - m.2 k : ℤ) : Fq) := by
    push_cast; linear_combination (hn k).2
  have hv (k) : -261683 ≤ vOf v k ∧ vOf v k ≤ 261682 := ok.2.1 k
  have hl (k) : lowBits (A.app y - scale c (modq s.2)) k = vOf v k - m.2 k := by
    have := hv k; have := hm.2 k
    rewrite [lowBits_form]; exact lo_of (hw k) (by omega) (by omega)
  have hc (i) : ∃ a : ℤ, -523868 ≤ a ∧ a ≤ 523868 ∧ centred (y + scale c (modq s.1)) i = a ∧
      8 * (a + m.1 i + 523776) + lowOf xi i = (v.2.1 i).val := by
    obtain ⟨a, a0, a1, ha, -, h⟩ := hz i
    exact ⟨a, a0, a1, centred_of ha (by omega) (by omega), h⟩
  refine ⟨funext fun i => ?_, ?_, fun i => ?_, funext fun k => ?_, funext fun k => ?_, ?_, fun k => ?_, ?_,
    le_trans (card_le_card fun k hk => ?_) ok.2.2⟩
  · obtain ⟨a, -, -, ha, h, -⟩ := hz i
    rw [h, ha]
  · refine (size_lt_iff (by norm_num)).2 fun i => ?_
    obtain ⟨a, a0, a1, ha, -⟩ := hc i
    omega
  · obtain ⟨a, -, -, ha, h⟩ := hc i
    rwa [ha]
  · have h := hw k
    have := hv k; have := hm.2 k; have := abs_le.1 (hb.two k)
    rewrite [highBits_form]; refine hi_of (e := vOf v k - m.2 k + scale c s.2 k) ?_ (by omega) (by omega)
    rw [Pi.sub_apply, scale_modq_apply] at h
    rw [Int.cast_add]; linear_combination h
  · have := hv k; have := hm.2 k
    rewrite [highBits_form]; exact hi_of (hw k) (by omega) (by omega)
  · refine (size_lt_iff (by norm_num)).2 fun k => ?_
    have := hv k; have := hm.2 k
    rw [hl]; omega
  · rw [hl, (hn k).1]; push_cast; ring
  · rw [← modq_scale]
    refine (size_centred_modq _).trans_lt ((size_lt_iff (by norm_num)).2 fun k => ?_)
    have := abs_le.1 (hb.low k); omega
  · rw [mem_filter] at hk ⊢
    refine ⟨hk.1, by_contra fun no => hk.2 ?_⟩
    change ¬ (261888 < vOf v k + 9 + _ ∨ vOf v k - 8 + _ ≤ -261888) at no
    have := hm.2 k
    rewrite [highBits_form]; refine hi_of (e := vOf v k - m.2 k + scale c (low t) k) ?_ (by omega) (by omega)
    rw [Pi.add_apply, hw, scale_modq_apply, Int.cast_add (_ - _), add_assoc]

theorem nonce_range (xi : Vec 5 Fq) (hm : InRange m) (i) : -524287 ≤ nonceOf xi m.1 i ∧ nonceOf xi m.1 i ≤ 524288 := by
  have hx : (xi i).val < 8380417 := ZMod.val_lt _
  have := hm.1 i
  unfold nonceOf; omega

/-- The hint of the stock signer marks the places where `c t₀` moves the high bits. -/
theorem makeHint_eq (r e : Vec 6 Fq) : makeHint (-e) (r + e) = fun k => decide (highBits (r + e) k ≠ highBits r k) := by
  funext k; rw [makeHint_form, add_neg_cancel_right]

variable {r : Vec 6 Fq} {z : Vec 5 Fq}
theorem Facts.signature_eq (F : Facts A m t r xi y z u c v) (hr : A.app z - scale c t = r) (ct : Bytes) :
    signature A t ct c v m.1 = ⟨ct, z, makeHint (-scale c (modq (low t))) (r + scale c (modq (low t)))⟩ := by
  unfold signature
  dsimp only
  rw [F.read, rounded_key, hr, makeHint_eq, F.high]
theorem Facts.weight_le (F : Facts A m t r xi y z u c v) :
    weight (makeHint (-scale c (modq (low t))) (r + scale c (modq (low t)))) ≤ 55 := by
  simpa only [weight, makeHint_eq, F.high, decide_eq_true_eq] using F.few
theorem Facts.fits {H ct h} (F : Facts A m t r xi y z u c v) (hr : A.app z - scale c t = r) (ok : Passes t c v)
    (hc : sampleInBall (H ct) = c) : fitOut H A t ⟨ct, z, h⟩ m (lowOf xi) u = some (v, some m.1) := by
  unfold fitOut
  dsimp only
  rw [hc, hr]
  have hv : ((highBits r, modq fun i => 8 * (centred z i + m.1 i + 523776) + lowOf xi i, fun k =>
      16 * ((lowBits r k : ℤ) + (m.2 k : ℤ) + 261880) + ((u k).val : Fq) - ((highBits r k).val : Fq)) : View) = v := by
    refine Prod.ext F.high (Prod.ext (funext fun i => ?_) (funext fun k => ?_))
    · dsimp only [modq]; rw [F.psi, Int.cast_natCast, ZMod.natCast_zmod_val]
    · dsimp only; rw [F.high, F.psi']
  rw [hv]
  refine if_pos ⟨fun i => ?_, ok⟩
  rw [F.psi]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩

theorem forward {H mu x σ} (hs : Short s) (hm : InRange m) (h : tryOut H A s d mu m xi u = (x, some σ)) :
    passOut H A s mu (modq (nonceOf xi m.1)) = some σ ∧ fitOut H A (image A s) σ m (lowOf xi) u = some x := by
  unfold tryOut at h
  dsimp only at h
  split_ifs at h with ok
  swap; · cases h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain rfl := Option.some.inj h2
  subst h1
  have F := facts (bounds _ hs _) hm ok
  have hw : highBits (A.app (modq (nonceOf xi m.1))) = rounded d (scaled A xi (maskSample A m) u) u := F.nonce
  have e := F.signature_eq rest_eq (ctOf H mu (rounded d (scaled A xi (maskSample A m) u) u))
  refine ⟨?_, (congrArg (fun σ => fitOut H A (image A s) σ m (lowOf xi) u) e).trans (F.fits rest_eq ok rfl)⟩
  unfold passOut
  dsimp only
  rw [hw]
  exact (if_pos ⟨F.short, F.small, F.carry, F.weight_le⟩).trans (congrArg some e.symm)
end Gyre.Online
