import DealtWrap.Proof.LawRound
/-! # Both directions of the bijection between passing draws and stock passes that fit -/
noncomputable section
namespace DealtWrap
open Classical
open Finset hiding image
open Common hiding law
open Common.Regularity (hi lo hi_of lo_of centred_of cast16 dvd_of_cast hi_lo lo_range hi_add)
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (masks maskSample Short Bounds bounds scale_modq_apply InRange inRange_of_mem passOut pass cOf ctOf rest_eq
  rounded_key makeHint_eq law_bind law_sample law_pure law_map challengeOf_fixed)
open scoped BigOperators ENNReal

variable {H : Bytes → Out} {A : Mat} {s m : Pair} {c : Fin 256 → ℤ} {xi : Vec 5 (ZMod M)} {u : Vec 6 (ZMod 16)} {k : Kind}
  {t r : Vec 6 Fq} {y z : Vec 5 Fq} {v : View} {mu : Bytes}

/-- What a passing draw gives, for `y` its nonce, `z = y + c s₁` and `r = A y - c s₂`. -/
structure Facts (A : Mat) (k : Kind) (m : Pair) (t r : Vec 6 Fq) (y z : Vec 5 Fq) (u : Vec 6 (ZMod 16)) (c : Fin 256 → ℤ)
    (v : View) : Prop where
  read : (fun i => ((v.2.1 i).val : Fq) - 524000 - m.1 i) = z
  short : size (centred z) < 524288 - 196
  psi : ∀ i, centred z i + m.1 i + 524000 = (v.2.1 i).val
  nonce : highBits (A.app y) = v.1
  high : highBits r = v.1
  small : size (lowBits r) < 261888 - 196
  again : rebuilt A k z r m u = v
  carry : size (centred (scale c (modq (low t)))) < 261888
  few : #{j | highBits (r + scale c (modq (low t))) j ≠ v.1 j} ≤ 55

theorem psi_int (hb : Bounds c s t) {d : Drawn} (ok : ∀ i, 196 ≤ ((d.view k s c).2.1 i).val ∧ ((d.view k s c).2.1 i).val < M - 196)
    (i) : (((d.view k s c).2.1 i).val : ℤ) = (d.xi i).val + scale c s.1 i := inside (hb.one i) (ok i).1 (ok i).2

theorem facts (hb : Bounds c s (image A s)) (hm : InRange m) (hv : v = (Drawn.of A (maskSample A m) xi u).view k s c)
    (ok : Passes k A (image A s) c v) :
    Facts A k m (image A s) (A.app (modq (nonceOf xi m.1)) - scale c (modq s.2)) (modq (nonceOf xi m.1))
      (modq (nonceOf xi m.1) + scale c (modq s.1)) u c v := by
  obtain ⟨oa, ob, few⟩ := passes_iff.1 ok
  have t1 (i) : ((v.2.1 i).val : ℤ) = (xi i).val + scale c s.1 i := by subst hv; exact psi_int hb oa i
  have hst : stored k A (image A s) c v = (Drawn.of A (maskSample A m) xi u).V := by subst hv; exact stored_view t1
  rw [hst] at ob few
  set d := Drawn.of A (maskSample A m) xi u with hd
  have hp (j) : lowAt A (image A s) c v.2.1 d.V j + ((d.V j).val % 16 : ℕ) = d.x j - 16 * (scale c s.2 j : ℤ) :=
    (lowAt_add ..).trans (unwrapped t1 j)
  have hn (j) := low_val (x := d.x j) (l := lowAt A (image A s) c v.2.1 d.V j) (u := u j) (w := v.1 j) (s := scale c s.2 j)
    (W := (A.app (modq (nonceOf xi m.1)) - scale c (modq s.2)) j + (m.2 j : ℤ)) (Nat.mod_lt (d.V j).val (by norm_num))
    (by rw [hp]; ring) (hb.two j) (by rw [hv]; rfl) (by rw [hp, hd, x_eq, Pi.sub_apply, scale_modq_apply]; ring) rfl
    (ob j).1 (ob j).2
  choose V hV1 hV2 hV3 hV4 using hn
  have hz (i) : ∃ n : ℤ, -524091 ≤ n ∧ n ≤ 524091 ∧ (modq (nonceOf xi m.1) + scale c (modq s.1)) i = n ∧
      n + m.1 i + 524000 = (v.2.1 i).val := by
    have l : 196 ≤ (v.2.1 i).val ∧ (v.2.1 i).val < 1047997 - 196 := oa i
    have := hm.1 i; have := t1 i
    refine ⟨((v.2.1 i).val : ℤ) - 524000 - m.1 i, by omega, by omega, ?_, by ring⟩
    rw [Pi.add_apply, scale_modq_apply, modq, ← Int.cast_add]
    congr 1; unfold nonceOf; omega
  have third : k = .L → ∀ j, v.2.2 j = 16 * ((V j : Fq) + 261880) + ((u j).val : Fq) - ((v.1 j).val : Fq) := by
    rintro rfl j
    rw [← hV3, hp, hv, low_part]
  have stays : k = .V → v.2.2 = fun j => ((u j).val : Fq) - 16 * maskSample A m j := by rintro rfl; rw [hv]; rfl
  change ∀ j, vAt A (image A s) c v.1 v.2.1 d.V j ≤ V j at hV1
  change ∀ j, V j ≤ vAt A (image A s) c v.1 v.2.1 d.V j + 1 at hV2
  generalize vAt A (image A s) c v.1 v.2.1 d.V = a at *
  generalize modq (nonceOf xi m.1) = y at *
  have hw (j) : (A.app y - scale c (modq s.2)) j = 523776 * ((v.1 j).val : Fq) + ((V j - m.2 j : ℤ) : Fq) := by
    push_cast; linear_combination hV4 j
  have hl (j) : lowBits (A.app y - scale c (modq s.2)) j = V j - m.2 j := by
    have := ob j; have := hm.2 j; have := hV1 j; have := hV2 j
    rewrite [lowBits_form]; exact lo_of (hw j) (by omega) (by omega)
  have hc (i) : ∃ n : ℤ, -524091 ≤ n ∧ n ≤ 524091 ∧ centred (y + scale c (modq s.1)) i = n ∧
      n + m.1 i + 524000 = (v.2.1 i).val := by
    obtain ⟨n, n0, n1, hn, h⟩ := hz i
    exact ⟨n, n0, n1, centred_of hn (by omega) (by omega), h⟩
  have hpsi (i) : centred (y + scale c (modq s.1)) i + m.1 i + 524000 = (v.2.1 i).val := by
    obtain ⟨n, -, -, hn, h⟩ := hc i
    rwa [hn]
  have hhigh : highBits (A.app y - scale c (modq s.2)) = v.1 := funext fun j => by
    have := ob j; have := hm.2 j; have := hV1 j; have := hV2 j
    rewrite [highBits_form]; exact hi_of (hw j) (by omega) (by omega)
  refine ⟨funext fun i => ?_, ?_, hpsi, funext fun j => ?_, hhigh, ?_, ?_, ?_, le_trans (card_le_card fun j hj => ?_) few⟩
  · obtain ⟨n, -, -, hn, h⟩ := hz i
    rw [hn, ← Int.cast_natCast, ← h]; push_cast; ring
  · refine (size_lt_iff (by norm_num)).2 fun i => ?_
    obtain ⟨n, n0, n1, hn, -⟩ := hc i
    omega
  · have h := hw j
    have := ob j; have := hm.2 j; have := hV1 j; have := hV2 j; have := abs_le.1 (hb.two j)
    rewrite [highBits_form]; refine hi_of (e := V j - m.2 j + scale c s.2 j) ?_ (by omega) (by omega)
    rw [Pi.sub_apply, scale_modq_apply] at h
    rw [Int.cast_add]; linear_combination h
  · refine (size_lt_iff (by norm_num)).2 fun j => ?_
    have := ob j; have := hm.2 j; have := hV1 j; have := hV2 j
    rw [hl]; omega
  · refine Prod.ext hhigh (Prod.ext (funext fun i => ?_) ?_)
    · simp only [rebuilt]; rw [hpsi, Int.cast_natCast, ZMod.natCast_zmod_val]
    · cases k
      · exact (stays rfl).symm
      · funext j
        simp only [rebuilt]; rw [third rfl, hl, hhigh]; push_cast; ring
  · rw [← modq_scale]
    refine (size_centred_modq _).trans_lt ((size_lt_iff (by norm_num)).2 fun j => ?_)
    have := abs_le.1 (hb.low j); omega
  · rw [mem_filter] at hj ⊢
    refine ⟨hj.1, by_contra fun no => hj.2 ?_⟩
    have := hm.2 j; have := hV1 j; have := hV2 j
    rewrite [highBits_form]; refine hi_of (e := V j - m.2 j + scale c (low (image A s)) j) ?_ (by omega) (by omega)
    rw [Pi.add_apply, hw, scale_modq_apply, Int.cast_add (_ - _), add_assoc]

theorem Facts.signature_eq (F : Facts A k m t r y z u c v) (hr : A.app z - scale c t = r) (ct : Bytes) :
    signature A t ct c v m.1 = ⟨ct, z, makeHint (-scale c (modq (low t))) (r + scale c (modq (low t)))⟩ := by
  unfold signature
  dsimp only
  rw [F.read, rounded_key, hr, makeHint_eq, F.high]
theorem Facts.weight_le (F : Facts A k m t r y z u c v) :
    weight (makeHint (-scale c (modq (low t))) (r + scale c (modq (low t)))) ≤ 55 := by
  simpa only [weight, makeHint_eq, F.high, decide_eq_true_eq] using F.few
theorem Facts.fits {ct h} (F : Facts A k m t r y z u c v) (hr : A.app z - scale c t = r) (ok : Passes k A t c v)
    (hc : sampleInBall (H ct) = c) : fitOut H A t k ⟨ct, z, h⟩ m u = some (v, some m.1) := by
  unfold fitOut
  dsimp only
  rw [hc, hr, F.again]
  refine if_pos ⟨fun i => ?_, ok⟩
  rw [F.psi]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩

attribute [local irreducible] Passes
theorem forward {x σ} (hs : Short s) (hm : InRange m) (h : tryOut H A s k mu m xi u = (x, some σ)) :
    passOut H A s mu (modq (nonceOf xi m.1)) = some σ ∧ fitOut H A (image A s) k σ m u = some x := by
  unfold tryOut at h
  dsimp only at h
  split_ifs at h with ok
  swap; · exact absurd (Prod.mk.inj h).2 (Option.some_ne_none _).symm
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain rfl := Option.some.inj h2
  subst h1
  have F := facts (bounds _ hs _) hm rfl ok
  have hw : highBits (A.app (modq (nonceOf xi m.1))) = (Drawn.of A (maskSample A m) xi u).w1 := F.nonce
  have e := F.signature_eq rest_eq (ctOf H mu (Drawn.of A (maskSample A m) xi u).w1)
  refine ⟨?_, (congrArg (fun σ => fitOut H A (image A s) k σ m u) e).trans (F.fits rest_eq ok rfl)⟩
  unfold passOut
  dsimp only
  rw [hw]
  exact (if_pos ⟨F.short, F.small, F.carry, F.weight_le⟩).trans (congrArg some e.symm)

theorem backward {x σ} {y : Vec 5 ℤ} (hs : Short s) (hm : InRange m) (hy : ∀ i, -524287 ≤ y i ∧ y i ≤ 524288)
    (hpass : passOut H A s mu (modq y) = some σ) (hfit : fitOut H A (image A s) k σ m u = some x) :
    ∃ xi, nonceOf xi m.1 = y ∧ tryOut H A s k mu m xi u = (x, some σ) := by
  have hpass' := hpass
  have hfit' := hfit
  unfold passOut at hpass
  dsimp only at hpass
  split_ifs at hpass with hc
  have hσ := Option.some.inj hpass
  unfold fitOut at hfit
  dsimp only at hfit
  have hb : Bounds (sampleInBall (H σ.ct)) s (image A s) := bounds _ hs _
  have hct : σ.ct = ctOf H mu (highBits (A.app (modq y))) := by rw [← hσ]
  have hcc : cOf H mu (highBits (A.app (modq y))) = sampleInBall (H σ.ct) := by rw [hct]; rfl
  have hz : σ.z = modq y + scale (sampleInBall (H σ.ct)) (modq s.1) := by rw [← hcc, ← hσ]
  rw [hcc] at hc
  rw [hz, rest_eq] at hfit
  split_ifs at hfit with hf
  obtain ⟨hpsi, ok⟩ := hf
  obtain ⟨-, hlow, -⟩ := hc
  clear hfit hpass hσ hz
  generalize sampleInBall (H σ.ct) = c at *
  set r := A.app (modq y) - scale c (modq s.2) with hr
  have hlo (j) : |lo (r j)| < 261888 - 196 := by
    have := (size_lt_iff (by norm_num)).1 hlow j
    rewrite [lowBits_form] at this
    change (lo (r j)).natAbs < _ at this
    rw [abs_lt]; omega
  have hhi : highBits r = highBits (A.app (modq y)) := funext fun j => by
    have h2 := abs_le.1 (hb.two j)
    change hi (r j) = hi (A.app (modq y) j)
    rw [← hi_add (hlo j) h2.1 h2.2, hr, Pi.sub_apply, scale_modq_apply, sub_add_cancel]
  have hcz (i) : centred (modq y + scale c (modq s.1)) i = y i + scale c s.1 i := by
    have := hy i; have := abs_le.1 (hb.one i)
    refine centred_of ?_ (by omega) (by omega)
    rw [Pi.add_apply, scale_modq_apply, Int.cast_add]; rfl
  set v := rebuilt A k (modq y + scale c (modq s.1)) r m u with hv
  obtain ⟨oa, ob, -⟩ := passes_iff.1 ok
  have hval (i) : ((v.2.1 i).val : ℤ) = y i + scale c s.1 i + m.1 i + 524000 := by
    rw [← hcz]; exact val_M (hpsi i).1 (hpsi i).2
  have hy0 (i) : 0 ≤ y i + m.1 i + 524000 ∧ y i + m.1 i + 524000 < 1047997 := by
    have l : 196 ≤ (v.2.1 i).val ∧ (v.2.1 i).val < 1047997 - 196 := oa i
    have := hval i; have := abs_le.1 (hb.one i); omega
  set xi : Vec 5 (ZMod M) := fun i => ((y i + m.1 i + 524000 : ℤ) : ZMod M) with hxi
  have hx (i) : ((xi i).val : ℤ) = y i + m.1 i + 524000 := val_M (hy0 i).1 (hy0 i).2
  have hn : nonceOf xi m.1 = y := funext fun i => by have := hx i; unfold nonceOf; omega
  set d := Drawn.of A (maskSample A m) xi u with hd
  have t1 (i) : ((v.2.1 i).val : ℤ) = (xi i).val + scale c s.1 i := by rw [hval, hx]; ring
  have hp (j) : d.x j - 16 * (scale c s.2 j : ℤ) =
      16 * ((lo (r j) : Fq) + m.2 j + 261880) + ((u j).val : Fq) - ((hi (r j)).val : Fq) := by
    have := Gyre.Online.sixteen (r j)
    rw [hd, x_eq, hn]
    simp only [hr, Pi.sub_apply, scale_modq_apply] at this ⊢
    linear_combination this
  have h22 (j) : (rebuilt A .L (modq y + scale c (modq s.1)) r m u).2.2 j =
      16 * ((lo (r j) : Fq) + m.2 j + 261880) + ((u j).val : Fq) - ((hi (r j)).val : Fq) := by
    simp only [rebuilt, lowBits_form, highBits_form]
  have hst : stored k A (image A s) c v = d.V := by
    cases k
    · rfl
    · funext j
      have := unwrapped (A := A) (b := maskSample A m) (u := u) t1 j
      rw [hp] at this
      change v.2.2 j - (raised A v.2.1 - 16 • scale c (image A s)) j = _
      rw [h22]
      linear_combination -this
  rw [hst] at ob
  have hw : d.w1 = highBits r := funext fun j => by
    have e : lowAt A (image A s) c v.2.1 d.V j + ((d.V j).val % 16 : ℕ) = d.x j - 16 * (scale c s.2 j : ℤ) :=
      (lowAt_add ..).trans (unwrapped t1 j)
    rewrite [highBits_form]; exact high_back (x := d.x j) (l := lowAt A (image A s) c v.2.1 d.V j) (Nat.mod_lt (d.V j).val (by norm_num)) (hm.2 j)
      (hb.two j) (hlo j) (e.trans (hp j)) (by rw [e]; ring) (ob j).1 (ob j).2
  have hview : d.view k s c = v := by
    refine Prod.ext hw (Prod.ext (funext fun i => ?_) ?_)
    · change xi i + ((scale c s.1 i : ℤ) : ZMod M) = ((centred (modq y + scale c (modq s.1)) i + m.1 i + 524000 : ℤ) : ZMod M)
      rw [hcz, hxi]; push_cast; ring
    · cases k
      · rfl
      · exact funext fun j => (low_part d j).trans ((hp j).trans (h22 j).symm)
  refine ⟨xi, hn, ?_⟩
  have e : ∃ x' σ', tryOut H A s k mu m xi u = (x', some σ') := by
    unfold tryOut
    dsimp only
    rw [← hd, hw, hhi, hcc, hview]
    exact ⟨_, _, if_pos ok⟩
  obtain ⟨x', σ', e⟩ := e
  obtain ⟨f1, f2⟩ := forward hs hm e
  obtain rfl : σ' = σ := Option.some.inj ((hn ▸ f1).symm.trans hpass')
  obtain rfl : x' = x := Option.some.inj (f2.symm.trans hfit')
  exact e
end DealtWrap
