import Gyre.Band.Proof.LawClear
/-! # Both directions of the bijection between accepted draws and stock passes that fit -/
noncomputable section
namespace Gyre.Band
open Classical
open Finset hiding image
open Common hiding law
open Common.Regularity (hi lo hi_of lo_of centred_of cast16 dvd_of_cast hi_lo lo_range hi_add parts)
open Gyre.Online (offset View Short pass cOf ctOf kappa viewOf lowOf passOut Bounds bounds Facts scaled rounded offset_range lift_eq
  scale_modq_apply law_bind law_sample law_pure law_map law_draw challengeOf_fixed)
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

variable {A : Mat} {s : Pair} {xi : Vec 5 Fq} {d t : Vec 6 Fq} {u : Vec 6 (ZMod 16)} {c : Fin 256 → ℤ} {m : Masks}
theorem hidden_zero : Online.maskSample A 0 = 0 := by
  rw [Online.maskSample, Prod.fst_zero, Prod.snd_zero, neg_zero]; exact Common.image_zero A
theorem scaled_zero (k) : scaled A xi 0 u k = 16 * (A.app (modq (Online.nonceOf xi 0)) k + 261880) + ((u k).val : Fq) := by
  have := Online.scaled_eq (A := A) (m := 0) (xi := xi) (u := u) k
  rw [hidden_zero] at this
  simpa using this

/-- If `p = x - 16 s` keeps its margin, the lift of `x` is `p + 16 s`, and `W` is `523776 w` plus the low part that `p` names. -/
theorem low_val {d x p W : Fq} {u w : ZMod 16} {s : ℤ} (hx : x = p + 16 * (s : Fq)) (s0 : -196 ≤ s) (s1 : s ≤ 196)
    (hw : w = u - (Online.lift d x : ℤ)) (hW : p = 16 * (W + 261880) + (u.val : Fq)) (l : offset d + 16 * 196 ≤ p.val)
    (h : (p.val : ℤ) < offset d + q - 16 * 196) :
    p = 16 * ((lowPart w p.val : Fq) + 261880) + (u.val : Fq) - (w.val : Fq) ∧
      W = 523776 * (w.val : Fq) + lowPart w p.val := by
  have hu : u.val < 16 := ZMod.val_lt u
  have hw16 : w.val < 16 := ZMod.val_lt w
  have hl : Online.lift d x = p.val + 16 * s :=
    lift_eq (by rw [hx]; push_cast; rw [ZMod.natCast_zmod_val]) (by omega) (by omega)
  have hm : ((u.val : ℤ) - (p.val + 16 * s)) % 16 = w.val := by
    rw [← cast16, hw, hl]; simp
  have e : (p.val : ℤ) = 16 * (lowPart w p.val + 261880) + u.val - w.val := by unfold lowPart; omega
  generalize lowPart w p.val = V at *
  have e' := congrArg (Int.cast : ℤ → Fq) e
  push_cast at e'
  rw [ZMod.natCast_zmod_val] at e'
  exact ⟨e', by linear_combination 523776 * hW - 523776 * e' + (W - V) * q_zero⟩

theorem facts (hb : Bounds c s t) (ok : Clear d (scale c (low t)) (viewOf A s 0 d xi u c)) :
    Facts A 0 t (A.app (modq (Online.nonceOf xi 0)) - scale c (modq s.2)) xi (modq (Online.nonceOf xi 0))
      (modq (Online.nonceOf xi 0) + scale c (modq s.1)) u c (viewOf A s 0 d xi u c) := by
  have hv (k) : ∃ b, verdict (d k) ((viewOf A s 0 d xi u c).1 k) (scale c (low t) k) ((viewOf A s 0 d xi u c).2.2 k).val =
    some b := Option.ne_none_iff_exists'.1 (ok.2.1 k)
  have hn (k) := low_val (d := d k) (x := scaled A xi 0 u k) (p := (viewOf A s 0 d xi u c).2.2 k)
    (W := (A.app (modq (Online.nonceOf xi 0)) - scale c (modq s.2)) k) (u := u k) (w := (viewOf A s 0 d xi u c).1 k)
    (s := scale c s.2 k)
    (by simp only [viewOf, Pi.sub_apply, Pi.smul_apply, scale_modq_apply]; rw [nsmul_eq_mul]; push_cast; ring)
    (abs_le.1 (hb.two k)).1 (abs_le.1 (hb.two k)).2 rfl
    (by simp only [viewOf, Pi.sub_apply, Pi.smul_apply, scaled_zero]; rw [nsmul_eq_mul]; push_cast; ring)
    (verdict_some.1 (hv k).choose_spec).1.1 (verdict_some.1 (hv k).choose_spec).1.2.1
  have hz (i) : ∃ a : ℤ, -523868 ≤ a ∧ a ≤ 523868 ∧ (modq (Online.nonceOf xi 0) + scale c (modq s.1)) i = a ∧
      ((((viewOf A s 0 d xi u c).2.1 i).val / 8 : ℕ) : Fq) - 523776 = a ∧
      8 * (a + 523776) + lowOf xi i = ((viewOf A s 0 d xi u c).2.1 i).val := by
    have he := abs_le.1 (hb.one i)
    have hp : (viewOf A s 0 d xi u c).2.1 i = xi i + 8 * ((scale c s.1 i : ℤ) : Fq) := by
      simp only [viewOf, Pi.add_apply, Pi.smul_apply, scale_modq_apply]; rw [nsmul_eq_mul]; rfl
    obtain ⟨l, h'⟩ := ok.1 i
    simp only [q, Nat.cast_ofNat] at h'
    have h := Online.psi_val hp he.1 he.2 (by omega) (by unfold q; omega)
    refine ⟨((((viewOf A s 0 d xi u c).2.1 i).val / 8 : ℕ) : ℤ) - 523776, by omega, by omega, ?_, by push_cast; rfl,
      by unfold lowOf; omega⟩
    rw [Pi.add_apply, scale_modq_apply, modq, ← Int.cast_add]
    congr 1; simp only [Online.nonceOf, Pi.zero_apply]; omega
  have few := ok.2.2
  generalize viewOf A s 0 d xi u c = v at *
  generalize modq (Online.nonceOf xi 0) = y at *
  have hr (k) : -261692 < lowPart (v.1 k) (v.2.2 k).val ∧ lowPart (v.1 k) (v.2.2 k).val < 261692 := by
    have := abs_lt.1 (verdict_some.1 (hv k).choose_spec).1.2.2; omega
  have hl (k) : lowBits (A.app y - scale c (modq s.2)) k = lowPart (v.1 k) (v.2.2 k).val := by
    have := hr k
    rewrite [lowBits_form]; exact lo_of (hn k).2 (by omega) (by omega)
  have hc (i) : ∃ a : ℤ, -523868 ≤ a ∧ a ≤ 523868 ∧ centred (y + scale c (modq s.1)) i = a ∧
      8 * (a + 523776) + lowOf xi i = (v.2.1 i).val := by
    obtain ⟨a, a0, a1, ha, -, h⟩ := hz i
    exact ⟨a, a0, a1, centred_of ha (by omega) (by omega), h⟩
  refine ⟨funext fun i => ?_, ?_, fun i => ?_, funext fun k => ?_, funext fun k => ?_, ?_, fun k => ?_, ?_,
    le_trans (card_le_card fun k hk => ?_) few⟩
  · obtain ⟨a, -, -, ha, h, -⟩ := hz i
    rw [h, ha]; simp
  · refine (size_lt_iff (by norm_num)).2 fun i => ?_
    obtain ⟨a, a0, a1, ha, -⟩ := hc i
    omega
  · obtain ⟨a, -, -, ha, h⟩ := hc i
    rwa [ha, Prod.fst_zero, Pi.zero_apply, add_zero]
  · have h := (hn k).2
    have := hr k; have := abs_le.1 (hb.two k)
    rewrite [highBits_form]; refine hi_of (e := lowPart (v.1 k) (v.2.2 k).val + scale c s.2 k) ?_ (by omega) (by omega)
    rw [Pi.sub_apply, scale_modq_apply] at h
    rw [Int.cast_add]; linear_combination h
  · have := hr k
    rewrite [highBits_form]; exact hi_of (hn k).2 (by omega) (by omega)
  · refine (size_lt_iff (by norm_num)).2 fun k => ?_
    have := hr k
    rw [hl]; omega
  · rw [hl, Prod.snd_zero, Pi.zero_apply, Int.cast_zero, add_zero]; exact (hn k).1.symm
  · rw [← modq_scale]
    refine (size_centred_modq _).trans_lt ((size_lt_iff (by norm_num)).2 fun k => ?_)
    have := abs_le.1 (hb.low k); omega
  · rw [mem_filter] at hk ⊢
    obtain ⟨b, hb'⟩ := hv k
    refine ⟨hk.1, hb'.trans (congrArg some ((verdict_some.1 hb').2.2 (by_contra fun no => hk.2 ?_)))⟩
    rewrite [highBits_form]; refine hi_cell ?_ no
    rw [Pi.add_apply, (hn k).2, scale_modq_apply, Int.cast_add, add_assoc]

theorem forward {H mu x σ} (hs : Short s) (h : tryOut H A s d mu m xi u = (x, some σ)) :
    passOut H A s mu (modq (Online.nonceOf xi 0)) = some σ ∧ fitOut H A (image A s) d σ m (lowOf xi) u = some x := by
  unfold tryOut at h
  dsimp only at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  rcases shown_cases (image A s) (cOf H mu (rounded d (scaled A xi 0 u) u)) d
    (viewOf A s 0 d xi u (cOf H mu (rounded d (scaled A xi 0 u) u))) m with no | ⟨acc, ok⟩
  · rw [signature, no] at h2; cases h2
  rw [signature_eq A _ acc] at h2
  obtain rfl := Option.some.inj h2
  subst h1
  have F := facts (c := cOf H mu (rounded d (scaled A xi 0 u) u)) (bounds _ hs _) ok
  have hw : highBits (A.app (modq (Online.nonceOf xi 0))) = rounded d (scaled A xi 0 u) u := F.nonce
  have e := F.signature_eq Online.rest_eq (ctOf H mu (rounded d (scaled A xi 0 u) u))
  rw [Prod.fst_zero] at e
  constructor
  · unfold passOut
    dsimp only
    rw [hw]
    exact (if_pos ⟨F.short, F.small, F.carry, F.weight_le⟩).trans (congrArg some e.symm)
  rw [e]
  unfold fitOut
  dsimp only
  rw [show sampleInBall (H (ctOf H mu (rounded d (scaled A xi 0 u) u))) = cOf H mu (rounded d (scaled A xi 0 u) u) from rfl,
    Online.rest_eq]
  have hpsi := F.psi
  have hpsi' := F.psi'
  have hhi := F.high
  simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, add_zero, Int.cast_zero] at hpsi hpsi'
  generalize cOf H mu (rounded d (scaled A xi 0 u) u) = c at *
  generalize viewOf A s 0 d xi u c = v at *
  generalize A.app (modq (Online.nonceOf xi 0)) - scale c (modq s.2) = r at *
  generalize modq (Online.nonceOf xi 0) + scale c (modq s.1) = z at *
  have hv : ((highBits r, modq fun i => 8 * (centred z i + 523776) + lowOf xi i, fun k =>
      16 * ((lowBits r k : ℤ) + 261880) + ((u k).val : Fq) - ((highBits r k).val : Fq)) : View) = v := by
    refine Prod.ext hhi (Prod.ext (funext fun i => ?_) (funext fun k => ?_))
    · dsimp only [modq]; rw [hpsi, Int.cast_natCast, ZMod.natCast_zmod_val]
    · dsimp only; rw [hhi, hpsi']
  rw [hv]
  refine if_pos ⟨fun i => ?_, by rw [acc]; exact Option.some_ne_none _⟩
  rw [hpsi]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩
end Gyre.Band
