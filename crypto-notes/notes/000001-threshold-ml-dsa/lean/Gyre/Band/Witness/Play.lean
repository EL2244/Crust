import Gyre.Band.Proof.LawCount
import Gyre.Online.Witness.Play
/-! # The game can be played and won

Under every hash, matrix and key an attempt is accepted with a positive chance, and the zero view stops. A forger with no
bound on its work wins for sure, so the main theorem is no statement about an event that cannot occur. -/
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
open Gyre.Online (wide chosen psi_chosen low_chosen vOf muOf passOut_valid)

/-- A view far from every bound has an empty band, and is accepted under any masks. -/
theorem accepted_of_far {t d : Vec 6 Fq} {c : Fin 256 → ℤ} {v : View} (m : Masks)
    (hz : ∀ i, Inside ((v.2.1 i).val - 8 * 32767) ∧ Inside (v.2.1 i).val)
    (hr : ∀ k, verdict (d k) (v.1 k) (scale c (low t) k) ((v.2.2 k).val - 16 * 8191) = some false ∧
      verdict (d k) (v.1 k) (scale c (low t) k) (v.2.2 k).val = some false) : (shown t c d v m).2.2 = some m.1 := by
  have e1 : bandZ v = ∅ := filter_eq_empty_iff.2 fun i _ => not_not.2 (hz i)
  have e2 : bandR d (scale c (low t)) v = ∅ := filter_eq_empty_iff.2 fun k _ => not_not.2 ⟨false, hr k⟩
  have ho : opened d (scale c (low t)) v m = some (fun _ => none, fun _ => none) := by
    unfold opened
    rw [e1, e2, if_pos (by simp)]
    simp only [notMem_empty, if_false]
  unfold shown
  dsimp only
  rw [if_pos]
  refine ⟨(fun _ => none, fun _ => none), ho, ?_⟩
  simp only [Accepts, Option.getD_none, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero]
  refine ⟨fun i => (hz i).2, fun k => (hr k).2 ▸ Option.some_ne_none _, ?_⟩
  refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ h => ?_)).trans_le (Nat.zero_le _)
  cases (hr k).2.symm.trans h

/-- The draw with the nonce 0 and no mask is accepted. -/
theorem zero_accepted (H : Bytes → Out) (A : Mat) {s : Pair} (hs : Short s) (d : Vec 6 Fq) (mu : Bytes) :
    ∃ x σ, tryOut H A s d mu 0 (wide 0) 0 = (x, some σ) := by
  have hb (w) : Bounds (cOf H mu w) s (image A s) := bounds _ hs _
  have hy (i) : |(0 : Vec 5 ℤ) i| ≤ 1000 := by simp
  have h0 : Online.maskSample A (0, 0) = 0 := hidden_zero
  unfold tryOut
  dsimp only
  generalize rounded d (scaled A (wide 0) 0 0) 0 = w
  obtain ⟨hw, hv⟩ := low_chosen (A := A) (d := d) (W := 0) (m' := 0) hy (fun k => by rw [modq_zero, app_zero]; simp)
    (by simp) (hb w)
  have hp := psi_chosen (A := A) (d := d) (m' := 0) hy (hb w)
  simp only [chosen, h0, Pi.zero_apply] at hw hv hp
  have e1 : (viewOf A s 0 d (wide 0) 0 (cOf H mu w)).1 = 0 := hw
  generalize viewOf A s 0 d (wide 0) 0 (cOf H mu w) = v at *
  have hc : cover v 0 = v := by simp [cover]
  refine ⟨_, _, congrArg _ (signature_eq A _ (accepted_of_far 0 (fun i => ?_) fun k => ?_))⟩
  · have := hp i; have := abs_le.1 ((hb w).one i)
    rw [hc]; simp only [Inside, q, Nat.cast_ofNat]; omega
  · have h := hv k; have := abs_le.1 ((hb w).two k); have := abs_le.1 ((hb w).low k); have := offset_range (d k)
    rw [hc]
    simp only [vOf, e1, Pi.zero_apply, ZMod.val_zero] at h
    simp only [verdict_some, lowPart, Hints, e1, Pi.zero_apply, ZMod.val_zero, abs_lt, q, Nat.cast_ofNat, if_true,
      Bool.false_eq_true, false_iff]
    omega

/-- Under every hash, matrix, short key, `D` and `μ`, an attempt is accepted with a positive chance. -/
theorem accepted (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) :
    ∃ x σ, (x, some σ) ∈ (law (attempt (fixedHash H) A s d mu)).support := by
  obtain ⟨x, σ, h⟩ := zero_accepted H A ⟨h1, h2⟩ d mu
  refine ⟨x, σ, ?_⟩
  simp only [law_attempt, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨_, PMF.mem_support_uniformOfFintype _, _, PMF.mem_support_uniformOfFintype _, _,
    PMF.mem_support_uniformOfFintype _, h.symm⟩

/-- The zero view stops: all 1,280 coefficients of the response lie in the band. -/
theorem zero_stops (t d : Vec 6 Fq) (c : Fin 256 → ℤ) (m : Masks) : shown t c d 0 m = (0, none, none) := by
  have e : bandZ 0 = univ := filter_true_of_mem fun i _ h => by
    have := h.2.1
    simp at this
  have o : opened d (scale c (low t)) 0 m = none := if_neg (by rw [e, card_univ, Fintype.card_fin]; omega)
  simp [shown, o]

/-- The forger that searches for a signature on the empty message, and starts no attempt. -/
def search (H : Bytes → Out) (expandA : Rho → Mat) : Forger (.plain H expandA) := fun pk =>
  pure ([], epsilon fun σ => accepts (fixedHash H) 55 (.of pk.1 pk.2) [] σ = pure True)
theorem winnable (H : Bytes → Out) (expandA : Rho → Mat) (strong : Bool) :
    Starts _ (search H expandA) 0 ∧ (World.plain H expandA).Pr (game _ strong (search H expandA)) = 1 := by
  refine ⟨fun _ => trivial, ?_⟩
  change (law (game (.plain H expandA) strong (search H expandA)) True).toReal = 1
  have e : law (game (.plain H expandA) strong (search H expandA)) = .pure True := by
    refine (law_bind _ _).trans ((congrArg _ (funext fun a => ?_)).trans (PMF.bind_const _ _))
    refine (law_draw Stock.key _).trans ?_
    refine (bind_congr_support _ fun s hs => ?_).trans (PMF.bind_const _ _)
    have hs := Stock.key_short hs
    obtain ⟨x, σ, h⟩ := zero_accepted H a.2 hs 0 (muOf H (.of a (image a.2 s)) [])
    have e := epsilon_spec (p := fun σ => accepts (fixedHash H) 55 (.of a (image a.2 s)) [] σ = pure True)
      ⟨σ, passOut_valid hs (forward hs h).1⟩
    refine (congrArg law (?_ : _ = pure True)).trans (law_pure _)
    change (accepts (fixedHash H) 55 _ [] _ >>= fun v => pure (v ∧ _)) = _
    rw [e, pure_bind]
    cases strong <;> simp
  rw [e, PMF.pure_apply_self, ENNReal.toReal_one]
end Gyre.Band
