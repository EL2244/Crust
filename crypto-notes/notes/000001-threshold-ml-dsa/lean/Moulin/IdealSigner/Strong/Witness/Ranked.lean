import Moulin.IdealSigner.Strong.Witness.Proof
import Common.Tools.RingRot
import Common.Tools.Verify
/-! # The callers that form a signature from the released response -/
noncomputable section
namespace Moulin.IdealSigner.Strong.Witness
open Common Classical Function Finset
open Moulin.Witness (key challenge)
open IdealSigner.Witness (key_mem)
open Negacyclic (mono rot_eq divNat_pair modNat_pair)
open Common.Hop (fixed_map)
open Shared.Gauss
open Shared.Gauss.Core (highOf muOf)
open Shared.Gauss.Four (ends_bind ends_pure ends_map)
open Released (picked balls fixed_each)
attribute [local irreducible] ranked challenge take sampleInBall w1Encode muOf okAt muAt maskedImage reduceQ Moulin.Witness.answer wins

/-! ## A signature near its point is valid -/
theorem app_unit (A : Mat) (j : Fin 5) : A.app (fun i => if i.val = 256 * j then 1 else 0) = column A j := by
  have e : (fun i : Fin (5 * 256) => if i.val = 256 * j then (1 : Fq) else 0) = fun i => if i = finProdFinEquiv (j, 0) then 1 else 0 :=
    funext fun i => if_congr (by rw [Fin.ext_iff, finProdFinEquiv_apply_val]; simp) rfl rfl
  rw [e]; funext c
  simp only [Mat.app, ringMul, column, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_and]
  simp
theorem app_offset (A : Mat) (k) : A.app (offset k) = rot (k.val : ZMod 512) (column A 0) + rot (k.val / 512 : ℕ) (column A 1) := by
  rw [offset, app_add, app_rot, app_rot, ← app_unit, ← app_unit]; rfl
theorem size_offset (k) : size (centred (offset k)) ≤ 512 := by
  have r (x : ZMod 512) (n) : size (centred (rot x fun i : Fin (5 * 256) => if i.val = n then (1 : Fq) else 0)) ≤ 256 * 1 :=
    (size_centred_scale (w := 256) ((sum_le_card_nsmul _ _ 1 fun _ _ => by split_ifs <;> simp).trans (by simp)) _).trans
      (Nat.mul_le_mul_left _ (size_le_iff.2 fun i => by simp only [centred]; split_ifs; exacts [by decide +kernel, by simp]))
  exact (size_add _ _).trans (add_le_add (r _ 0) (r _ 256))
attribute [local irreducible] Mat.app scale useHint offset in
theorem high_assemble (H : Bytes → Out) (v : View) (p z i) : highOf H v.pk (v.assemble p z) i =
    useHint ((v.assemble p z).h i) (recomputed v.pk (sampleInBall (H p.ct)) (z + offset p.offset) i) := rfl
attribute [local irreducible] Mat.app scale useHint offset in
theorem good_near {H : Bytes → Out} {v : View} {p : Pick} {z w gap} (hw : v.w = phase w)
    (hct : p.ct = take 48 (H (muAt H v.pk [] ++ w1Encode (bucket (offsetBy v.pk.A v.w p.offset))))) (hc : p.c = sampleInBall (H p.ct))
    (hr : recomputed v.pk p.c (z + offset p.offset) = w + v.pk.A.app (offset p.offset) - gap) (hg : size (centred gap) ≤ 261118)
    (hz : size (centred (v.assemble p z).z) < 524288 - 196) (hh : weight (v.assemble p z).h ≤ 55) : Good H v.pk [] (v.assemble p z) := by
  suffices e : highOf H v.pk (v.assemble p z) = bucket (offsetBy v.pk.A v.w p.offset) from
    ⟨(ok_iff ..).2 ⟨hz, by rw [e, ← mu_eq]; exact hct⟩, hh⟩
  funext i
  obtain ⟨d, hd, e⟩ := Correct.buckets (Fin 3)
    ![w, rot (p.offset.val : ZMod 512) (column v.pk.A 0), rot (p.offset.val / 512 : ℕ) (column v.pk.A 1)] i
  simp only [Fin.sum_univ_three, Matrix.cons_val, Fintype.card_fin, add_assoc, ← app_offset] at e hd
  have hg : |centred gap i| ≤ 261118 := (abs_le_size _ i).trans (by exact_mod_cast hg)
  rw [abs_le] at hd hg
  rw [high_assemble, ← hc]
  refine useHint_back (e := d - centred gap i) ?_ (by omega) (by omega) (highBits_form _ i ▸ decide_eq_true_iff)
  rw [hr, Pi.sub_apply, e, hw, offsetBy, add_assoc]
  simp only [centred, Int.cast_sub, ZMod.coe_valMinAbs]; ring
theorem Done.point {g k s v σ r p τ} (D : Done g k s v σ r p τ) (c z) :
    recomputed v.pk c z = v.pk.A.app z - scale c v.t + scale c (modq (low v.t)) := by
  rw [recomputed, congrArg PK.t1 D.pk]; exact verifier_point ..
theorem fits_at (g : Tab) {k b m s s' σ pk t τ} (hk : σ.2.1.key = some (pk, t)) (ha : σ.2.1.attempt (0, k) 0 = some τ) :
    ∃ i, fixed g (fits k b (⟨some (m, s), []⟩, s') σ) = .pure (@decide (size (centred s.z) < 524288 - 196 ∧ weight s.h ≤ 55 ∧
      size (centred (τ.y.2 + scale (sampleInBall (g.hash s.ct)) (modq σ.1.2) - scale (sampleInBall (g.hash s.ct)) (modq (low t)))) ≤ 261118 ∧
      (Good g.hash pk m s ↔ b)) i) :=
  ⟨_, by simp only [fits, hk, ha, Hop.fixed_bind, at_H, accepts_at', PMF.pure_bind, Hop.fixed_pure]; rfl⟩
/-- The signature of a released attempt is valid under the three bounds. -/
theorem Done.good {g k s v σ z p τ} (D : Done g k s v σ (some z) p τ) (hs : s ∈ Stock.key.support)
    (hg : size (centred (τ.y.2 + scale p.c (modq s.2) - scale p.c (modq (low v.t)))) ≤ 261118)
    (hz : size (centred (v.assemble p z).z) < 524288 - 196) (hh : weight (v.assemble p z).h ≤ 55) : Good g.hash v.pk [] (v.assemble p z) := by
  obtain ⟨j, ho, hct, hc⟩ := D.rank
  refine good_near (D.w.trans (rounded_alone _)) (by rw [hct, hashPoint, ← ho, D.mu]) hc ?_ hg hz hh
  rw [D.point, D.z z rfl, app_add, app_add, app_scale]
  nth_rw 1 [D.t (Stock.key_short hs)]
  rw [Common.image, scale_add]; abel

theorem Done.fits {g k s v σ z p τ} (D : Done g k s v σ (some z) p τ) (hr : v.reply = some (some z)) {b : Bool} {u}
    (hg : size (centred (τ.y.2 + scale p.c (modq s.2) - scale p.c (modq (low v.t)))) ≤ 261118)
    (hz : size (centred (v.assemble p (z + u)).z) < 524288 - 196) (hh : weight (v.assemble p (z + u)).h ≤ 55)
    (ok : Good g.hash v.pk [] (v.assemble p (z + u)) ↔ b) (B) : let sig := v.pick.elim (flat [] 0) (v.assemble · (v.z + u))
    true ∈ (fixed g (fits k b (⟨some ([], sig), []⟩, sig) (s, σ, B))).support := by
  simp only [D.pick, Option.elim, show v.z = z by rw [View.z, hr]; rfl]
  obtain ⟨_, e⟩ := fits_at g (b := b) (m := []) (s := v.assemble p (z + u)) (s' := v.assemble p (z + u)) (σ := (s, σ, B)) D.key D.attempt
  obtain ⟨_, -, -, hc⟩ := D.rank
  rw [e, PMF.mem_support_pure_iff, Eq.comm, @decide_eq_true_iff _ (_)]
  exact ⟨hz, hh, by rw [hc] at hg; exact hg, ok⟩

/-! ## A matrix on which the ranked points differ -/
/-- The identity on the first five rows, times the centre of the fifth bucket. -/
def spot : Mat := fun r j e => if r.val = j.val ∧ e = 0 then 2095104 else 0
def sign (k : Fin 8192) (i : Fin (6 * 256)) : ℤ :=
  if i.divNat = 0 then mono k.val i.modNat else if i.divNat = 1 then mono (k.val / 512 : ℕ) i.modNat else 0
theorem mono_trit (g k) : mono g k = 1 ∨ mono g k = -1 ∨ mono g k = 0 := by unfold mono; split_ifs <;> simp
theorem rot_spot (g j i) : rot g (column spot j) i = if i.divNat.val = j.val then (mono g i.modNat : Fq) * 2095104 else 0 := by
  simp only [rot_eq, scale, ringMul, column, spot, divNat_pair, modNat_pair, mul_ite, mul_zero, ite_and]
  split_ifs <;> simp
def digit (x : Fq) : ZMod (2 ^ 14) := ((2 ^ 15 * x.val + q) / (2 * q) : ℕ)
def Centre (x y : Fq) (m : ℤ) : Prop := useHint false (x + y) = 4 * m ∧ (decompose (x + y)).2.natAbs ≤ 1 ∧
  (((0 + digit x + digit y + 512).val / 1024 : ℕ) : ZMod 16) = 4 * m
theorem centre {m : ℤ} (h : m = 1 ∨ m = -1 ∨ m = 0) : Centre (m * 2095104) 0 m ∧ Centre 0 (m * 2095104) m ∧ Centre 0 0 0 := by
  rcases h with rfl | rfl | rfl <;> refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> decide +kernel
theorem spot_at (k i) : highBits (spot.app (offset k)) i = 4 * sign k i ∧ (lowBits (spot.app (offset k)) i).natAbs ≤ 1 ∧
    bucket (offsetBy spot 0 k) i = 4 * sign k i := by
  rw [app_offset]
  rewrite [highBits_form, lowBits_form, Pi.add_apply]
  change Centre (rot (k.val : ZMod 512) (column spot 0) i) (rot (k.val / 512 : ℕ) (column spot 1) i) _
  rw [rot_spot, rot_spot, sign]
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
  split_ifs with a b b
  exacts [absurd (a.symm.trans b) (by decide), (centre (mono_trit _ _)).1, (centre (mono_trit _ _)).2.1, (centre (.inl rfl)).2.2]
theorem mono_inj {g g' : ZMod 512} (h : ∀ k, (4 * mono g k : ZMod 16) = 4 * mono g' k) : g = g' := by
  have := h ⟨g.val % 256, by omega⟩
  have l := ZMod.val_lt g; have l' := ZMod.val_lt g'
  refine ZMod.val_injective _ ?_
  simp only [mono] at this
  split_ifs at this <;> first | omega | exact absurd this (by decide)
theorem points_differ (mu) : Injective (hashPoint spot mu 0) := fun j j' e => by
  have e := w1Encode_injective (List.append_cancel_left e)
  refine Proof.Chain.Dither.least_injective Proof.Class.c32.row spot 0 ?_
  rw [← ranked_eq, ← ranked_eq]
  generalize ranked spot 0 j = k at e; generalize ranked spot 0 j' = k' at e
  have s (r m) := ((spot_at k (finProdFinEquiv (r, m))).2.2.symm.trans (congrFun e _)).trans (spot_at k' _).2.2
  have a := congrArg ZMod.val (mono_inj fun m => by simpa only [sign, divNat_pair, modNat_pair, if_true] using s 0 m)
  have b := congrArg ZMod.val (mono_inj fun m => by simpa only [sign, divNat_pair, modNat_pair, if_true, one_ne_zero, if_false] using s 1 m)
  rw [ZMod.val_natCast, ZMod.val_natCast] at a b
  exact Fin.ext (by omega)
/-- On this matrix and path, a point within 250,000 of the centre needs no hint. -/
theorem no_hints {v : View} {p : Pick} {z gap} (hA : v.pk.A = spot) (hw : v.w = 0)
    (hr : recomputed v.pk p.c (z + offset p.offset) = v.pk.A.app (offset p.offset) - gap) (hg : size (centred gap) ≤ 250000) :
    weight (v.assemble p z).h ≤ 55 := by
  have l : size (lowBits (spot.app (offset p.offset))) ≤ 1 := size_le_iff.2 fun i => (spot_at _ i).2.1
  have e (i) : highBits (recomputed v.pk p.c (z + offset p.offset)) i = bucket (offsetBy v.pk.A v.w p.offset) i := by
    rw [hr, hA, hw, sub_eq_add_neg, highBits_stable (by rw [size_neg]; omega), (spot_at _ i).1, (spot_at _ i).2.2]
  simp only [weight, View.assemble, hintsFor, e, ne_eq, not_true, decide_false, Bool.false_eq_true, filter_false, card_empty, zero_le]
theorem size_ball (o) {n} {x : Vec n ℤ} (h : size x ≤ 4) : size (centred (scale (sampleInBall o) (modq x))) ≤ 196 :=
  size_scale_challenge o (η := 4) ((size_centred_modq _).trans h)
theorem challenge_eq : challenge.1 = sampleInBall ans := by unfold challenge; rfl

attribute [local irreducible] Mat.app scale centred size weight hintsFor offset low modq bucket offsetBy recomputed
theorem no_change : (fun i : Fin (5 * 256) => if i.val = 512 then (0 : Fq) else 0) = 0 := funext fun _ => ite_self _
/-- The gap and the verifier's point on the path. -/
theorem on_path {g k v σ p τ} (D : Done g k key v σ (some (scale p.c (modq key.1))) p τ) (hy : τ.y = 0) (u) :
    let gap := τ.y.2 + scale p.c (modq key.2) - scale p.c (modq (low v.t))
    size (centred gap) ≤ 196 + 200704 ∧ size (centred (scale p.c (modq key.1) + offset p.offset)) ≤ 196 + 512 ∧
    recomputed v.pk p.c (scale p.c (modq key.1) + u + offset p.offset) = v.pk.A.app (offset p.offset) + v.pk.A.app u - gap := by
  have s := Stock.key_short key_mem
  obtain ⟨_, -, -, hc⟩ := D.rank
  rw [hy, Prod.snd_zero, zero_add]
  refine ⟨hc ▸ (size_sub ..).trans (add_le_add (size_ball _ s.2) (size_challenge_low ..)),
    (size_add ..).trans (add_le_add (hc ▸ size_ball _ s.1) (size_offset _)), ?_⟩
  rw [D.point, app_add, app_add, app_scale]
  nth_rw 1 [D.t s]
  rw [Common.image, scale_add]; abel
theorem forms_fits (k) : 0 < (judged (fits k true)).chance (former k 0) := by
  let g := tab spot fun _ => ans
  let p : Pick := ⟨ranked spot 0 0, take 48 ans, challenge.1⟩
  refine pos_of g (reaches g p (picked_first rfl) rfl fun σ B τ D hy _ => ⟨_, pure_at _, ?_⟩)
  obtain ⟨hg, hz, hr⟩ := on_path D hy 0
  rw [app_zero, add_zero, add_zero] at hr
  have hh := no_hints rfl rfl hr (hg.trans (by norm_num))
  have ok := D.good key_mem (hg.trans (by norm_num)) (hz.trans_lt (by norm_num)) hh
  refine D.fits rfl (hg.trans (by norm_num)) ?_ ?_ ?_ B <;> rw [no_change, add_zero]
  exacts [hz.trans_lt (by norm_num), hh, iff_of_true ok rfl]
/-- A change of one coefficient moves the point by four buckets, which one hint does not undo. -/
theorem changed {H : Bytes → Out} {v : View} {p : Pick} {z gap} (hA : v.pk.A = spot) (hw : v.w = 0) (hc : p.c = sampleInBall (H p.ct))
    (hr : recomputed v.pk p.c (z + offset p.offset) = spot.app (offset p.offset) + column spot 2 - gap) (hg : size (centred gap) ≤ 250000) :
    weight (v.assemble p z).h ≤ 55 ∧ highOf H v.pk (v.assemble p z) ≠ bucket (offsetBy spot 0 p.offset) := by
  let i₀ : Fin (6 * 256) := finProdFinEquiv (2, 0)
  have off (i) (n : i ≠ i₀) : (spot.app (offset p.offset) + column spot 2) i = spot.app (offset p.offset) i :=
    add_eq_left.2 (if_neg fun c => n ((Negacyclic.pair_div_mod i).symm.trans (congrArg _ (Prod.ext (Fin.ext c.1) c.2))))
  have hit : (spot.app (offset p.offset) + column spot 2) i₀ = 2095104 := by
    simp only [app_offset, Pi.add_apply, rot_spot, column, spot, i₀, divNat_pair, modNat_pair]; simp
  have l : size (lowBits (spot.app (offset p.offset) + column spot 2)) ≤ 1 := size_le_iff.2 fun i => by
    by_cases n : i = i₀
    · rw [lowBits_form, n, hit]; decide +kernel
    · have := (spot_at p.offset i).2.1
      rw [lowBits_form] at this; rwa [lowBits_form, off i n]
  have e : highBits (recomputed v.pk p.c (z + offset p.offset)) = highBits (spot.app (offset p.offset) + column spot 2) := by
    rw [hr, sub_eq_add_neg, highBits_stable (by rw [size_neg]; omega)]
  have only (i) (h : (v.assemble p z).h i = true) : i = i₀ := by_contra fun n => by
    simp only [View.assemble] at h
    unfold hintsFor at h
    refine of_decide_eq_true h ?_
    rw [e, hA, hw, (spot_at _ i).2.2, ← (spot_at _ i).1, highBits_form, highBits_form, off i n]
  refine ⟨?_, fun c => ?_⟩
  · unfold weight
    exact (card_le_one.2 fun a ha b hb => (only a (mem_filter.1 ha).2).trans (only b (mem_filter.1 hb).2).symm).trans (by norm_num)
  · have four := congrFun e i₀
    rw [highBits_form, highBits_form, hit, show useHint false 2095104 = 4 by decide +kernel] at four
    replace c := (congrFun c i₀).trans ((spot_at _ _).2.2.trans (show _ = 0 by simp only [sign, i₀, divNat_pair]; simp))
    rw [high_assemble, ← hc] at c
    generalize recomputed v.pk p.c (z + offset p.offset) i₀ = r at four c
    generalize (v.assemble p z).h i₀ = b at c
    simp only [useHint_form, Bool.false_eq_true, if_false] at four c
    rw [four] at c
    split_ifs at c <;> exact absurd c (by decide)
theorem forms_refused (k) : 0 < (judged (fits k false)).chance (former k 1) := by
  let p : Pick := ⟨ranked spot 0 0, take 48 ans, challenge.1⟩
  obtain ⟨h, hit, off⟩ : ∃ h : Bytes → Out, (∀ y, y.length = 832 → y ≠ hashPoint spot (take 64 ans) 0 0 → h y = ans + 1) ∧
      ∀ y, y.length ≠ 832 ∨ y = hashPoint spot (take 64 ans) 0 0 → h y = ans :=
    ⟨fun y => if y.length = 832 ∧ y ≠ hashPoint spot (take 64 ans) 0 0 then ans + 1 else ans, fun _ a b => if_pos ⟨a, b⟩,
      fun _ a => if_neg fun c => a.elim (· c.1) c.2⟩
  have mu : (tab spot h).mu = take 64 ans := by
    rw [Tab.mu, mu_eq]; unfold muOf
    exact congrArg _ (off _ (.inl (by rw [List.append_nil, length_take64]; decide)))
  have good (o) : h (take 48 o) = ans := off _ (.inl (by rw [length_take48]; decide))
  have hp : picked h spot 0 (fun l => h (hashPoint spot (tab spot h).mu 0 l)) = some p := by
    rw [picked_first (good _), mu, off _ (.inr rfl)]
  refine pos_of (tab spot h) (reaches (tab spot h) p hp rfl fun σ B τ D hy _ => ⟨_, pure_at _, ?_⟩)
  obtain ⟨hg, hz, hr⟩ := on_path D hy fun i => if i.val = 512 then 1 else 0
  obtain ⟨hh, ne⟩ := changed (H := h) rfl rfl (challenge_eq.trans (congrArg _ (good _).symm))
    (hr.trans (congrArg (_ + · - _) (app_unit spot 2))) (hg.trans (by norm_num))
  refine D.fits (b := false) rfl (hg.trans (by norm_num)) ?_ hh (iff_of_false (fun ok => ?_) nofun) B
  · change size (centred (_ + _ + _)) < _
    rw [add_right_comm]
    refine ((size_add ..).trans (add_le_add hz ((size_le_iff (B := 1)).2 fun i => ?_))).trans_lt (by norm_num)
    unfold centred; beta_reduce; split_ifs
    exacts [by decide +kernel, by simp]
  · have := ((ok_iff ..).1 ok.1).2
    rw [← mu_eq, show muAt _ _ _ = _ from mu] at this
    exact ans_ne (by decide) (this.trans (congrArg _ (hit _ (length_at ..) fun e => ne (w1Encode_injective (List.append_cancel_left e)))))
theorem forms : Forms := fun k => ⟨forms_fits k, never (fun _ _ σ => by
    rcases hk : σ.2.1.key with _ | ⟨pk, t⟩ <;> simp only [fits, hk] <;> exact ends_pure rfl) fun g v σ r p τ hs D hr _ _ c o ho => by
  obtain ⟨z, rfl⟩ := Option.isSome_iff_exists.1 c
  cases of_pure ho
  simp only [D.pick, Option.elim, show v.z = z by rw [View.z, hr]; rfl, ite_self, show (fun _ => 0) = (0 : Vec 5 Fq) from rfl, add_zero]
  obtain ⟨_, e⟩ := fits_at g (b := false) (m := []) (s := v.assemble p z) (s' := v.assemble p z) D.key D.attempt
  refine fun b hb => (ends_at e b hb).trans (@decide_eq_false _ (_) ?_)
  rintro ⟨hz, hh, hg, ok⟩
  obtain ⟨_, -, -, hc⟩ := D.rank
  exact Bool.noConfusion (ok.1 (D.good hs (by rw [hc]; exact hg) hz hh)), forms_refused k⟩

/-! ## The other ranks -/
theorem picked_second {H A w o} (h : ¬ Filter (sampleInBall (H (take 48 (o 0))))) (h' : H (take 48 (o 1)) = ans) :
    picked H A w o = some ⟨ranked A w 1, take 48 (o 1), challenge.1⟩ := by
  have b : balls H o 1 = challenge.1 := by rw [balls, h', challenge_eq]
  rw [picked, firstPassing, List.finRange_succ, List.find?_cons, decide_eq_false (show ¬ Filter (balls H o 0) from h), List.finRange_succ,
    List.map_cons, List.find?_cons, Fin.succ_zero_eq_one, b, decide_eq_true challenge.2.2, Option.map_some, b]
theorem ball_zero : sampleInBall 0 = fun k : Fin 256 => if k.val = 0 ∨ 208 ≤ k.val then 1 else 0 := funext (by decide +kernel)
theorem refused : ¬ Filter (sampleInBall 0) := by
  rw [ball_zero, Filter]
  simp only [Moulin.Witness.auto_eq fun i => if i = 0 ∨ 208 ≤ i then 1 else 0,
    Moulin.Witness.sides_eq fun i => Moulin.Witness.auto (fun i => if i = 0 ∨ 208 ≤ i then 1 else 0) i ^ 2]
  decide +kernel
/-- What the caller computes at a table. -/
def View.moved (g : Tab) (v : View) (j : Fin 16) : Sig :=
  let ct := take 48 (g.hash (hashPoint v.pk.A v.mu v.w j)); let c := sampleInBall (g.hash ct)
  v.assemble ⟨ranked v.pk.A v.w j, ct, c⟩ (v.z + scale (c - v.pick.elim 0 Pick.c) (modq (epsilon (ValidKey v.pk.A v.t)).1))
/-- On the path, the moved response gives a valid signature at each rank. -/
theorem good_moved {g k v σ p τ} (D : Done g k key v σ (some v.z) p τ) (hy : τ.y = 0) (hA : v.pk.A = spot) (j) :
    Good g.hash v.pk [] (v.moved g j) := by
  have s := Stock.key_short key_mem
  obtain ⟨_, -, -, hc⟩ := D.rank
  have w0 : v.w = phase 0 := by rw [D.w, hy, Prod.fst_zero, Prod.snd_zero, app_zero, add_zero, rounded_alone]
  obtain ⟨b, e⟩ : ValidKey v.pk.A v.t (epsilon (ValidKey v.pk.A v.t)) := epsilon_spec ⟨key, s, (D.t s).symm⟩
  unfold View.moved
  generalize epsilon (ValidKey v.pk.A v.t) = x at b e
  extract_lets ct c
  rw [D.pick, Option.elim, D.z _ rfl, hy, Prod.fst_zero, zero_add, sub_scale]
  let gap := scale p.c (modq key.2) + scale c (modq x.2) - scale p.c (modq x.2) - scale c (modq (low v.t))
  have hg : size (centred gap) ≤ 196 + 196 + 196 + 200704 := (size_sub ..).trans (add_le_add ((size_sub ..).trans (add_le_add
    ((size_add ..).trans (add_le_add (hc ▸ size_ball _ s.2) (size_ball _ b.2))) (hc ▸ size_ball _ b.2))) (size_challenge_low ..))
  have hr : recomputed v.pk c (scale p.c (modq key.1) + (scale c (modq x.1) - scale p.c (modq x.1)) + offset (ranked v.pk.A v.w j)) =
      v.pk.A.app (offset (ranked v.pk.A v.w j)) - gap := by
    have a : v.pk.A.app (modq key.1) = v.t - modq key.2 := eq_sub_of_add_eq (D.t s).symm
    have a' : v.pk.A.app (modq x.1) = v.t - modq x.2 := eq_sub_of_add_eq e
    simp only [D.point, gap, app_add, app_sub, app_scale, a, a', scale_sub]; abel
  refine good_near w0 (by rw [← D.mu]; rfl) rfl (hr.trans (by rw [zero_add])) (hg.trans (by norm_num)) ?_
    (no_hints hA (w0.trans phase_zero) hr (hg.trans (by norm_num)))
  exact ((size_add ..).trans (add_le_add ((size_add ..).trans (add_le_add (hc ▸ size_ball _ s.1) ((size_sub ..).trans
    (add_le_add (size_ball _ b.1) (hc ▸ size_ball _ b.1))))) (size_offset _))).trans_lt (show 196 + (196 + 196) + 512 < _ by norm_num)
theorem ranked_wins (k j new) : 0 < (game caps new).chance (ranker k j) := by
  obtain ⟨h, hit, bad, off⟩ : ∃ h : Bytes → Out, h (hashPoint spot (take 64 ans) 0 j) = ans + 1 ∧ h (take 48 (ans + 1)) = 0 ∧
      ∀ y, y ≠ hashPoint spot (take 64 ans) 0 j → y ≠ take 48 (ans + 1) → h y = ans :=
    ⟨fun y => if y = hashPoint spot (take 64 ans) 0 j then ans + 1 else if y = take 48 (ans + 1) then 0 else ans, if_pos rfl,
      (if_neg fun e => by have := congrArg List.length e; rw [length_take48, length_point _ _ _ _ (length_take64 _)] at this; cases this).trans
        (if_pos rfl), fun _ a b => (if_neg a).trans (if_neg b)⟩
  have len {y : Bytes} {n} (e : y.length = n) (c : n ≠ 832) : y ≠ hashPoint spot (take 64 ans) 0 j := fun e' =>
    c (by rw [← e, e', length_point _ _ _ _ (length_take64 _)])
  have mu : (tab spot h).mu = take 64 ans := by
    rw [Tab.mu, mu_eq]; unfold muOf
    exact congrArg _ (off _ (len (n := 64) (by rw [List.append_nil, length_take64]) (by decide)) fun e => by
      have := congrArg List.length e; rw [List.append_nil, length_take64, length_take48] at this; cases this)
  have plain (l) (n : l ≠ j) : h (hashPoint spot (take 64 ans) 0 l) = ans := off _ (mt (points_differ _ ·) n) fun e => by
    have := congrArg List.length e; rw [length_take48, length_point _ _ _ _ (length_take64 _)] at this; cases this
  have good : h (take 48 ans) = ans := off _ (len (length_take48 _) (by decide)) (ans_ne (by decide))
  obtain ⟨l, hp⟩ : ∃ l, picked h spot 0 (fun l => h (hashPoint spot (tab spot h).mu 0 l)) = some ⟨l, take 48 ans, challenge.1⟩ := by
    rw [mu]
    by_cases c : j = 0
    · subst c
      exact ⟨_, by rw [picked_second (by rw [hit, bad]; exact refused) (by rw [plain 1 (by decide), good]), plain 1 (by decide)]⟩
    · exact ⟨_, by rw [picked_first (by rw [plain 0 (Ne.symm c), good]), plain 0 (Ne.symm c)]⟩
  refine pos_of (tab spot h) (reaches (tab spot h) (last := Witness.plain new) _ hp rfl fun σ B τ D hy rel =>
    ⟨([], View.moved (tab spot h) _ j, View.moved (tab spot h) _ j), pure_at (g := tab spot h) _, won_at ⟨_, D.key, .inl ⟨_, rfl, good_moved D hy rfl j, .inl ?_⟩⟩⟩)
  have ct : (View.moved (tab spot h) ((tab spot h).view true ⟨l, take 48 ans, challenge.1⟩) j).ct = take 48 (ans + 1) := by
    rw [← hit, ← mu]; rfl
  rw [rel, ct]
  cases new <;> exact fun x hx c => by cases List.mem_singleton.1 hx; exact ans_ne (by decide) c.2
theorem ranks : Ranked := fun k j new => ⟨ranked_wins k j new, never (fun _ _ _ => ends_bind (Four.ends_any _) fun _ _ => lost_at idle)
  fun g v σ r p τ _ D _ _ rel _ o ho => by
  obtain rfl : o = ([], v.moved g j, v.moved g j) := of_pure (g := g) ho
  simp only [allRanks, D.key, D.attempt, rel, if_true, ← D.w]
  refine ends_bind (ends_map (ends_at (fixed_each _ (fun j => ⟨[], v.mu, take 48 (g.hash (hashPoint v.pk.A v.mu v.w j))⟩) fun j => by
    rw [fixed_map, at_H, PMF.pure_map])) (P' := (⟨[], v.mu, (v.moved g j).ct⟩ ∈ ·)) fun _ e => e ▸ (List.mem_ofFn' ..).2 ⟨j, rfl⟩) fun l hl => ?_
  exact lost_at (excused (D.mu ▸ hl) fun h => h.2.2 rfl)⟩
end Moulin.IdealSigner.Strong.Witness
