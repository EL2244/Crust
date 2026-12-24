-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagLocalKey`.
import MoulinHelped.Adaptive.Static.Proof.AlgZero
import MoulinHelped.Adaptive.Static.Proof.Fast.TagLocalRow
open MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup}
variable (tk v₀ r : Elt) (v : Vals)

theorem keyHeld_gap {γ : OutputShares} {c : Twin} (h1 : γ .key = 0) (h2 : γ .tieMask = 0) (h3 : γ .macKeys = c • skip (2944, 1280) (recGap tk v₀ v)) :
    keyWithMasks γ = c • recGap tk v₀ v := by
  rw [keyWithMasks, h1, h2, h3, ← cat_cut_skip (2944, 1280) (recGap tk v₀ v), (cut_recGap tk v₀ v).1, skip_cat, ← cat_smul, smul_zero]
theorem makeGap_at (τ : Vals) (o : OutputShares) : let γ := makeGap tk v₀ τ o
    γ .key = 0 ∧ γ .tieMask = 0 ∧ γ .macKeys = skip (2944, 1280) (recGap tk v₀ (cut (2944, 1280) (keyWithMasks o))) ∧ γ .tagTest = τ := by
  simp [makeGap]
theorem recordAt_cut (x : Vals) {b : ℕ} (h : b ≠ 0) : shareBlock (cut (2944, 1280) x) b = shareBlock x b := by
  rw [shareBlock, shareBlock, if_neg h, if_neg h, cut_cut, min_self, min_self]
theorem claims_gap (o : OutputShares) (h : cut (16, 32) (o .macKeys) = 0) (h' : ∀ k ∈ [0, 1, 3, 4], element (o .tagTest) k = 0) (τ : Vals)
    (h2 : element τ 2 = element τ 0 * element τ 1) (h5 : element τ 5 = element τ 3 * element τ 4) :
    cut (2968, 1328) (tagRelations (o + makeGap tk v₀ τ o)) = cut (2968, 1328) (tagRelations o) := by
  obtain ⟨g1, g2, g3, g4⟩ := makeGap_at tk v₀ τ o
  have held : keyWithMasks (o + makeGap tk v₀ τ o) = keyWithMasks o + recGap tk v₀ (cut (2944, 1280) (keyWithMasks o)) := by
    rw [lin_keyHeld.map_add, keyHeld_gap tk v₀ _ g1 g2 (g3.trans (one_smul _ _).symm), one_smul]
  have r0 : shareBlock (keyWithMasks o) 0 = 0 := by
    rw [shareBlock, if_pos rfl, keyWithMasks, skip_cat, ← wide_cut (n := (16, 32)) (by decide) (by decide), h, wide_zero]
  have k0 : tagKey (keyWithMasks o) = 0 := by
    rw [tagKey, keyWithMasks, skip_over (m := (8 * 1, 16 * 1)) (by decide)]
    exact (element_cut (n := (16, 32)) (k := 1) (by decide) _).symm.trans (by rw [h, element_zero])
  have e (b : ℕ) : shareBlock (keyWithMasks o) b + (if b = 0 then v₀ else 0) =
      if b = 0 then v₀ else shareBlock (cut (2944, 1280) (keyWithMasks o)) b := by
    split_ifs with c
    exacts [by rw [c, r0, zero_add], by rw [add_zero, recordAt_cut _ c]]
  refine congrArg _ (congrArg₂ (cat (2952, 1296)) ?_ ?_)
  · simp only [held, recordAt_add, tagKey_add, tagAt_add, k0, zero_add, recordAt_recGap, tagKey_recGap, e, mul_zero]
    exact byCoef_congr ⟨fun b hb => by rw [Prod.fst_sub, Prod.fst_add, (tagAt_recGap ..).1 hb, Prod.fst_sub, Prod.fst_zero]; ring,
      fun b hb => by rw [Prod.snd_sub, Prod.snd_add, (tagAt_recGap ..).2 hb, Prod.snd_sub, Prod.snd_zero]; ring⟩
  · have t (k : ℕ) : element ((o + makeGap tk v₀ τ o) .tagTest) k = element (o .tagTest) k + element τ k := by
      rw [Pi.add_apply, g4, element_add]
    simp only [triples, t, h' 0 (by simp), h' 1 (by simp), h' 3 (by simp), h' 4 (by simp), h2, h5]
    exact congrArg₂ _ (congrArg narrow (by ring)) (congrArg narrow (by ring))
theorem cat_cat_zero {l m n : ℕ × ℕ} (h : l.1 = n.1 + m.1 ∧ l.2 = n.2 + m.2) (z : Vals) : cat n 0 (cat m 0 z) = cat l 0 z := by
  funext i
  refine Prod.ext ?_ ?_ <;> simp only [cat, Pi.zero_apply, h.1, h.2, Nat.sub_sub] <;> split_ifs <;> first | rfl | omega
theorem cat_tags (z : Vals) : cat (2944, 1280) 0 (cat (8, 16) 0 (cat (8, 16) 0 z)) = cat (2960, 1312) 0 z := by
  rw [cat_cat_zero (l := (16, 32)) (n := (8, 16)) (by decide), cat_cat_zero (l := (2960, 1312)) (by decide)]
theorem recGap_low {low : Vals} (h : cut (0, 1280) low = low) :
    recGap tk v₀ (v + low) = recGap tk v₀ v + cat (2960, 1312) 0 (byCoef (0, 81) fun b => shareBlock low b * tk) := by
  have hc : cut (2944, 1280) low = low := by rw [← h, cut_cut]; rfl
  have z (k : ℕ) : (low k).1 = 0 := by rw [← h]; rfl
  have e : byCoef (0, 81) (fun b => shareBlock low b * tk) = byCoef (369, 81) fun b => shareBlock low b * tk := by
    have p (b : ℕ) : (shareBlock low b).1 = 0 := by
      unfold shareBlock; split_ifs
      · simp only [wide, skip, z]; exact map_zero ofCoords
      · rw [hc]; simp only [element, wide, skip, z]; exact map_zero ofCoords
    funext k
    refine Prod.ext ?_ rfl
    simp only [byCoef, cut, Prod.fst_mul, p, zero_mul, map_zero, nth_eq, Pi.zero_apply, dite_eq_ite, ite_self]
  rw [e, ← cat_tags, recGap, recGap, ← cat_add, ← cat_add, ← cat_add, ← byCoef_add, add_zero, add_zero, add_zero]
  refine congrArg _ (congrArg _ (congrArg _ (congrArg _ (funext fun b => ?_))))
  split_ifs with c
  · rw [c, (share_parts hc).1, zero_mul, add_zero]
  · rw [recordAt_add, add_mul]
theorem keyTagged_gap (s : Vals) (tot o γ : OutputShares) (c : Twin) (τ : Vals) (h : ∀ x, x ≠ .pad → x ≠ .tagTest → γ x = c • makeGap tk v₀ τ tot x) :
    keyTagged s (o + γ) = keyTagged s o + c • recGap tk v₀ (cut (2944, 1280) (keyTagged s tot)) := by
  obtain ⟨g1, g2, g3, -⟩ := makeGap_at tk v₀ τ tot
  have held := keyHeld_gap tk v₀ _ ((h .key nofun nofun).trans (by rw [g1, smul_zero])) ((h .tieMask nofun nofun).trans (by rw [g2, smul_zero]))
    ((h .macKeys nofun nofun).trans (congrArg (c • ·) g3))
  generalize hl : cut (0, 1280) (ofQ fun k => (s k).1.valMinAbs + (s k).2) = low
  have lo : cut (0, 1280) low = low := by rw [← hl, cut_cut]; rfl
  have share : cut (2944, 1280) (keyTagged s tot) = cut (2944, 1280) (keyWithMasks tot) + low := by
    have z (y : Vals) : cut (2944, 1280) (cat (2960, 1312) 0 y) = 0 := by
      rw [show cut (2944, 1280) (cat (2960, 1312) 0 y) = cut (2944, 1280) (cut (2960, 1312) (cat (2960, 1312) 0 y)) from
        (cut_cut (2944, 1280) (2960, 1312) _).symm, cut_cat, ← cutL_apply, ← cutL_apply, map_zero, map_zero]
    simp only [keyTagged, hl]
    rw [show ∀ y, cut (2944, 1280) (cut (5912, 2608) y) = cut (2944, 1280) y from cut_cut (2944, 1280) (5912, 2608), ← cutL_apply,
      map_add, map_add, cutL_apply, cutL_apply, cutL_apply, z, add_zero, show cut (2944, 1280) low = low by rw [← lo, cut_cut]; rfl]
  rw [(aff_keyTagged s).add, share, ← (cut_recGap tk v₀ _).2, recGap_low tk v₀ _ lo, ← cutL_apply, ← map_smul, cutL_apply]
  simp only [keyTaggedLin, hl, held, tagKey_smul, tagKey_recGap]
  rw [smul_add, ← cat_smul, smul_zero, ← byCoef_up]
  simp only [mul_left_comm]
theorem curve_zero {V : Type} [AddCommGroup V] [Module Twin V] (f : ℕ) (c : ℕ → V) : curve f c 0 = c 0 := by
  rw [curve, sum_range_succ']; simp
theorem gap_sum {ρ : ℕ} (hG : G.Ok) {D : Finset (Party G)} (hD : D ⊆ G.members ρ) (hc : #D = 2 * G.f ρ + 1) (φ : OutputShares → Vals)
    (hφ : ∀ c, Deg (2 * G.f ρ) fun e => φ (curve (G.f ρ) c e)) (c : ℕ → OutputShares) (γ : OutputShares) :
    ∑ j ∈ D \ G.corrupt, weightIn D j • (φ (curve (G.f ρ) c (G.point j) + vanishing ρ j • γ) - φ (curve (G.f ρ) c (G.point j))) =
      φ (c 0 + γ) - φ (c 0) := by
  obtain ⟨z, hz⟩ := zAt_deg hG ρ
  have e (n : ℕ) : curve (G.f ρ) (fun k => c k + z k • γ) n = curve (G.f ρ) c n + zAt G ρ n • γ := by
    rw [hz]; simp only [curve, smul_add, sum_add_distrib, sum_smul, smul_assoc]
  have := through_deg ((point_injOn hG ρ).mono hD) (fun j _ => (point_le hG j).2) hc.ge
    ((hφ fun k => c k + z k • γ).sub (hφ c)) 0
  simp only [MoulinMajority.through, Pi.sub_apply, e, curve_zero, zAt_zero, one_smul] at this
  rw [← this]
  refine (sum_subset sdiff_subset fun j hj hn => ?_).trans (sum_congr rfl fun j hj => by rw [weightIn, if_pos hj, Z_eq])
  rw [Z_corrupt hG (mem_inter.2 ⟨hD hj, by_contra fun x => hn (mem_sdiff.2 ⟨hj, x⟩)⟩), zero_smul, add_zero, sub_self, smul_zero]
theorem curve_name (f : ℕ) (c : ℕ → OutputShares) (e : ℕ) (x : Output) : curve f c e x = curve f (c · x) e := by
  simp only [curve, Finset.sum_apply, Pi.smul_apply]
theorem triples_congr {o o' : OutputShares} (h : cut (48, 96) (o .tagTest) = cut (48, 96) (o' .tagTest)) : triples o = triples o' := by
  have e (k : ℕ) (hk : k < 6) : element (o .tagTest) k = element (o' .tagTest) k := by
    rw [← element_cut (n := (48, 96)) (by dsimp only; omega), h, element_cut (by dsimp only; omega)]
  simp only [triples, e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), e 5 (by decide)]
theorem claims_congr {o o' : OutputShares} (h : ∀ x ∈ [Output.key, .tieMask, .macKeys, .tagTest], o x = o' x) : tagRelations o = tagRelations o' := by
  simp only [tagRelations, keyWithMasks, triples, h .key (by simp), h .tieMask (by simp), h .macKeys (by simp), h .tagTest (by simp)]
theorem claims_sum {ρ : ℕ} (hG : G.Ok) {D : Finset (Party G)} (hD : D ⊆ G.members ρ) (hc : #D = 2 * G.f ρ + 1) (E : Party G → OutputShares) (c : ℕ → OutputShares)
    (fit : ∀ j ∈ D \ G.corrupt, ∀ x ∈ [Output.key, .tieMask, .macKeys, .tagTest], E j x = curve (G.f ρ) (c · x) (G.point j)) (γ : OutputShares) :
    ∑ j ∈ D \ G.corrupt, weightIn D j • (tagRelations (E j + vanishing ρ j • γ) - tagRelations (E j)) = tagRelations (c 0 + γ) - tagRelations (c 0) := by
  rw [← gap_sum hG hD hc tagRelations tagClaims_deg c γ]
  refine sum_congr rfl fun j hj => congrArg _ (congrArg₂ _ (claims_congr fun x hx => ?_) (claims_congr fun x hx => ?_))
  · rw [Pi.add_apply, Pi.add_apply, fit j hj x hx, curve_name]
  · rw [fit j hj x hx, curve_name]
theorem triples_sum {ρ : ℕ} (hG : G.Ok) {D : Finset (Party G)} (hD : D ⊆ G.members ρ) (hc : #D = 2 * G.f ρ + 1) (E : Party G → OutputShares) (c : ℕ → Vals)
    (fit : ∀ j ∈ D \ G.corrupt, cut (48, 96) (E j .tagTest) = curve (G.f ρ) c (G.point j)) (τ : Vals) :
    ∑ j ∈ D \ G.corrupt, weightIn D j • (triples (E j + vanishing ρ j • (Pi.single .tagTest τ : OutputShares)) - triples (E j)) =
      triples (Pi.single .tagTest (c 0 + τ)) - triples (Pi.single .tagTest (c 0)) := by
  rw [Pi.single_add, ← gap_sum hG hD hc triples triples_deg (fun k => Pi.single .tagTest (c k)) (Pi.single .tagTest τ)]
  refine sum_congr rfl fun j hj => ?_
  have e : cut (48, 96) (E j .tagTest) = cut (48, 96) (curve (G.f ρ) (fun k => (Pi.single .tagTest (c k) : OutputShares)) (G.point j) .tagTest) := by
    rw [curve_name]; simp only [Pi.single_eq_same]
    rw [← fit j hj, cut_cut, min_self, min_self]
  refine congrArg _ (congrArg₂ _ (triples_congr ?_) (triples_congr e))
  rw [Pi.add_apply, Pi.add_apply, ← cutL_apply, map_add, cutL_apply, e, ← cutL_apply, ← map_add, cutL_apply]

theorem tagGap_cut (y : Vals) : tagGap r (cut (5912, 2608) y) = tagGap r y := by
  obtain ⟨h1, h2, h3⟩ := parts_cut y
  rw [tagGap, tagGap, h2, weighedBy_congr h3, funext h1]
theorem xOf_eq (e : Vals) : xOf tk v₀ v e r = wide (skip (5912, 2608) e) + tagGap r (v + recGap tk v₀ v + e) := by
  rw [tagGap_eq]; rfl
theorem x_eq (hv : cut (2944, 1280) v = v) {x : OutputShares → Vals} {tot : OutputShares} {s N : Vals} {mo : Elt → OutputShares → Vals} (hx : cut (5912, 2608) (x tot) = x tot)
    (h : ∀ k ∈ [0, 1, 4], element (tot .tagTest) k = element N k) :
    let l := entryKey x mo r tot; let A := tk + element N 0; let B := r * v₀ + element N 1
    let B' := element N 4 + element l 0 * (r * v₀) + element l 1 * tk + A * B - combineBy r (tagAt (recGap tk v₀ v))
    wide (entryGap x s r l tot) + B' = xOf tk v₀ v (errors (x tot) v (element (tot .tagTest) 2 + element s 0)) r := by
  intro l A B B'
  have e : tagGap r (v + recGap tk v₀ v + errors (x tot) v (element (tot .tagTest) 2 + element s 0)) = tagGap r (x tot + recGap tk v₀ v) := by
    rw [← tagGap_cut, ← tagGap_cut r (x tot + _), errors, ← cutL_apply, map_add, cutL_apply _ (cat _ _ _), cut_cat, ← cutL_apply, ← map_add,
      cutL_apply, show v + recGap tk v₀ v + (x tot - v) = x tot + recGap tk v₀ v by abel]
  have g : tagGap r (x tot + recGap tk v₀ v) = (tagKey (x tot) + tk) * (combineBy r (shareBlock (x tot)) + r * v₀) -
      (combineBy r (tagAt (x tot)) + combineBy r (tagAt (recGap tk v₀ v))) := by
    rw [tagGap, tagKey_add, tagKey_recGap, funext (recordAt_add _ _), funext (tagAt_add _ _), weighedBy_add, weighedBy_add,
      (reads_recGap tk v₀ r v).2]
  rw [xOf_eq, e, g, errors, skip_cat, wide_narrow, entryGap_true x s tot (entryKey_zero x mo tot) (entryKey_one x mo tot), triples_zero,
    tagGap]
  simp only [B', A, B, l, entryKey_zero, entryKey_one, h 0 (by simp), h 1 (by simp), h 4 (by simp)]
  ring
theorem xOf_errors (hv : cut (2944, 1280) v = v) (e : Vals) : xOf tk v₀ v e r = wide (skip (5912, 2608) e) + combineBy r fun b =>
    tk * shareBlock e b + tagKey e * (if b = 0 then v₀ else shareBlock v b) + tagKey e * shareBlock e b - tagAt e b := by
  obtain ⟨h0, h1, -⟩ := share_parts hv
  rw [xOf_eq, TrueTags.gap_add (tagged_recGap tk v₀ v hv), tagKey_add, h1, zero_add, tagKey_recGap]
  refine congrArg (_ + combineBy r ·) (funext fun b => ?_)
  rw [recordAt_add, recordAt_recGap]
  split_ifs with c
  · rw [c, h0, zero_add]
  · rw [add_zero]
theorem wide_skip_zero (n : ℕ × ℕ) (e : Vals) : ((∀ k, (e k).1 = 0) → (wide (skip n e)).1 = 0) ∧
    ((∀ k, (e k).2 = 0) → (wide (skip n e)).2 = 0) :=
  ⟨fun z => by simp only [wide, skip, z]; exact map_zero ofCoords, fun z => by simp only [wide, skip, z]; exact map_zero coordsq.symm⟩
theorem weighedBy_zero (y : ℕ → Elt) : ((∀ b < 369, (y b).1 = 0) → (combineBy r y).1 = 0) ∧ ((∀ b < 81, (y b).2 = 0) → (combineBy r y).2 = 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp only [combineBy] <;>
    exact sum_eq_zero fun b hb => by rw [h b (mem_range.1 hb), mul_zero]
theorem x_clean (hv : cut (2944, 1280) v = v) (e : Vals) : (¬ Dirty4 e → (xOf tk v₀ v e r).1 = 0) ∧ (¬ Dirty8 e → (xOf tk v₀ v e r).2 = 0) := by
  rw [xOf_errors tk v₀ r v hv]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have z (k : ℕ) : (e k).1 = 0 := by_contra fun c => h ⟨k, c⟩
    obtain ⟨h1, h2, h3⟩ := (record_zero_fst e).1 fun k _ => z k
    rw [Prod.fst_add, (wide_skip_zero _ e).1 z, zero_add]
    exact (weighedBy_zero r _).1 fun b hb => by
      simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_mul, h1 b hb, h2, h3 b hb, mul_zero, zero_mul, add_zero, sub_zero]
  · have z (k : ℕ) : (e k).2 = 0 := by_contra fun c => h ⟨k, c⟩
    obtain ⟨h1, h2, h3⟩ := (record_zero_snd e).1 fun k _ => z k
    rw [Prod.snd_add, (wide_skip_zero _ e).2 z, zero_add]
    exact (weighedBy_zero r _).2 fun b hb => by
      simp only [Prod.snd_sub, Prod.snd_add, Prod.snd_mul, h1 b hb, h2, h3 b hb, mul_zero, zero_mul, add_zero, sub_zero]
theorem xOf_affine (hv : cut (2944, 1280) v = v) (e : Vals) : let B := combineBy r (shareBlock e)
    xOf tk v₀ v e r = wide (skip (5912, 2608) e) - combineBy r (tagAt e) + tagKey e * (combineBy r (shareBlock v) + B) +
      tk * B + v₀ * (tagKey e * r) := by
  have p : (fun b => if b = 0 then v₀ else shareBlock v b) = fun b => shareBlock v b + shareBlock (recGap tk v₀ v) b := funext fun b => by
    rw [recordAt_recGap]; split_ifs with c
    exacts [by rw [c, (share_parts hv).1, zero_add], (add_zero _).symm]
  intro B
  rw [xOf_errors tk v₀ r v hv, weighedBy_sub, weighedBy_add, weighedBy_add, weighedBy_mul, weighedBy_mul, weighedBy_mul, p,
    weighedBy_add, (reads_recGap tk v₀ r v).2]
  ring
end MoulinHelped.Adaptive.Tags
