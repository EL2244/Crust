import MoulinHelped.Proof.Fast.AlgTag
import MoulinHelped.Proof.Fast.AlgTerms
import MoulinHelped.Witness.Fast.KeyHeard
import MoulinHelped.Witness.Runs.ReqPlan
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped MoulinHelped.Witness Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

def Same (o o' : OutputShares) : Prop := keyWithMasks o = keyWithMasks o' ∧ o .tagTest = o' .tagTest
section
variable {o o' : OutputShares} (h : Same o o')
include h
theorem tagClaims_same : tagRelations o = tagRelations o' := by simp only [tagRelations, triples, h.1, h.2]
theorem keyTagged_same (r : Vals) : keyTagged r o = keyTagged r o' := by simp only [keyTagged, h.1]
theorem entryCoin_same (n : ℕ) : entryCoin n o = entryCoin n o' := by simp only [entryCoin, h.2]
theorem entryKey_same (r : Vals) (y : Kp × Kq) : entryKey (keyTagged r) 0 y o = entryKey (keyTagged r) 0 y o' := by
  simp only [entryKey, keyTagged_same h, h.2, Pi.zero_apply]
theorem entryGap_same (r s l : Vals) (y : Kp × Kq) : entryGap (keyTagged r) s y l o = entryGap (keyTagged r) s y l o' := by
  simp only [entryGap, keyTagged_same h, h.2]
theorem entryTest_same (s : Vals) (y : Kp × Kq) : entryTest s y o = entryTest s y o' := by simp only [entryTest, h.2]
end

def tagCurve (K Mb Gd Ts : ℕ → Vals) (m : ℕ) : OutputShares := fun x => match x with
  | .key => K m | .tieMask => Mb m | .macKeys => Gd m | .tagTest => Ts m | _ => 0
theorem curve_apply (f : ℕ) (c : ℕ → OutputShares) (e : ℕ) (x : Output) : curve f c e x = curve f (fun m => c m x) e := by
  simp [curve, Finset.sum_apply]
theorem same_curve {f : ℕ} {K Mb Gd Ts : ℕ → Vals} {o : OutputShares} {e : ℕ} (hK : o .key = curve f K e) (hM : o .tieMask = curve f Mb e)
    (hG : o .macKeys = curve f Gd e) (hT : o .tagTest = curve f Ts e) : Same o (curve f (tagCurve K Mb Gd Ts) e) := by
  refine ⟨?_, ?_⟩
  · simp only [keyWithMasks, curve_apply, tagCurve, hK, hM, hG]
  · rw [curve_apply]; exact hT

theorem skip_cut_cat (A B P : Vals) :
    skip (1301, 1301) (cut (4269, 2629) (cat (1301, 1301) A B + P)) = cut (2968, 1328) (B + skip (1301, 1301) P) := by
  funext k
  simp only [skip, cut, cat, Pi.add_apply]
  ext <;> dsimp only <;> split_ifs <;> first | omega | simp
theorem cut_tagClaims (o : OutputShares) : cut (2968, 1328) (tagRelations o) = tagRelations o :=
  cut_cat_wide (n := (2952, 1296)) (m := (16, 32)) _ (cut_triples o)

variable (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (D₀ : Transcript G)

theorem heard_zero_tag (j : Party G) (hk : t.slots = 0) : (heardAt g t S own (keyQ t D₀) 0 j).1.sum = ∑ i ∈ t.dealers.toFinset,
    cut (4269, 2629) (cat (1301, 1301) (((1, -1) : Twin) • (weightIn t.dealers.toFinset i • movedValues (own i) - own i .wideMask))
      (weightIn t.dealers.toFinset i • tagRelations (own i)) + own i .pad) := by
  simp only [heardAt, lateView, honest, formReply, if_pos hk]
  rfl

theorem tag_sum (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) (hk : t.slots = 0) {C : ℕ → OutputShares}
    (hC : ∀ i ∈ t.parties, Same (own i) (curve t.f C (G.point i))) (hpad : ∑ j ∈ t.dealers.toFinset, own j .pad = 0) (j : Party G) :
    skip (1301, 1301) (heardAt g t S own (keyQ t D₀) 0 j).1.sum = tagRelations (C 0) := by
  have hsub := dealers_subset t
  have hsum : ∑ i ∈ t.dealers.toFinset, weightIn t.dealers.toFinset i • tagRelations (own i) = tagRelations (C 0) := by
    rw [← curve_nought t.f C, ← sum_weightIn_deg hG (hsub.trans ht.1) (by rw [(dealers_card hG ht).1]; exact dealers_ge hG ht hn)
      (tagClaims_deg (f := t.f) C)]
    exact sum_congr rfl fun i hi => by rw [tagClaims_same (hC i (hsub hi))]
  have hp : ∑ i ∈ t.dealers.toFinset, skip (1301, 1301) (own i .pad) = 0 := by
    simp only [← skipL_apply]; rw [← map_sum, hpad, map_zero]
  rw [heard_zero_tag g t S own D₀ j hk, ← skipL_apply, map_sum]
  simp only [skipL_apply]
  simp only [skip_cut_cat]
  simp only [← cutL_apply]
  rw [← map_sum, Finset.sum_add_distrib, hsum, hp, add_zero, cutL_apply, cut_tagClaims]

theorem fit_congr {ι V : Type} [AddCommGroup V] [Module Twin V] (x : ι → ℕ) (s : Finset ι) (f : ℕ) {l l' : ι → V}
    (h : ∀ j ∈ s, l j = l' j) : fit x s f l = fit x s f l' := by
  have e : (fun c => ∀ j ∈ s, l j = curve f c (x j)) = fun c => ∀ j ∈ s, l' j = curve f c (x j) :=
    funext fun c => propext ⟨fun hc j hj => (h j hj).symm.trans (hc j hj), fun hc j hj => (h j hj).trans (hc j hj)⟩
  unfold fit; simp only [e]

theorem fit_aff (hG : G.Ok) (ht : t.Ok) {C : ℕ → OutputShares} (hC : ∀ i ∈ t.parties, Same (own i) (curve t.f C (G.point i)))
    {F L : OutputShares → Vals} (hF : Aff F L) (hs : ∀ o o', Same o o' → F o = F o') {l : Party G → Vals}
    (hl : ∀ i ∈ t.parties, l i = F (own i)) : ∃ c, fit G.point t.parties t.f l = some c ∧ c 0 = F (C 0) := by
  have hinj : Set.InjOn G.point (t.parties : Set (Party G)) := ((hG.2 t.committee).1.injOn).mono fun a ha => ht.1 ha
  have hcard : t.f + 1 ≤ #t.parties := by
    have := card_le_card (dealers_subset t)
    rw [List.toFinset_card_of_nodup (dealers_nodup t)] at this; have := dealers_gt hG ht; omega
  have hcur : ∀ i ∈ t.parties, l i = curve t.f (fun k => if k = 0 then F (C 0) else L (C k)) (G.point i) := fun i hi => by
    rw [hl i hi, hs _ _ (hC i hi), hF.curve]
  obtain ⟨c, hc⟩ := fit_of_curve hcur
  exact ⟨c, hc, by simpa using fit_unique hinj (fun a _ => (hG.1 a).2) hcard hc hcur 0 (Nat.zero_le _)⟩

theorem degree_true (ht : t.Ok) (hn : t.receivers = ∅) : t.degree true = t.f := by
  cases t with
  | keygen ρ => rfl
  | batch S k K => rfl
  | reshare S k ρ => exact absurd hn (Finset.nonempty_iff_ne_empty.1 ht.2.2.2.2.2)

theorem tag_goes (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) (hk : t.slots = 0) (hz : ZeroKeep t own) {c1 c3 : ℕ → Vals}
    {oa : Party G → ℕ → Vals} (h1 : ∀ i, fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 1 i).2 = some c1)
    (ha : ∀ i, fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 2 i).2 = some (oa i))
    (h3 : ∀ i, fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 3 i).2 = some c3)
    (hreq : ∀ i, KeyReq g t D₀ c1 c3 (heardAt g t S own (keyQ t D₀) 0 i).1) :
    ∃ c4 c5 c6 c7, ∀ j, TagFits g t S own D₀ j c4 c5 c6 c7 := by
  have hte : t.testers = t.parties := if_pos hn
  have hdg := degree_true t ht hn
  obtain ⟨K, hK, -⟩ := hz.key
  obtain ⟨Mb, hMb, -⟩ := hz.mb
  obtain ⟨Gd, hGd, -⟩ := hz.guard
  obtain ⟨Ts, hTs, -⟩ := hz.test
  set C := tagCurve K Mb Gd Ts
  have hC : ∀ i ∈ t.parties, Same (own i) (curve t.f C (G.point i)) := fun i hi => same_curve (hK i hi) (hMb i hi) (hGd i hi) (hTs i hi)
  have hwalk (n : ℕ) (i : Party G) : lq g t S own (keyQ t D₀) n i =
      (walkLog g (keyQ t D₀ i) ((List.range n).map fun m => heardAt g t S own (keyQ t D₀) m i)).2 := by
    show (lateAt g t S own (keyQ t D₀) n i).2 = _; rw [lateAt_walk]
  have e0 (i j : Party G) : heardAt g t S own (keyQ t D₀) 0 i = heardAt g t S own (keyQ t D₀) 0 j :=
    heard_same g t S own _ 0 (not_spread_key g t S own D₀ 0 rfl) i j
  obtain ⟨i₀⟩ : Nonempty (Party G) := ⟨(ht.2.1.choose)⟩
  set R := (heardAt g t S own (keyQ t D₀) 0 i₀).1.sum
  have hR (i : Party G) : (heardAt g t S own (keyQ t D₀) 0 i).1.sum = R := by rw [e0 i i₀]
  have hts : skip (1301, 1301) R = tagRelations (C 0) := tag_sum g t S own D₀ hG ht hn hk hC hz.pad i₀
  have l4 (j : Party G) : ∀ i ∈ t.parties, (heardAt g t S own (keyQ t D₀) 4 j).2 i = entryCoin 6 (own i) := fun i hi => by
    refine (heard_of_fly g t D₀ S own 4 (fun i o => if i ∈ t.testers then entryCoin 6 o else 0) (fun i => ?_) j i hi).trans
      (by rw [hte, if_pos hi])
    rw [hwalk]; exact walk_four_list g t D₀ i _ _ _ _ (h1 i) (ha i) (h3 i) (hreq i)
  obtain ⟨c4, hf4, hv4⟩ := fit_aff t own hG ht hC (lin_entryCoin 6).aff (fun _ _ h => entryCoin_same h 6) (l4 i₀)
  have h4 (j : Party G) : fit G.point t.testers (t.degree true) (heardAt g t S own (keyQ t D₀) 4 j).2 = some c4 := by
    rw [hte, hdg, ← hf4]; exact fit_congr _ _ _ (fun i hi => (l4 j i hi).trans (l4 i₀ i hi).symm)
  have l5 (j : Party G) : ∀ i ∈ t.parties, (heardAt g t S own (keyQ t D₀) 5 j).2 i = entryKey (keyTagged R) 0 (wide (c4 0)) (own i) :=
    fun i hi => by
      refine (heard_of_fly g t D₀ S own 5 (fun i o => if i ∈ t.testers then
        entryKey (keyTagged (heardAt g t S own (keyQ t D₀) 0 i).1.sum) 0 (wide (c4 0)) o else 0) (fun i => ?_) j i hi).trans
        (by rw [hte, if_pos hi, hR])
      rw [hwalk]; exact walk_five_list g t D₀ i _ _ _ _ (h1 i) (ha i) (h3 i) (hreq i) _ (h4 i)
  obtain ⟨c5, hf5, hv5⟩ := fit_aff t own hG ht hC (aff_entryKey (aff_keyTagged R) ⟨Lin.zero', fun _ => by simp⟩)
    (fun _ _ h => entryKey_same h R _) (l5 i₀)
  have h5 (j : Party G) : fit G.point t.testers (t.degree true) (heardAt g t S own (keyQ t D₀) 5 j).2 = some c5 := by
    rw [hte, hdg, ← hf5]; exact fit_congr _ _ _ (fun i hi => (l5 j i hi).trans (l5 i₀ i hi).symm)
  set s := skip (4253, 2597) R
  have l6 (j : Party G) : ∀ i ∈ t.parties, (heardAt g t S own (keyQ t D₀) 6 j).2 i =
      entryGap (keyTagged R) s (wide (c4 0)) (c5 0) (own i) := fun i hi => by
    refine (heard_of_fly g t D₀ S own 6 (fun i o => if i ∈ t.testers then entryGap (keyTagged (heardAt g t S own (keyQ t D₀) 0 i).1.sum)
      (skip (4253, 2597) (heardAt g t S own (keyQ t D₀) 0 i).1.sum) (wide (c4 0)) (c5 0) o else 0) (fun i => ?_) j i hi).trans
      (by rw [hte, if_pos hi, hR])
    rw [hwalk]; exact walk_six_list g t D₀ i _ _ _ _ (h1 i) (ha i) (h3 i) (hreq i) _ _ (h4 i) (h5 i)
  obtain ⟨c6, hf6, hv6⟩ := fit_aff t own hG ht hC (aff_entryGap (aff_keyTagged R) s (c5 0))
    (fun _ _ h => entryGap_same h R s (c5 0) _) (l6 i₀)
  have h6 (j : Party G) : fit G.point t.testers (t.degree true) (heardAt g t S own (keyQ t D₀) 6 j).2 = some c6 := by
    rw [hte, hdg, ← hf6]; exact fit_congr _ _ _ (fun i hi => (l6 j i hi).trans (l6 i₀ i hi).symm)
  have htrue : TrueTags (keyTagged R (C 0)) := by
    have := (keyTagged_parts R (C 0)).2.2
    rw [hts, sub_self, show cut (2952, 1296) (0 : Vals) = 0 from map_zero (cutL _), neg_zero] at this
    exact this
  have hs : s = triples (C 0) := by
    rw [show s = skip (2952, 1296) (skip (1301, 1301) R) by rw [skip_skip]; rfl, hts, tagRelations, skip_cat]
  have hy : wide (c6 0) = 0 - element (C 0 .tagTest) 4 := by
    rw [hv6, entryGap_true (keyTagged R) s (C 0) (by rw [hv5]; exact entryKey_zero _ _ _)
      (by rw [hv5]; exact entryKey_one _ _ _), htrue.gap, hs, sub_self]
    ring
  have l7 (j : Party G) : ∀ i ∈ t.parties, (heardAt g t S own (keyQ t D₀) 7 j).2 i = entryTest s (wide (c6 0)) (own i) := fun i hi => by
    refine (heard_of_fly g t D₀ S own 7 (fun i o => if i ∈ t.testers then
      entryTest (skip (4253, 2597) (heardAt g t S own (keyQ t D₀) 0 i).1.sum) (wide (c6 0)) o else 0) (fun i => ?_) j i hi).trans
      (by rw [hte, if_pos hi, hR])
    rw [hwalk]; exact walk_seven_list g t D₀ i _ _ _ _ (h1 i) (ha i) (h3 i) (hreq i) _ _ _ (h4 i) (h5 i) (h6 i)
  obtain ⟨c7, hf7, hv7⟩ := fit_aff t own hG ht hC (aff_entryTest s (wide (c6 0))) (fun _ _ h => entryTest_same h s _) (l7 i₀)
  have h7 (j : Party G) : fit G.point t.testers (t.degree true) (heardAt g t S own (keyQ t D₀) 7 j).2 = some c7 := by
    rw [hte, hdg, ← hf7]; exact fit_congr _ _ _ (fun i hi => (l7 j i hi).trans (l7 i₀ i hi).symm)
  refine ⟨c4, c5, c6, c7, fun j => ⟨h4 j, h5 j, h6 j, h7 j, ?_⟩⟩
  rw [hv7, hy, entryTest_true s (C 0) 0, hs, sub_self, mul_zero, zero_add]
end MoulinHelped.Fast.Witness
