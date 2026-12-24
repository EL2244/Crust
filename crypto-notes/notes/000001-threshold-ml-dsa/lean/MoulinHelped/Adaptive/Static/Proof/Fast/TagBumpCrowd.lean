-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagBumpCrowd`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TagBlindBase
import MoulinHelped.Adaptive.Static.Proof.Fast.TagBumpLaws
import MoulinHelped.Adaptive.Static.Proof.Simulation.Lin
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Hand
variable {G : Setup} {g : Oracles} {s : State G} {C : Crowd G} {i j : Party G} {d : Transcript G} {k k' : ℕ} {e : Vals} {o : OutputShares} {c : Twin}

structure Free (C : Crowd G) (k : ℕ) (e : Vals) : Prop where
  coin : 3 ≤ k → element e C.coinAt = 0
  key : 4 ≤ k → element e 0 = 0 ∧ element e 1 = 0 ∧ (C.t.receivers ≠ ∅ → fitSum (5960, 2704) C.r (cat (5912, 2608) 0 e) = 0)
  gap : 5 ≤ k → element e 2 = 0 ∧ element e 4 = 0

theorem testers_sub (t : Task G) : t.testers ⊆ t.parties ∪ t.receivers := by
  unfold Task.testers; split_ifs
  exacts [subset_union_left, subset_union_right]
theorem seat_turned (ok : C.t.Ok) (h : j ∈ C.t.parties ∪ C.t.receivers) : (turned e C).E j = C.E j + lump C.t e j :=
  congrArg (C.E j + ·) (fill_bump ok h e)
theorem turned_tester (ok : C.t.Ok) (T : Tests C) (h : j ∈ C.t.testers) :
    (turned e C).E j = C.E j + Pi.single .tagTest (vanishing (land C.t) j • e) := by rw [seat_turned ok (testers_sub _ h), lump_test T h]
theorem totT_turned (hG : G.Ok) (ok : C.t.Ok) (T : Tests C) : (turned e C).totT = C.totT + Pi.single .tagTest e := by
  have hon := honest_testers hG ok T
  obtain ⟨h1, h2⟩ := testers_land ok T
  funext x
  have : (turned e C).totT x = secretOf C.t.testers (C.t.degree true) (C.E + fun j => vanishing (land C.t) j • (Pi.single .tagTest e : OutputShares)) x :=
    total_congr fun j hj => by rw [turned_tester ok T (mem_sdiff.1 hj).1, Pi.add_apply C.E, ← Pi.single_smul]
  rw [this, total_add, Crowd.totT, h2, total_Z hG h1.subset (h2 ▸ hon)]
theorem tot_turned (ok : C.t.Ok) {x : Output} (hx : x ≠ .tagTest) : (turned e C).tot x = C.tot x :=
  total_congr fun j hj => by rw [seat_turned ok (mem_union_left _ (mem_sdiff.1 hj).1), Pi.add_apply, lump_ne _ _ _ hx, add_zero]

theorem single_at {x : Output} (hx : x ≠ .tagTest) (v : Vals) (o : OutputShares) : (o + Pi.single .tagTest v : OutputShares) x = o x := by
  rw [Pi.add_apply, Pi.single_eq_of_ne hx, add_zero]
theorem record_single (v : Vals) : C.record d (o + Pi.single .tagTest v) = C.record d o := by
  unfold Crowd.record
  generalize C.t = t; cases t
  case reshare => simp only [handShare, single_at (x := .keyMask) nofun]
  all_goals simp only [keyTagged, keyWithMasks, single_at (x := .key) nofun, single_at (x := .tieMask) nofun, single_at (x := .macKeys) nofun]
theorem test_at (k : ℕ) : element ((o + Pi.single .tagTest (c • e) : OutputShares) .tagTest) k = element (o .tagTest) k + up c * element e k := by
  rw [Pi.add_apply, Pi.single_eq_same, MoulinHelped.Adaptive.element_add, element_smul]
theorem more_test (ok : C.t.Ok) {r} (h : C.t.receivers ≠ ∅ → fitSum (5960, 2704) r (cat (5912, 2608) 0 e) = 0) :
    C.more r (o + Pi.single .tagTest (c • e)) = C.more r o := by
  unfold Crowd.more
  generalize C.t = t at h ok; cases t
  case reshare =>
    show handFit _ _ = handFit _ _
    have : cat (5912, 2608) (o .keyMask) (o .tagTest + c • e) = cat (5912, 2608) (o .keyMask) (o .tagTest) + c • cat (5912, 2608) 0 e := by
      rw [← cat_smul, ← cat_add, smul_zero, add_zero]
    rw [handFit, handFit, single_at (x := .keyMask) nofun, Pi.add_apply, Pi.single_eq_same, this, ← fitSumL_apply, map_add, map_smul,
      fitSumL_apply, fitSumL_apply, h ok.2.2.2.2.2.ne_empty, smul_zero, add_zero]
  all_goals rfl
theorem entry_free (ok : C.t.Ok) (F : Free C k e) (h2 : 2 ≤ k') (h : k' < k) (h5 : k ≤ 5) :
    C.entry d k' (o + Pi.single .tagTest (c • e)) = C.entry d k' o := by
  obtain rfl | rfl | rfl : k' = 2 ∨ k' = 3 ∨ k' = 4 := by omega
  · simp only [Crowd.entry, entryCoin, test_at, F.coin h, mul_zero, add_zero]
  · obtain ⟨h0, h1, h6⟩ := F.key h
    simp only [Crowd.entry, entryKey, test_at, h0, h1, mul_zero, add_zero, record_single, more_test ok h6]
  · obtain ⟨h0, h1, -⟩ := F.key h.le
    obtain ⟨h2, h4⟩ := F.gap h
    simp only [Crowd.entry, entryGap, test_at, h0, h1, h2, h4, mul_zero, add_zero, record_single]

section
variable (E : Party G → OutputShares)
def onE (C : Crowd G) : Crowd G := { C with E := E }
theorem t_onE : (onE E C).t = C.t := rfl
theorem record_onE : (onE E C).record d = C.record d := rfl
theorem sums_onE : (onE E C).sums d = C.sums d := rfl
theorem more_onE : (onE E C).more = C.more := rfl
theorem keyNo_onE : (onE E C).keyNo = C.keyNo := rfl
theorem coinAt_onE : (onE E C).coinAt = C.coinAt := rfl
theorem values_onE : (onE E C).r = wide (C.entry d 2 (onE E C).totT) ∧ ((onE E C).r = C.r → (onE E C).l d = C.entry d 3 (onE E C).totT) ∧
    ((onE E C).r = C.r → (onE E C).l d = C.l d → (onE E C).y d = wide (C.entry d 4 (onE E C).totT)) :=
  ⟨by rw [Crowd.r, coinAt_onE, Crowd.entry], fun h => by rw [Crowd.l, h, record_onE, more_onE, Crowd.entry],
    fun h h' => by rw [Crowd.y, h, h', record_onE, sums_onE, Crowd.entry]⟩
theorem entry_onE (h2 : 2 ≤ k) (h5 : k ≤ 5) (hr : 3 ≤ k → (onE E C).r = C.r) (hl : 4 ≤ k → (onE E C).l d = C.l d)
    (hy : 5 ≤ k → (onE E C).y d = C.y d) : (onE E C).entry d k = C.entry d k ∧ (onE E C).testing i d k = C.testing i d k := by
  obtain rfl | rfl | rfl | rfl : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  · exact ⟨by rw [Crowd.entry, Crowd.entry, coinAt_onE],
      by rw [Crowd.testing, Crowd.testing, t_onE, keyNo_onE, coinAt_onE, record_onE, sums_onE, more_onE]⟩
  · exact ⟨by rw [Crowd.entry, Crowd.entry, hr le_rfl, record_onE, more_onE],
      by rw [Crowd.testing, Crowd.testing, hr le_rfl, t_onE, keyNo_onE, record_onE, sums_onE, more_onE]⟩
  · exact ⟨by rw [Crowd.entry, Crowd.entry, hr (by decide), hl le_rfl, record_onE, sums_onE],
      by rw [Crowd.testing, Crowd.testing, hr (by decide), hl le_rfl, t_onE, keyNo_onE, record_onE, sums_onE]⟩
  · exact ⟨by show entryTest ((onE E C).sums d) ((onE E C).y d) = entryTest (C.sums d) (C.y d); rw [hy le_rfl, sums_onE],
      by rw [Crowd.testing, Crowd.testing, hy le_rfl, t_onE, keyNo_onE, record_onE, sums_onE]⟩
variable (tot : ∀ x, x ≠ .tagTest → (onE E C).tot x = C.tot x)
include tot
theorem key_onE : (onE E C).ω = C.ω ∧ (onE E C).W g = C.W g ∧ (onE E C).Tz g = C.Tz g ∧
    keyMore (C.W g) (onE E C).tot = keyMore (C.W g) C.tot ∧ (onE E C).writes g = C.writes g := by
  have ω : (onE E C).ω = C.ω := funext fun l => congrArg (fun v : Vals => (v l).1) (tot .seedCoin nofun)
  have W : (onE E C).W g = C.W g := by rw [Crowd.W, Crowd.W, ω, show (onE E C).rid = C.rid from rfl]
  have Tz : (onE E C).Tz g = C.Tz g := by
    rw [Crowd.Tz, Crowd.Tz, Crowd.A, Crowd.A, ω, publicVectorShares, publicVectorShares, tot .key nofun, tot .quotient nofun]
  refine ⟨ω, W, Tz, ?_, ?_⟩
  · have : movedValues (onE E C).tot = movedValues C.tot := by unfold movedValues; rw [tot .key nofun, tot .tieMask nofun]
    rw [keyMore, keyMore, this, tot .testBits nofun]
  · have : (onE E C).made g = C.made g := by
      rw [Crowd.made, Crowd.made, ω, Tz, t_onE, show (onE E C).no = C.no from rfl, show (onE E C).of = C.of from rfl]
    unfold Crowd.writes; rw [this, t_onE, show (onE E C).moved = C.moved from rfl]
theorem flow_onE (T : Tests C) (h5 : k ≤ 5) (te : ∀ k', 2 ≤ k' → k' ≤ k → (onE E C).testing i d k' = C.testing i d k')
    (h : C.at d ≤ C.lag k) : (onE E C).flow g i d = C.flow g i d := by
  obtain ⟨ω, W, Tz, mo, wr⟩ := key_onE (g := g) E tot
  have en : (onE E C).ending g d = C.ending g d := by
    rw [Crowd.ending, Crowd.ending, wr, record_onE, show (onE E C).stores = C.stores from rfl]
  have at' : (onE E C).at d = C.at d := rfl
  have no : (onE E C).no = C.no := rfl
  have rep : (onE E C).rep d 1 = C.rep d 1 := rfl
  rcases ht : C.t with ρ | _ | ⟨S, key, ρ⟩
  · rw [Crowd.flow_make ht, Crowd.flow_make (C := onE E C) ht, at', ω, W, Tz, mo, tot .seedCoin nofun, en, wr, no, rep, t_onE,
      show (onE E C).of = C.of from rfl, show (onE E C).rid = C.rid from rfl]
    rw [Crowd.lag_make ht] at h
    refine congrArg noPool ?_
    split
    iterate 6 with_reducible rfl
    rename_i h0 h1 h2 h3 h4 _
    rw [te (C.at d - 2) (by have : C.at d ≠ 0 := h0; have : C.at d ≠ 1 := h1; have : C.at d ≠ 2 := h2; have : C.at d ≠ 3 := h3; omega) (by omega)]
  · exact absurd (by rw [ht]) T
  · rw [Crowd.flow_hand ht, Crowd.flow_hand (C := onE E C) ht, at', en, wr, no, rep, t_onE]
    rw [Crowd.lag_hand ht] at h
    refine congrArg noPool ?_
    split
    iterate 3 with_reducible rfl
    rename_i h0 h1 _
    have : C.at d ≠ 0 := h0
    rw [te (C.at d + 1) (by omega) (by omega)]
end

variable (hG : G.Ok) (ok : C.t.Ok) (T : Tests C) (F : Free C k e) (h5 : k ≤ 5)
include hG ok T F h5
theorem total_free (h2 : 2 ≤ k') (h : k' < k) : C.entry d k' (turned e C).totT = C.entry d k' C.totT := by
  rw [totT_turned hG ok T, ← one_smul Twin e, entry_free ok F h2 h h5]
theorem r_turned (h : 3 ≤ k) : (turned e C).r = C.r :=
  (values_onE (d := C.base) _).1.trans (congrArg wide (total_free hG ok T F h5 le_rfl h))
theorem l_turned (h : 4 ≤ k) : (turned e C).l d = C.l d :=
  ((values_onE _).2.1 (r_turned hG ok T F h5 (by omega))).trans (total_free (k' := 3) hG ok T F h5 (by decide) h)
theorem y_turned (h : 5 ≤ k) : (turned e C).y d = C.y d :=
  ((values_onE _).2.2 (r_turned hG ok T F h5 (by omega)) (l_turned hG ok T F h5 (by omega))).trans
    (congrArg wide (total_free (k' := 4) hG ok T F h5 (by decide) h))
theorem entry_turned (h2 : 2 ≤ k') (h : k' ≤ k) : (turned e C).entry d k' = C.entry d k' ∧ (turned e C).testing i d k' = C.testing i d k' :=
  entry_onE _ h2 (h.trans h5) (fun a => r_turned hG ok T F h5 (a.trans h)) (fun a => l_turned hG ok T F h5 (a.trans h))
    fun a => y_turned hG ok T F h5 (a.trans h)
theorem flow_free (h : C.at d ≤ C.lag k) : (turned e C).flow g i d = C.flow g i d :=
  flow_onE _ (fun _ hx => tot_turned ok hx) T h5 (fun _ a b => (entry_turned hG ok T F h5 a b).2) h
theorem reached_free (h : C.at d ≤ C.lag k) {s' : State G} (tags : s.tags ⊆ s'.tags) (r : s.Reached C i d) : s'.Reached (turned e C) i d := by
  refine ⟨r.under, r.seat, r.tries, fun n hn j hj => (r.vouched n hn j hj).imp fun _ x => ⟨tags x.1, x.2⟩, fun k' hk' hb lt => ?_, r.long⟩
  obtain ⟨h1, c, hc⟩ := r.rows k' hk' hb lt
  have h2 := (mem_Icc.1 hk').1
  have lt₀ : C.lag k' < C.at d := lt
  have lt' : k' < k := by_contra fun n => absurd (lt₀.trans_le h) (not_lt.2 ((lag_bounds k).2 k' (not_lt.1 n)))
  refine ⟨h1, c, fun j hj => ?_⟩
  rw [(entry_turned (i := i) hG ok T F h5 h2 lt'.le).1, turned_tester ok T (mem_sdiff.1 hj).1, entry_free ok F h2 lt' h5]
  exact hc j hj
end MoulinHelped.Adaptive.Tags
