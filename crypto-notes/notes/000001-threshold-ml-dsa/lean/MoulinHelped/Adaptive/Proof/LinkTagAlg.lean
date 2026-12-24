import MoulinHelped.Adaptive.Proof.LinkPlan
/-! # A key with its tags -/
open MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Tags (Elt)
variable {K : Vals} {tk : Elt}

omit [Bad] in
theorem tagsOn_low (K : Vals) (tk : Elt) (k : ℕ) : (k < 2960 → (tagsOn K tk k).1 = (K k).1) ∧ (k < 1312 → (tagsOn K tk k).2 = (K k).2) :=
  ⟨fun h => by simp only [tagsOn, cat, Pi.add_apply, Prod.fst_add, if_pos h]; exact add_zero _,
    fun h => by simp only [tagsOn, cat, Pi.add_apply, Prod.snd_add, if_pos h]; exact add_zero _⟩
omit [Bad] in
theorem cut_tagsOn_low (K : Vals) (tk : Elt) : cut (2960, 1312) (tagsOn K tk) = cut (2960, 1312) K := by
  funext k; simp only [cut]; ext <;> dsimp only <;> split_ifs with h
  exacts [(tagsOn_low K tk k).1 h, rfl, (tagsOn_low K tk k).2 h, rfl]
omit [Bad] in
theorem cut_tagsOn (hK : cut (2944, 1280) K = K) : cut (2944, 1280) (tagsOn K tk) = K := by
  rw [← hK]; funext k; simp only [cut]; ext <;> dsimp only <;> split_ifs with h
  exacts [((tagsOn_low _ tk k).1 (by omega)).trans (if_pos h), rfl, ((tagsOn_low _ tk k).2 (by omega)).trans (if_pos h), rfl]
theorem cut_tagsOn_all (hK : cut (2944, 1280) K = K) : cut (5912, 2608) (tagsOn K tk) = tagsOn K tk := by
  rw [tagsOn, ← cutL_apply, map_add, cutL_apply, cutL_apply]
  refine congrArg₂ _ ?_ (cut_cat_wide (n := (2960, 1312)) (m := (2952, 1296)) _ (cut_byCoef (369, 81) _))
  rw [← hK, cut_cut]; rfl
theorem block_tagsOn (K : Vals) (tk : Elt) : shareBlock (tagsOn K tk) = shareBlock K := (parts_congr (cut_tagsOn_low K tk)).1
theorem key_tagsOn (hK : cut (2944, 1280) K = K) : tagKey (tagsOn K tk) = 0 := (parts_congr (cut_tagsOn_low K tk)).2.trans (UpTag.tagKey_share hK)
theorem tags_tagsOn (hK : cut (2944, 1280) K = K) (r : Elt) : combineBy r (tagAt (tagsOn K tk)) = tk * combineBy r (shareBlock K) := by
  rw [← weighedBy_mul]
  have e (b : ℕ) : tagAt (tagsOn K tk) b = coefAt (369, 81) (byCoef (369, 81) fun b => shareBlock K b * tk) b := by
    rw [tagsOn, tagAt_add, UpTag.tagAt_share hK, zero_add, tagAt_eq, skip_cat]
  exact weighedBy_congr ⟨fun b hb => by rw [e, (coefAt_byCoef ..).1 hb, mul_comm], fun b hb => by rw [e, (coefAt_byCoef ..).2 hb, mul_comm]⟩
variable [Side] {G : Setup} {g : Oracles} {w : World G} {s : State G} {C : Crowd G} {γ : Party G → OutputShares} {l l' : List Box.KeyState}
theorem cut_fullKey (l : List Box.KeyState) (of : ℕ) : cut (2944, 1280) (fullKey l of) = boxKey l of := cut_tagsOn (cut_boxKey l of)
omit [Bad] in
theorem fullKey_congr {of : ℕ} (h : boxKey l' of = boxKey l of) : fullKey l' of = fullKey l of := by rw [fullKey, h]; rfl
theorem HidesMake.congr (h : HidesMake g C γ l) (bk : boxKey l' C.of = boxKey l C.of) (lt : C.of < l'.length)
    (has : ∀ key, Has (G := G) g l key → Has (G := G) g l' key) : HidesMake g C γ l' :=
  ⟨h.sums, h.om, h.tz, h.more, fullKey_congr bk ▸ h.store, lt, bk ▸ h.tot, fun key x => has _ (h.has key x), bk ▸ h.lift, bk ▸ h.test⟩
theorem HidesHand.congr {key ρ} (h : HidesHand w s C γ key ρ l) (bk : boxKey l' key.keyNo = boxKey l key.keyNo) : HidesHand w s C γ key ρ l' :=
  ⟨h.olds, h.news, by rw [fullKey_congr bk, bk]; exact h.test⟩
omit [Side] in
theorem barred_mono {w' : World G} {d j} (b : ∀ d i j, w.Parted d i j → w'.Parted d i j) (h : Tags.Barred d w j) : Tags.Barred d w' j :=
  ⟨h.1, h.2.imp fun _ x => ⟨x.1, x.2.imp (b _ _ _) (b _ _ _)⟩⟩
end MoulinHelped.Adaptive.Link
