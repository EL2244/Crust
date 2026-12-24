import MoulinHelped.Witness.PackedControls.GameFitRel
import MoulinHelped.Witness.PackedControls.GameFitSound
open Common MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game.Fit
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {t : Task G} (r : ℕ → Broadcast G) (T : Table G) (K : Party G → Party G → PairStreams × PairStreams) (δ : Party G → ℕ → Pair)

theorem hands_late (hk : t.slots ≠ 0) {n : ℕ} (hn : 10 ≤ n) (old new : Bool → Party G → Vals) : t.receives n old new = old := by
  funext b j x
  simp only [Task.receives, if_neg hk]
  rw [if_neg]
  rintro ⟨h1, h2⟩
  have : place t b (n + 2) = place t b (n + 1) := by
    rw [show n + 2 = (n + 1) + 1 by omega, place_succ t b (n + 1), gives_high (by omega), add_zero]
  omega
theorem buildS_late (hk : t.slots ≠ 0) (bump : ℕ → Party G → Bool → Vals) (S : Walk.Says G) (Gv : Walk.Gives G) {n : ℕ} (hn : 10 ≤ n) :
    (Walk.buildS t r T K δ bump S Gv (n + 1)).2 = (Walk.buildS t r T K δ bump S Gv n).2 := by
  rw [buildS_succ_snd]
  funext j
  simp only [Walk.fillS, Nat.add_sub_cancel, hands_late hk hn]
theorem cut_curve (n : ℕ × ℕ) (f : ℕ) (c : ℕ → Vals) (e : ℕ) : cut n (curve f c e) = curve f (fun k => cut n (c k)) e := by
  funext x
  simp only [cut, curve, Finset.sum_apply, Pi.smul_apply]
  ext
  · split_ifs <;> simp [Prod.fst_sum, smul_eq_mul]
  · split_ifs <;> simp [Prod.snd_sum, smul_eq_mul]

theorem oC_late (hk : t.slots ≠ 0) (bump : ℕ → Party G → Bool → Vals) (C : Walk.Copy) :
    Walk.oC t r T K δ bump (Walk.textGives t) C = (Walk.buildS t r T K δ bump (Walk.saidC t C) (Walk.textGives t) 16).2 := by
  simp only [Walk.oC]
  rw [buildS_late r T K δ hk _ _ _ (by omega : 10 ≤ 17), buildS_late r T K δ hk _ _ _ (by omega : 10 ≤ 16)]

theorem text_fit (ok : Ok t) (hC : G.corrupt = ∅) (hS : t.parties = univ)
    (hr3 : #(r 3).audited = t.audits ∧ (r 3).audited ⊆ range t.candidates) (hun : ¬ Unlucky t (values t (pointsOf t (Wit.oOf t r T δ)))) :
    ∃ c, ∀ j ∈ t.parties, cut (place t false 11, (count t false).2 - 16)
      (points t j (Walk.oC t r T K δ (fun _ _ _ => 0) (Walk.textGives t) textCopy j) false) = curve (deg t) c (G.point j) := by
  have hk := ok.packed
  have eo : Walk.oC t r T K δ (fun _ _ _ => 0) (Walk.textGives t) textCopy = Wit.oOf t r T δ := by
    rw [oC_late r T K δ hk, show (16 : ℕ) = 17 - 1 from rfl, ← buildS_late r T K δ hk _ _ _ (by omega : 10 ≤ 16)]
    rw [buildS_text r T K δ hC hS 17]; rfl
  have htrue := Wit.true_all ok causal trueRun (sized ok) hr3 hun
  obtain ⟨c, hc⟩ := trueFit G t ok _ _ 17 (by omega) htrue false
  refine ⟨fun k => cut (place t false 11, (count t false).2 - 16) (c k), fun j hj => ?_⟩
  have h' := hc j (by simp [dealtTo, hj])
  simp only [degree, Bool.false_eq_true, if_false, show min 17 10 + 1 = 11 from rfl] at h'
  rw [eo, ← cut_curve, ← h', cut_cut]
  simp only [min_self, show min ((count t false).2 - 16) (count t false).2 = (count t false).2 - 16 from min_eq_left (by omega)]
  rfl

theorem points_shift {i : Party G} {o o' : PartyState G} (hk : o'.streams = o.streams) (hi : i ∈ dealtTo t false) {x : ℕ}
    (hx : x < place t false 11) (a : Twin) (hh : o'.received false i x = o.received false i x + a) :
    (points t i o' false x).1 = (points t i o false x).1 + a.1 := by
  have hp : poly t i o' false (G.point i) = poly t i o false (G.point i) := by unfold poly; rw [hk]
  unfold points
  rw [if_pos hi, if_pos hi]
  simp only [cut, if_pos hx, Pi.add_apply, hh, hp, hk, Prod.fst_add]
  ring
theorem fit_misfits (ok : Ok t) (hC : G.corrupt = ∅) (hS : t.parties = univ)
    (hr3 : #(r 3).audited = t.audits ∧ (r 3).audited ⊆ range t.candidates) (hun : ¬ Unlucky t (values t (pointsOf t (Wit.oOf t r T δ))))
    (hx : Set.InjOn G.point t.parties) (h128 : ∀ a ∈ t.parties, G.point a ≤ 128) (i : Party G) (hd : deg t + 1 ≤ #(t.parties.erase i)) :
    ¬ ∃ c, ∀ j ∈ t.parties, cut (place t false 11, (count t false).2 - 16)
      (points t j (Walk.oC t r T K δ (bumpAt t i) (Walk.textGives t) fitCopy j) false) = curve (deg t) c (G.point j) := by
  have hk := ok.packed
  obtain ⟨-, h2, h3, h4⟩ := fit_rel r T K δ ok hr3 i 16 le_rfl
  have hi : i ∈ t.parties := by rw [hS]; exact mem_univ _
  have hc3 : place t false 3 = (count t false).1 := place_three
  have hc11 := place_le_of (t := t) (b := false) (show 3 ≤ 11 by omega)
  have hc4 : 4 ≤ (count t false).1 := by simp only [count, Bool.false_eq_true, if_false]; omega
  refine misfit hx h128 hi hd (n := (place t false 11, (count t false).2 - 16)) (c4 := (count t false).1 - 8) (by simp; omega)
    (fun j hji => ?_) ?_ (text_fit r T K δ ok hC hS hr3 hun)
  · rw [oC_late r T K δ hk, oC_late r T K δ hk]
    exact congrArg (fun o => points t j o false) (h2 j hji)
  · rw [oC_late r T K δ hk, oC_late r T K δ hk]
    exact points_shift h3.1 (by simp [dealtTo, hi]) (by omega) ((1, 0) : Twin) (h4 (by omega))
end MoulinHelped.Packed.Ablation.Game.Fit
