import MoulinHelped.Proof.Packed.FindRunAll
import MoulinHelped.Witness.Packed.True
import MoulinHelped.Witness.PackedControls.GameFitText
open Common MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game.Fit
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {t : Task G} (r : ℕ → Broadcast G) (T : Table G) (K : Party G → Party G → PairStreams × PairStreams) (δ : Party G → ℕ → Pair)

theorem text_goes (ok : Ok t) (hC : G.corrupt = ∅) (hS : t.parties = univ) (hr3 : #(r 3).audited = t.audits ∧ (r 3).audited ⊆ range t.candidates)
    (hun : ¬ Unlucky t (values t (pointsOf t (Wit.oOf t r T δ)))) :
    Goes t (Walk.γC t r T K δ (fun _ _ _ => 0) (Walk.textGives t) textCopy) 17 := by
  have e : Walk.γC t r T K δ (fun _ _ _ => 0) (Walk.textGives t) textCopy = (Wit.build t r T δ 18).1 := by
    simp only [Walk.γC]; rw [buildS_text r T K δ hC hS 18]
  rw [e]
  refine (goes_congr fun e he => ?_).1 (Wit.goes_all ok causal trueRun (sized ok) hr3 hun 17 le_rfl)
  exact (Wit.build_fst_le t r T δ (m := e) (n := 17) (n' := 18) he (by omega)).symm

theorem misfit (hx : Set.InjOn G.point t.parties) (h128 : ∀ a ∈ t.parties, G.point a ≤ 128) {i : Party G} (hi : i ∈ t.parties)
    (hd : deg t + 1 ≤ #(t.parties.erase i)) {x y : Party G → Vals} {n : ℕ × ℕ} {c4 : ℕ} (hc4 : c4 < n.1)
    (hother : ∀ j, j ≠ i → x j = y j) (hone : (x i c4).1 = (y i c4).1 + 1)
    (hfit : ∃ c, ∀ j ∈ t.parties, cut n (y j) = curve (deg t) c (G.point j)) :
    ¬ ∃ c, ∀ j ∈ t.parties, cut n (x j) = curve (deg t) c (G.point j) := by
  rintro ⟨c, hc⟩
  obtain ⟨c0, hc0⟩ := hfit
  have hs : t.parties.erase i ⊆ t.parties := erase_subset _ _
  have hagree : ∀ k ≤ deg t, c k = c0 k := curve_unique (hx.mono (coe_subset.2 hs)) (fun a ha => h128 a (hs ha)) hd
    fun j hj => by rw [← hc j (hs hj), ← hc0 j (hs hj), hother j (ne_of_mem_erase hj)]
  have hcv : curve (deg t) c (G.point i) = curve (deg t) c0 (G.point i) := by
    unfold curve; exact sum_congr rfl fun k hk => by rw [hagree k (by simp at hk; omega)]
  have e := congrFun ((hc i hi).trans (hcv.trans (hc0 i hi).symm)) c4
  simp only [cut, if_pos hc4] at e
  have e1 := congrArg Prod.fst e
  simp only at e1
  rw [hone] at e1
  simp at e1
end MoulinHelped.Packed.Ablation.Game.Fit
