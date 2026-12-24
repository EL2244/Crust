import MoulinMajority.Witness.PackedCoordinator.RunStart
import MoulinMajority.Witness.PackedCoordinator.ShowTied
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Show
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {t : Task G} {key : KeyInfo} {L : ℕ} {rH : ℕ → Broadcast G} {T : Table G} {δ : Row → ℕ → Pair}
  {i : Party G} {Δ : Vals}

theorem waitsW (hb : t.Batch) (ht : Ok t) (hh : Wit.HubOk rH) (hiC : i ∈ G.corrupt) (hg : Goes t (γW t rH T δ i Δ) 16)
    {h : RoundLog G} {v : View G} (hs : StageW t rH T δ i Δ 17 h v) {c : Party G → ℕ} {w : World G}
    (hw : HalfK t T δ (hvW t rH T δ i Δ) c 16 ∅ w) {j : Party G} (hj : j ∈ t.parties \ G.corrupt) (m₀ : CoordRuns G) (hm : c j ∈ m₀.prep) :
    Waits t h (c j) j m₀ w := by
  have hjC := (mem_sdiff.1 hj).2
  have h0 : γW t rH T δ i Δ 0 = γW t rH T δ i Δ 1 := by
    show γM t rH T (dithOf t δ) i Δ 0 = γM t rH T (dithOf t δ) i Δ 1
    rw [γM_low (show 0 ≤ 10 by omega), γM_low (show 1 ≤ 10 by omega), Wit.γOf_zero t _ T _ hh]
  have hrun := hw.runs j hj
  rw [if_neg (notMem_empty j)] at hrun
  obtain ⟨k, hk⟩ := after_runG ht (hvW_alike (t := t) (rH := rH) (T := T) (δ := δ) (i := i) (Δ := Δ)).r h0
    (show 16 < 18 by omega) hg j
  have hlen := hs.len
  have hdl : h.rounds.dropLast.length = 16 := by rw [List.length_dropLast, hlen]
  have hdrop : ∀ m < 16, ∀ y, h.rounds.dropLast[m]? = some y → y.2.priv = (hvW t rH T δ i Δ m).priv := fun m hm y hy => by
    rw [List.getElem?_dropLast, if_pos (by rw [hlen]; omega)] at hy
    obtain ⟨y', hy', -, hyp⟩ := hs.get m (by omega)
    rw [hy] at hy'; cases hy'; exact hyp
  refine ⟨hm, _, hrun, runK_seat _ _ _ _ _ _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [runK_dg]
    simp only [DK, RoundLog.digest]
    congr 2
    refine List.ext_getElem (by rw [LK_length, List.length_map, hdl]) fun m h1 h2 => ?_
    rw [LK_length] at h1
    obtain ⟨y', hy', hyr, -⟩ := hs.get m (by omega)
    simp only [LK, List.getElem_map, List.getElem_range]
    have : h.rounds.dropLast[m] = (sW t rH T δ i Δ (m + 1), y') := by
      have e := List.getElem?_dropLast (xs := h.rounds) (i := m)
      rw [if_pos (by rw [hlen]; omega), hy'] at e
      exact Option.some.inj ((List.getElem?_eq_getElem (by rw [hdl]; omega)).symm.trans e)
    rw [this, hyr]; rfl
  · rw [(runK_wait t T δ _ hk (fun h => absurd h (by omega))).1]; rfl
  · rw [runK_log hb ht hh hiC hg hjC 16 le_rfl]
    refine List.ext_getElem (by simp [hlen]) fun e h1 h2 => ?_
    obtain ⟨y', hy', -, -⟩ := hs.get e (by simpa using h1)
    simp only [List.getElem_map, List.getElem_range]
    rw [(List.getElem?_eq_some_iff.1 hy').2]
  · intro y hy _
    obtain ⟨y', hy', -, hyp⟩ := hs.get 0 (by omega)
    rw [hy] at hy'; cases hy'
    rw [runM_named hb hvW_alike 16 j, if_neg (by omega), hyp]
    rfl
  · rw [runK_handed_fold 16 j]
    have := fold_hvW (l := h.rounds.dropLast) (t := t) (rH := rH) (T := T) (δ := δ) (i := i) (Δ := Δ)
      (fun m hm => hdrop m (by rw [hdl] at hm; exact hm)) j 16 (by rw [hdl])
    rw [List.take_of_length_le (by rw [hdl])] at this
    exact this.symm
theorem tiedW (hb : t.Batch) (ht : Ok t) (hold : t.parties = univ) (hiC : i ∈ G.corrupt)
    (hg : Goes t (γW t (Run.rF g t key L T δ) T δ i Δ) 16) {h : RoundLog G} {v : View G}
    (hs : StageW t (Run.rF g t key L T δ) T δ i Δ 17 h v) {c : Party G → ℕ}
    (hcW : ∀ j ∈ t.parties \ G.corrupt, c j = More.slot t L j) {w : World G}
    (hw : HalfK t T δ (hvW t (Run.rF g t key L T δ) T δ i Δ) c 16 ∅ w) :
    Tied t h c { prep := t.sortedParties.map c } w := by
  have hh := Run.fieldsH_ok t L T δ (g (Ora.a key.rho))
  refine ⟨fun e => by have := hs.len; rw [e] at this; simp at this, fun n y hy => formedW ht hold hg key hs hy,
    fun y hy => ?_, fun j hj => waitsW hb ht hh hiC hg hs hw hj _ ?_⟩
  · obtain ⟨y', hy', hyr, -⟩ := hs.get 0 (by omega)
    rw [Option.mem_def, hy'] at hy; cases hy
    dsimp only
    rw [hyr, show γW t (Run.rF g t key L T δ) T δ i Δ (0 + 1) = Run.γH t (Run.rF g t key L T δ) T δ (0 + 1) from
      γM_low (show 0 + 1 ≤ 10 by omega), Run.γH_nonces (show 0 + 1 ≤ 17 by omega)]
    simp only [Run.rF, Run.fieldsH, Run.worded, Function.update_of_ne (show (0 + 1 : ℕ) ≠ 7 by decide), Run.fields0,
      show 0 + 1 ≤ 1 by omega, if_true]
    funext j
    by_cases hj : j ∈ t.parties \ G.corrupt
    · rw [if_pos hj, if_pos hj, hcW j hj]
    · rw [if_neg hj, if_neg hj]
  · exact List.mem_map.2 ⟨j, (Finset.mem_sort _).2 (mem_sdiff.1 hj).1, rfl⟩
end MoulinMajority.Packed.CoordinatorWitness.Show
