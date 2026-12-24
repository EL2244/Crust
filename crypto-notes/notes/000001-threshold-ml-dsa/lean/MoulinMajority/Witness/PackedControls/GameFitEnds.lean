import MoulinMajority.Witness.Controls.RunFitEnds
import MoulinMajority.Witness.PackedControls.GameFitBase
import MoulinMajority.Witness.PackedControls.GameFitGoes
import MoulinMajority.Witness.PackedControls.GameFitLuck
import MoulinMajority.Witness.PackedControls.GameFitPoints
import MoulinMajority.Witness.PackedControls.GameFitRound18
import MoulinMajority.Witness.PackedControls.GameFitSplit
import MoulinMajority.Witness.PackedControls.Walk
open Moulin.Engine
noncomputable section
namespace MoulinMajority.Packed.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Ablation.Game (Member stepC worthC ρ0 fixDith DrewSeat)
open MoulinMajority.Ablation.Game.Fit (U3 pay3 val_zero_supp)
open MoulinMajority.Packed.Ablation.Walk (hon num runC ridC γC pC oC LW afterW)
open scoped ENNReal

theorem tq_old : tq.parties = univ := rfl
theorem tq_ok : tq.Ok := by
  refine ⟨?_, ⟨⟨0, by decide⟩, mem_univ _⟩, ?_, ?_⟩
  · show univ ⊆ G5.members 0; rw [G5_on_zero]
  · show 3 ≤ #(univ : Finset (Fin 5)); simp
  · exact ⟨le_rfl, by norm_num, dvd_rfl, .inr ⟨le_rfl, by decide, by decide, by decide⟩⟩
theorem okq : Ok tq := ⟨ok5, tq_ok, by decide⟩
def seats5 : List (Party G5) := List.finRange 5
theorem seats5_nodup : seats5.Nodup := List.nodup_finRange 5
theorem mem_seats5 (j : Party G5) : j ∈ seats5 := List.mem_finRange j
def z0 : Party G5 := ⟨0, by decide⟩
theorem hon_tq (j : Party G5) : j ∈ hon tq := (Walk.mem_hon tq).2 (by show j ∈ (univ : Finset (Party G5)) \ ∅; simp)

def r5 : ℕ → Broadcast G5 := fun n =>
  if n ≤ 1 then { nonces := fun j => if j ∈ hon tq then .inl ((hon tq).idxOf j) else .inr 0 }
  else if n = 3 then { audited := range tq.audits } else {}
theorem names5 : Walk.Names tq r5 := fun j => by simp only [r5, show (1 : ℕ) ≤ 1 from le_rfl, if_true]
theorem quiet5 : Walk.Quiet r5 := ⟨by simp only [r5, Nat.zero_le, le_rfl, if_true], rfl, rfl⟩
theorem r5_3 : #(r5 3).audited = tq.audits ∧ (r5 3).audited ⊆ range tq.candidates := by
  refine ⟨by simp [r5], fun x hx => ?_⟩
  simp only [r5, show ¬ (3 : ℕ) ≤ 1 by omega, if_false, if_true, mem_range] at hx ⊢
  unfold Task.candidates; omega
def K5 : Party G5 → Party G5 → PairStreams × PairStreams := fun _ _ => default
def bump5 : ℕ → Party G5 → Bool → Vals := bumpAt tq z0
def k18 (hb : ℕ → Party G5 → Message G5) : Prog (Move G5) Move.Reply Unit :=
  Walk.repliesTo (Walk.hubAt fitCopy tq r5 K5 (fun _ => 0) bump5 (Walk.textGives tq) hb 18) (fun _ => .ret ()) 0 (hon tq)
    fun _ => {}
def A5 : Prog (Move G5) Move.Reply Unit := Walk.hubC fitCopy tq r5 K5 (fun _ => 0) bump5 (Walk.textGives tq) k18
def Bad5 (T : Table G5) : Prop := Unlucky tq (values tq (pointsOf tq (Wit.oOf tq r5 T 0)))

theorem hx5 : Set.InjOn G5.point tq.parties := fun a _ b _ h => Fin.ext (by simpa [G5] using h)
theorem h1285 : ∀ a ∈ tq.parties, G5.point a ≤ 128 := fun a _ => by have := a.2; simp only [G5] at this ⊢; omega
theorem hd5 : deg tq + 1 ≤ #(tq.parties.erase z0) := by
  rw [tq_old, card_erase_of_mem (mem_univ _)]; decide

theorem keeper5 : ∃ j ∈ hon tq, j ∈ tq.signers := by
  have hl : ((univ : Finset (Party G5)).sort (· ≤ ·)).length = 5 := by
    rw [Finset.length_sort]; show #(univ : Finset (Fin 5)) = 5; simp
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil (((univ : Finset (Party G5)).sort (· ≤ ·)).take 3)
    (by rw [← List.length_pos_iff, List.length_take, hl]; decide)
  exact ⟨j, hon_tq j, show j ∈ (((univ : Finset (Party G5)).sort (· ≤ ·)).take 3).toFinset from List.mem_toFinset.2 hj⟩

theorem ends_lost (T : Table G5) (hB : ¬ Bad5 T) (δ : Party G5 → ℕ → Pair) :
    ∀ z ∈ (lawWith (stepC noPlain true ρ0 (fixDiths (μS5.fixT 0 T) δ seats5)) A5
      ((World.empty, false) : World G5 × (U3 G5).σ)).support, z.2.2 = true := by
  intro z hz
  set μ' := fixDiths (μS5.fixT 0 T) δ seats5 with hμ'
  let δ' : Party G5 → ℕ → Pair := fun j => if j ∈ tq.rounders then δ j else 0
  have hun : ¬ Unlucky tq (values tq (pointsOf tq (Wit.oOf tq r5 T δ'))) := fun h => hB (unlucky_dith r5 T okq δ' h)
  have hgoT := text_goes r5 T K5 δ' okq rfl tq_old r5_3 hun
  have hgo : Goes tq (γC tq r5 T K5 δ' bump5 (Walk.textGives tq) fitCopy) 17 :=
    goes_fit r5 T K5 δ' okq r5_3 z0 hx5 h1285 (le_trans hd5 (card_le_card (erase_subset _ _))) hgoT
  have hmis : ¬ ∃ c, ∀ j ∈ tq.parties, cut (place tq false 11, (count tq false).2 - 16)
      (points tq j (oC tq r5 T K5 δ' bump5 (Walk.textGives tq) fitCopy j) false) = curve (deg tq) c (G5.point j) :=
    fit_misfits r5 T K5 δ' okq rfl tq_old r5_3 hun hx5 h1285 z0 hd5
  have hδ0 : ∀ j ∈ hon tq, j ∉ tq.rounders → δ' j = 0 := fun j _ hj => by simp [δ', hj]
  have hT : ∀ w : World G5, w.tables = [] → μ'.table w = pure T := fun w hw => by
    rw [hμ', fixDiths_table]; simp [Mode.fixT, hw]
  have hD : ∀ (w : World G5) (a : PrepRun G5), a.party ∈ tq.rounders → ¬ DrewSeat a.party w → μ'.dither w a = pure (δ' a.party) :=
    fun w a ha hd => by rw [dith_fixDiths _ δ seats5 seats5_nodup w a (mem_seats5 _) hd]; simp [δ', ha]
  have hK : ∀ j (s' : (U3 G5).σ), (μ'.takes tq j).run s' = PMF.pure (true, s') := fun j s' => by
    rw [hμ', fixDiths_takes]; rfl
  obtain ⟨w, hW, e⟩ := Walk.walk17 fitCopy G5 tq ρ0 (U3 G5) μ' r5 T K5 δ' bump5 (Walk.textGives tq) (fun _ => 0) k18 false
    ok5 okq (List.ne_nil_of_mem (hon_tq z0)) (by rw [Walk.hon, Finset.length_sort]; show #((univ : Finset (Fin 5)) \ ∅) ≤ 5; decide)
    (by decide) names5 quiet5 (Walk.gvAlike_text tq) (fun j hj => absurd hj (Finset.notMem_empty j)) hδ0 hT hD hK hgo
  have e' : lawWith (stepC noPlain true ρ0 μ') A5 ((World.empty, false) : World G5 × (U3 G5).σ) =
      lawWith (stepC noPlain true ρ0 μ') (k18 (Walk.histK fitCopy tq r5 T K5 δ' bump5 (Walk.textGives tq))) (w, false) := e
  rw [e'] at hz
  have hk18 : k18 (Walk.histK fitCopy tq r5 T K5 δ' bump5 (Walk.textGives tq)) =
      Walk.repliesTo (γC tq r5 T K5 δ' bump5 (Walk.textGives tq) fitCopy 18,
        fun j => pC fitCopy tq r5 T K5 δ' bump5 (Walk.textGives tq) 18 j) (fun _ => .ret ()) 0 (hon tq) fun _ => {} := by
    unfold k18
    rw [Walk.hubAt_true (δh := fun _ => 0) okq hgo (Walk.gvAlike_text tq) (fun j hj => absurd hj (Finset.notMem_empty j)) (n := 18)
      (by omega) le_rfl fun e h1 h2 j hj => by unfold Walk.histK; rw [if_pos ⟨hj, h1, h2⟩]]
  rw [hk18] at hz
  have hμl : LostMode μ' := ((lostMode' ρ0 true aim5 0).fixT 0 T).fixDiths δ seats5
  have hfirst : ∀ w a κ, μ'.firstCommit w a κ = (mode' ρ0 (U3 G5) true aim5 0).firstCommit w a κ := fun w a κ => by
    rw [hμ', fixDiths_first]; rfl
  refine round18_lost μ' hμl hfirst okq hgo quiet5 hδ0 rfl hmis (hon tq) 0 w false _ List.drop_zero ?_
    (.inr ⟨rfl, hW.passed, keeper5⟩) z hz
  refine ⟨by rw [hW.runs]; simp, fun j _ => hW.run_at (hon_tq j), fun j hj => ⟨_, hW.run_at hj, Walk.runC_seat _ _ _ _ _ _ _ _ _, ?_, ?_⟩,
    hW.tags17, hW.tables (by omega)⟩
  · rw [Walk.runC_dg]; exact Walk.rid_LW 16
  · rw [Walk.ownT_runC okq hδ0 hj (by omega), Walk.oC_eq]

theorem narrowq (t : Task G5) : t.roundingRow = tq.roundingRow := rfl
def dithLaw5 : PMF (ℕ → Pair) := nth <$> each 64 fun _ => dither tq.roundingRow

theorem loses_at (T : Table G5) (hB : ¬ Bad5 T) : worthC noPlain true ρ0 (μS5.fixT 0 T) (pay3 G5) A5 false = 0 := by
  unfold worthC
  refine val_zero_diths noPlain true ρ0 dithLaw5 _ A5 _ seats5 _ seats5_nodup (fun w a _ => by
    show (U3 G5).pick (nth <$> each 64 fun _ => dither a.transcript.task.roundingRow) = _
    rw [narrowq]; rfl) fun δ => ?_
  refine val_zero_supp _ _ A5 _ fun r hr => ?_
  simp only [pay3, ends_lost T hB δ r hr]
  exact if_neg (fun e => Bool.noConfusion e)
end MoulinMajority.Packed.Ablation.Game.Fit
