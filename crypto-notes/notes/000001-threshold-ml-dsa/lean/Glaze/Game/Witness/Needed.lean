import Glaze.Game.Witness.Still
import Glaze.Game.Witness.ForgedWhole
import Glaze.Game.Proof.Untested.ForgeKey
import Glaze.Game.Honest.Main
import Glaze.Game.Signing.Main
import Glaze.Game.Rate.Main
import Glaze.Game.Figures.Main
import Glaze.Game.Witness.Specified
/-! # Glaze: controls and a witness at the closed bound, the theorems -/
noncomputable section
namespace Glaze.Game.Witness
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Glaze.Game.Run Untested.Proof.Forge
open Finset hiding image
open scoped ENNReal

theorem stillLacks : StillLacks := Still.stillLacks

theorem thresholdForges₃ : ThresholdForges₃ := by
  intro Γ Qa Qs Qr S msg r row sound size M
  have e₃ : (world₃ Γ).env = .random laws₃ :=
    congrArg Env.random (funext fun | .inl _ => rfl | .inr (.inl (.inl _)) => rfl | .inr (.inl (.inr _)) => rfl | .inr (.inr _) => rfl)
  let deals := given (deal Γ.ρ) Γ.Δ.pass
  let short : PMF Prop := deals.map fun d => Untested.Proof.Forge.Signs d.secret
  have key (G : Table₄ Γ) : fixed G (sample short) True ≤ fixed G (M.game S (M.unapproved 0) (forging msg (pooling S msg))) True := by
    let H : Bytes → Out := fun x => G (.inl x)
    have v (k m s) := (reads_fixed G).accepts (H := H) (hash := (world₃ Γ).hash) (fun _ => rfl) k m s
    let q : PMF (Public × Option Sig) := (Common.unif (Rho × Mat)).bind fun a => deals.bind fun d =>
      .pure ((a, image a.2 d.secret), some (sigAt H (Public.pk (a, image a.2 d.secret)) msg d.secret.1))
    refine le_trans ?_ (le_forged (J := ⟨S, 0, 0, msg⟩) G H M (fun _ => v) S (pooling S msg) (fun _ _ => rfl) (fun _ => rfl) id
      (fun _ => size.le) (q := q) ?_)
    · change (short.bind .pure) True ≤ _
      rw [PMF.bind_pure, ← mean_ind_true, mean_map, mean_bind]
      refine le_mean _ fun a _ => ?_
      rw [mean_bind]
      refine mean_mono _ fun d _ => ?_
      rw [mean_pure]
      exact ind_mono fun s => ⟨_, rfl, accepted H a s msg⟩
    · rw [Model.play, Threshold.Witness.fixed_bind]
      change Cpl _ (PMF.bind (PMF.bind _ fun a => PMF.bind _ fun d => PMF.bind _ fun K => PMF.pure _) _) _
      simp only [PMF.bind_bind, PMF.pure_bind]
      refine Cpl.draw _ fun a _ => Cpl.draw _ fun d _ => Cpl.draw_left _ fun K _ => ?_
      have hash (c : Config (scheme₃ Γ)) (x : Bytes) : lawWith (Run.game G M) (call (Move.oracle (.inl x))) c = .pure (H x, c) := by
        simp only [Run.game, Model.answer, Threshold.Witness.fixed_map, call, fixed, lawWith, PMF.pure_map, PMF.pure_bind]; rfl
      have D : (Γ.ρ.D : ℤ) ≠ 0 := Nat.cast_ne_zero.2 fun z => by simpa [z, q] using (rows_share _ row).2.2
      have sum : ∑ i ∈ S, (if i ∈ S then some (((dealt (a, image a.2 d.secret) d K i, fun _ => none), 0, fun _ => none) : (scheme₃ Γ).State)
          else none).elim 0 (·.1.1.2.2.key.share S i) - Γ.ρ.D • d.estimate ∅ = Γ.ρ.D • d.secret :=
        Eq.trans (congrArg (· - _) ((sum_congr rfl fun i hi => by simp [hi, dealt]).trans (sum_share row d size))) (smul_sub ..).symm
      rw [Run.fixed_serve]
      simp only [pooling, sum]
      rw [show (fun k => (Γ.ρ.D • d.secret).1 k / (Γ.ρ.D : ℤ)) = d.secret.1 from funext fun k => Int.ediv_eq_of_eq_mul_right D (by simp)]
      erw [(reads_still (Run.game G M) _).map some (reads_sign (reads_still (Run.game G M) _) (hash _) ..)]
      exact Coupled.pure ⟨rfl, funext fun i => by simp [Log.Corrupt], fun _ _ _ ⟨_, _, m⟩ => by simp at m⟩
  have := cpl_lazy laws₃ (Rel := fun a b : Prop => a → b) fun G _ => prop_cpl (key G)
  have := this ind ind ind_le_one fun _ _ => ind_mono
  rw [one_mul, add_zero, mean_ind_true, mean_ind_true] at this
  have l : 1 ≤ short True + .ofReal (r / 2 ^ 700) := by
    rw [← mean_ind_true, mean_map, ← mean_ind_add_not deals fun d => Untested.Proof.Forge.Signs d.secret]
    exact add_le_add le_rfl (given_signs row sound)
  have r0 : 0 ≤ r := zero_le_one.trans (one_le_rate sound)
  unfold Model.adv Env.Pr
  rw [e₃, sub_le_iff_le_add, ← ENNReal.toReal_ofReal (r := r / 2 ^ 700) (by positivity),
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top, ← ENNReal.toReal_one]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) (l.trans (add_le_add ?_ le_rfl))
  exact (congrArg (fun l : PMF Prop => l True) (PMF.bind_pure short).symm).trans_le
    (this.trans_eq (congrArg (fun l : PMF Prop => l True) (Env.law_random _ _)).symm)

theorem writtenSigns : WrittenSigns := by
  intro ρ h L Qa Qs Qr C J last fits B cap hl good
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  obtain ⟨r, -, sound⟩ := rateDealer (rows[i], rates[i]'hi) (List.mem_iff_getElem.2 ⟨i, by simpa using ⟨hi, hi⟩, List.getElem_zip⟩) L
  obtain ⟨A, even⟩ := Path.exists_even
  obtain ⟨d, hd⟩ := (given (deal rows[i]) (rows[i].dealer L).pass).support_nonempty
  exact ⟨⟨_, Honest.signs₃ _ Qa Qs Qr C J last r h rfl sound fits B cap hl good (0, A) even d hd⟩,
    Signing.Main.blocks₃ _ Qa Qs Qr C J last r h specNearHaar sound fits cap hl good⟩

/-! ## Pins -/
theorem zero_wide (a : ℝ) : wide a 0 ≠ 0 := by
  rw [wide, Gauss.gauss₂_apply]
  exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => gauss_zero _) (prod_ne_zero_iff.2 fun _ _ => gauss_zero _)
theorem zeroOnly_passes (ρ : Row) : (deal ρ).toOuterMeasure {d | (zeroOnly ρ).pass d} ≠ 0 := by
  refine event_ne_zero_iff.2 ⟨⟨0, 0⟩, by simp [zeroOnly, Deal.secret], (PMF.mem_support_bind_iff ..).2 ⟨0, ?_, (PMF.mem_support_bind_iff ..).2
    ⟨0, ?_, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩
  · rw [PMF.mem_support_iff, indep_apply]
    exact prod_ne_zero_iff.2 fun _ _ => zero_wide _
  · rw [PMF.mem_support_iff, indep_apply]
    refine prod_ne_zero_iff.2 fun G _ => ?_
    cases ρ.noise G
    · exact (PMF.mem_support_pure_iff ..).2 rfl
    · exact (PMF.mem_support_map_iff ..).2 ⟨0, zero_wide _, by simp⟩
theorem zeroOnly_sound (ρ : Row) : ∃ r, (zeroOnly ρ).Sound r :=
  ⟨_, fun _ _ _ _ l => l.elim, mul_inv_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨zeroOnly_passes _, event_ne_top _ _⟩)⟩
theorem zero_signs : Untested.Proof.Forge.Signs 0 := by
  constructor <;> intro o <;> simp [scale_zero, size_zero]
theorem zeroOnly_forged {Γ : Setting} (C : Finset (Party Γ.ρ)) (n Qr msg) (e : Γ.Δ = zeroOnly Γ.ρ) (few : #C < Γ.ρ.T) :
    advantage₃ C n Qr (forging msg (unkeyed msg)) = 1 := by
  have e₃ : (world₃ Γ).env = .random laws₃ :=
    congrArg Env.random (funext fun | .inl _ => rfl | .inr (.inl (.inl _)) => rfl | .inr (.inl (.inr _)) => rfl | .inr (.inr _) => rfl)
  let M := model₃ Γ n.Qa n.Qs Qr
  have key (G : Table₄ Γ) : fixed G (pure True) True ≤ fixed G (M.game C (M.unapproved 0) (forging msg (unkeyed msg))) True := by
    let H : Bytes → Out := fun x => G (.inl x)
    have v (k m s) := (reads_fixed G).accepts (H := H) (hash := (world₃ Γ).hash) (fun _ => rfl) k m s
    let q : PMF (Public × Option Sig) := (Common.unif (Rho × Mat)).bind fun a =>
      .pure ((a, image a.2 0), some (sigAt H (Public.pk (a, image a.2 0)) msg 0))
    refine le_trans ?_ (le_forged (J := ⟨C, 0, 0, msg⟩) G H M (fun _ => v) C (unkeyed msg) (fun _ _ => rfl) (fun _ => rfl) id
      (fun _ => by exact ⟨few, Nat.le_sub_one_of_lt few⟩) (q := q) ?_)
    · refine (PMF.coe_le_one _ _).trans ?_
      rw [mean_bind]
      refine le_mean _ fun a _ => ?_
      rw [mean_pure]
      exact (ind_pos ⟨_, rfl, accepted H a zero_signs msg⟩).ge
    · rw [Model.play, Threshold.Witness.fixed_bind]
      change Cpl _ (PMF.bind (PMF.bind _ fun a => PMF.bind _ fun d => PMF.bind _ fun K => PMF.pure _) _) _
      simp only [PMF.bind_bind, PMF.pure_bind]
      refine Cpl.draw _ fun a _ => Cpl.draw_left _ fun d hd => Cpl.draw_left _ fun K _ => ?_
      have z : d.secret = 0 := by rw [e] at hd; exact given_passes (zeroOnly_passes _) hd
      have hash (c : Config (scheme₃ Γ)) (x : Bytes) : lawWith (Run.game G M) (call (Move.oracle (.inl x))) c = .pure (H x, c) := by
        simp only [Run.game, Model.answer, Threshold.Witness.fixed_map, call, fixed, lawWith, PMF.pure_map, PMF.pure_bind]; rfl
      rw [Run.fixed_serve]
      simp only [unkeyed, z]
      erw [(reads_still (Run.game G M) _).map some (reads_sign (reads_still (Run.game G M) _) (hash _) ..)]
      exact Coupled.pure ⟨rfl, funext fun i => by simp [Log.Corrupt], fun _ _ _ ⟨_, _, m⟩ => by simp at m⟩
  have := cpl_lazy laws₃ (Rel := fun a b : Prop => a → b) fun G _ => prop_cpl (key G)
  have := this ind ind ind_le_one fun _ _ => ind_mono
  rw [one_mul, add_zero, mean_ind_true, mean_ind_true] at this
  unfold advantage₃ Model.adv Env.Pr
  rw [e₃, ← ENNReal.toReal_one]
  refine congrArg ENNReal.toReal (le_antisymm (PMF.coe_le_one _ _) ?_)
  exact (PMF.pure_apply_self True).symm.trans_le (this.trans_eq (congrArg (fun l : PMF Prop => l True) (Env.law_random _ _)).symm)
theorem knocking_calls {Γ : Setting} (i : Party Γ.ρ) (f m k) : Law.Calls Move.isOracle (knocking i f m) k ∧
    (Law.Calls (!·.isOracle) (knocking i f m) k ↔ m ≤ k) := by
  induction m generalizing k with
  | zero => exact ⟨trivial, fun _ => k.zero_le, fun _ => trivial⟩
  | succ m ih =>
    refine ⟨⟨k.zero_le, fun _ => (ih _).1⟩, fun h => ?_, fun h => ⟨show 1 ≤ k by omega, fun _ => (ih _).2.2 (show m ≤ k - 1 by omega)⟩⟩
    have a : 1 ≤ k := h.1
    have b : m ≤ k - 1 := (ih _).2.1 (h.2 none)
    omega
theorem pinned : Pinned := by
  have some (Γ : Setting) : Nonempty ((types Γ).Pub × (Party Γ.ρ → Option (scheme₃ Γ).State)) := ⟨((Classical.arbitrary _, 0), 0), fun _ => none⟩
  refine ⟨fun Γ C n Qr M _ e few => ⟨e ▸ zeroOnly_sound _, zeroOnly_forged C n Qr M e few, fun h => ?_, fun h x => ⟨?_, ?_⟩⟩,
    fun Γ n i f m => ⟨fun h => (knocking_calls i f m _).2.1 (h (some Γ).some).2, fun h _ => ⟨(knocking_calls ..).1, (knocking_calls ..).2.2 h⟩⟩⟩
  · have a := (h (some Γ).some).1
    have : 1 ≤ n.q - 1 - 1 - 1 := (((a.2 (0 : Out)).2 (0 : Out)).2 (0 : Out)).1
    omega
  · exact ⟨show 1 ≤ n.q by omega, fun _ => ⟨show 1 ≤ n.q - 1 by omega, fun _ => ⟨show 1 ≤ n.q - 1 - 1 by omega,
      fun _ => ⟨show 1 ≤ n.q - 1 - 1 - 1 by omega, fun _ => trivial⟩⟩⟩⟩
  · exact ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩⟩

end Glaze.Game.Witness
