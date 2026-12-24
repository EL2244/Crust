import MoulinHelped.Proof.EarlyDith
import MoulinHelped.Witness.Controls.GamePass
import MoulinHelped.Witness.Controls.RunShowDraw
import MoulinHelped.Witness.PackedControls.GameCoverCoinLaw
import MoulinHelped.Witness.PackedControls.GameCoverHub
import MoulinHelped.Witness.PackedControls.GameCoverSigns
open _root_.Common Shared.Gauss Moulin Moulin.Engine MoulinHelped.Ablation MoulinHelped.Fast
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game.Cover
open Classical Finset Function Shared.Games Moulin.Proof _root_.Common
open scoped ENNReal

theorem coin_hit' (r : Row) (told : ℕ → Prop) {τ : ℕ} (hτ : τ < 4) (h0 : told τ) (g : Fp) :
    avg (Prog.lawFirst r told) (fun F => if F (.noise τ) 0 = g then (1 : ℝ≥0∞) else 0) = (Fintype.card Fp : ℝ≥0∞)⁻¹ := by
  let i : Fin 4 := ⟨τ, hτ⟩
  have hb : ∀ m z, batchFirst r told m z (.noise τ) 0 = (((z 0).2 i).1.gn : Fp) + ((z 0).2 i).2 := fun m z => by
    show (if told τ then _ else 0) = _
    rw [if_pos h0]
    have e1 : (Fin.ofNat 8 (τ / 4) : Fin 8) = 0 := by ext; simp [Nat.div_eq_of_lt hτ]
    have e2 : (Fin.ofNat 4 τ : Fin 4) = i := by ext; simp [Nat.mod_eq_of_lt hτ, i]
    show ((((z (Fin.ofNat 8 (τ / 4))).2 (Fin.ofNat 4 τ)).1.gn : Fp) + ((z (Fin.ofNat 8 (τ / 4))).2 (Fin.ofNat 4 τ)).2) = _
    rw [e1, e2]
  have inner : avg (each 8 fun _ => unif (Proof.Block × (Fin 4 → Proof.Coin × Fp)))
      (fun z => if (((z 0).2 i).1.gn : Fp) + ((z 0).2 i).2 = g then (1 : ℝ≥0∞) else 0) = (Fintype.card Fp : ℝ≥0∞)⁻¹ := by
    rw [avg_each0 (n := 7) (fun _ => unif (Proof.Block × (Fin 4 → Proof.Coin × Fp)))
      (fun y => if ((y.2 i).1.gn : Fp) + (y.2 i).2 = g then (1 : ℝ≥0∞) else 0), avg_unif_prod]
    have h2 : ∀ _b : Proof.Block, avg (unif (Fin 4 → Proof.Coin × Fp))
        (fun c => if ((c i).1.gn : Fp) + (c i).2 = g then (1 : ℝ≥0∞) else 0) = (Fintype.card Fp : ℝ≥0∞)⁻¹ := fun _ => by
      rw [Game.avg_at inferInstance inferInstance _ _ i
        (fun y : Proof.Coin × Fp => if (y.1.gn : Fp) + y.2 = g then (1 : ℝ≥0∞) else 0), avg_unif_prod]
      have h3 : ∀ c : Proof.Coin, avg (unif Fp) (fun x => if (c.gn : Fp) + x = g then (1 : ℝ≥0∞) else 0) =
          (Fintype.card Fp : ℝ≥0∞)⁻¹ := fun c => by
        have e (x : Fp) : ((c.gn : Fp) + x = g) ↔ (1 * x + (c.gn : Fp) = g) := by
          constructor <;> intro h <;> linear_combination h
        simp only [e]; exact Game.guess_once 1 _ g one_ne_zero
      exact (congrArg _ (funext fun a => h3 a)).trans (Tool.Hyb.avg_const _ _)
    exact (congrArg _ (funext fun a => h2 a)).trans (Tool.Hyb.avg_const _ _)
  unfold Prog.lawFirst
  rw [Prog.pmf_bind_eq, avg_bind]
  unfold avg
  have e : ∀ m : ℕ → Fp, (∑' F, ((each 8 fun _ => unif (Proof.Block × (Fin 4 → Proof.Coin × Fp))) >>= fun z =>
      (pure (batchFirst r told m z) : PMF (Output → ℕ → Fp))) F * (if F (.noise τ) 0 = g then (1 : ℝ≥0∞) else 0)) =
      (Fintype.card Fp : ℝ≥0∞)⁻¹ := fun m => by
    rw [← inner]
    show avg (_ >>= _) _ = _
    rw [Prog.pmf_bind_eq, avg_bind]
    unfold avg
    refine tsum_congr fun z => ?_
    congr 1
    rw [Prog.pmf_pure_eq, tsum_eq_single (batchFirst r told m z) (fun F hF => by rw [PMF.pure_apply, if_neg hF, zero_mul])]
    rw [PMF.pure_apply, if_pos rfl, one_mul]
    dsimp only
    rw [hb]
  simp only [e]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end MoulinHelped.Packed.Ablation.Game.Cover

namespace MoulinHelped.Fast.PkCtl
open Classical Finset Function Shared.Games Moulin.Proof _root_.Common MoulinHelped.Packed.Ablation.Game.Cover
open scoped ENNReal
theorem coin_hit_guarded (r : Row) (told : ℕ → Prop) (n : ℕ) {τ : ℕ} (hτ : τ < 4) (h0 : told τ) (g : Fp) :
    avg (Prog.lawGuarded r told n) (fun F => if F (.noise τ) 0 = g then (1 : ℝ≥0∞) else 0) = (Fintype.card Fp : ℝ≥0∞)⁻¹ := by
  unfold Prog.lawGuarded
  rw [avg_bind]
  have e : ∀ φ : Output → ℕ → Fp, avg ((unif (Fin n → Fp)).map fun g' => withSpare n (nth g') φ)
      (fun F => if F (.noise τ) 0 = g then (1 : ℝ≥0∞) else 0) = if φ (.noise τ) 0 = g then 1 else 0 := fun φ => by
    have hw : ∀ b : Fin n → Fp, withSpare n (nth b) φ (.noise τ) = φ (.noise τ) := fun _ => rfl
    rw [Tool.Hyb.avg_map]
    simp only [hw]
    exact Tool.Hyb.avg_const _ _
  simp only [e]
  exact coin_hit' r told hτ h0 g
end MoulinHelped.Fast.PkCtl

namespace MoulinHelped.Packed.Ablation.Game.Cover
open Classical Finset Function Shared.Games Moulin.Proof _root_.Common
open scoped ENNReal

theorem redraw_coin_hit (w : World Gc) (a : PrepRun Gc) (κ : PrepResult Gc) {P : List (Broadcast Gc)} (hd : a.transcript = ⟨tc, P⟩)
    (hS : w.Sound Task.plan a.transcript) (h3 : Test tc (⟨tc, P⟩ : Transcript Gc).reply 3) (h11 : Test tc (⟨tc, P⟩ : Transcript Gc).reply 11)
    {τ : ℕ} (hτ : τ < 4) (ht : ((outs tc (⟨tc, P⟩ : Transcript Gc).reply).revealed τ).isSome) (c : Fp) :
    avg (w.redraw Task.plan a κ) (fun aim => if (aim (.noise τ) 0).1 = c then (1 : ℝ≥0∞) else 0) = (Fintype.card Fp : ℝ≥0∞)⁻¹ := by
  have htc := tcPack
  set γ := (⟨tc, P⟩ : Transcript Gc).reply
  have hV : Met tc (values tc (w.pointsK ⟨tc, P⟩)) (checked tc γ) (spent tc γ) := by
    have := hS.2 (by rw [hd]; exact htc.packed); rw [hd] at this; exact this.2
  have S : Shaped tc γ := shapes Gc tc htc γ h3
  have hfl := Prog.first_law htc (sizes Gc tc htc) S (kinds Gc tc htc) kron h3 h11 hV
  obtain ⟨h, hh⟩ := Finset.min_of_nonempty (s := tc.holders \ Gc.corrupt)
    ⟨s0, mem_sdiff.2 ⟨PkCtl.mem_holders.2 (by decide), fun h => by
      have e := Finset.mem_singleton.1 h
      have h0 : s0.val = 0 := rfl
      rw [e] at h0
      exact absurd h0 (by decide)⟩⟩
  unfold World.redraw World.redrawK
  simp only [hd, if_pos htc.packed]
  rw [show (tc.holders \ Gc.corrupt).min = ↑h from hh]
  simp only [Option.elim, WithTop.some_eq_coe]
  rw [early_pmf_bind, Tool.Hyb.avg_bind']
  have inner : ∀ x : Fresh, avg (do let u ← unif MoulinHelped.Spare; let δ ← each 32 fun _ => tc.summed; pure fun n k =>
      (((outs tc γ).shared n k) (merge ⟨tc, P⟩ (values tc (w.pointsK ⟨tc, P⟩)) x), match n with
        | Output.nonce τ' => if ((outs tc γ).revealed τ').isSome = true then World.mq Task.plan w a κ h τ'
            (fun x_1 => ((outs tc γ).shared n x_1) (merge ⟨tc, P⟩ (values tc (w.pointsK ⟨tc, P⟩)) x)) (nth δ τ') k
          else 0
        | n => tc.spare u n k)) (fun aim => if (aim (Output.noise τ) 0).1 = c then (1 : ℝ≥0∞) else 0) =
      if (outs tc γ).shared (.noise τ) 0 (merge ⟨tc, P⟩ (values tc (w.pointsK ⟨tc, P⟩)) x) = c then 1 else 0 := fun x => by
    rw [early_pmf_bind, Tool.Hyb.avg_bind']
    refine (congrArg _ (funext fun u => ?_)).trans (Tool.Hyb.avg_const _ _)
    rw [early_pmf_bind, Tool.Hyb.avg_bind']
    simp only [early_pmf_pure, Game.avg_pmf_pure]
    unfold avg
    by_cases hB : (outs tc γ).shared (.noise τ) 0 (merge ⟨tc, P⟩ (values tc (w.pointsK ⟨tc, P⟩)) x) = c
    · simp [hB]
    · simp [hB]
  refine (congrArg _ (funext fun x => inner x)).trans ?_
  have hm : avg (Common.given (unif Fresh) fun x => Met tc (merge ⟨tc, P⟩ (values tc (w.pointsK ⟨tc, P⟩)) x)
      (checked tc γ) (spent tc γ)) (fun x => if (outs tc γ).shared (.noise τ) 0
        (merge ⟨tc, P⟩ (values tc (w.pointsK ⟨tc, P⟩)) x) = c then (1 : ℝ≥0∞) else 0) =
      avg (Prog.lawGuarded tc.row (fun τ => ((outs tc γ).revealed τ).isSome = true) tc.macCount.1)
        (fun F => if F (.noise τ) 0 = c then (1 : ℝ≥0∞) else 0) := by
    rw [← hfl, Tool.Hyb.avg_map]
    rfl
  rw [hm]
  exact PkCtl.coin_hit_guarded _ _ _ hτ ht c
end MoulinHelped.Packed.Ablation.Game.Cover
