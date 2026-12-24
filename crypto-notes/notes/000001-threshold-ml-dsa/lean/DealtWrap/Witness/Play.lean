import DealtWrap.Witness.Base
import DealtWrap.Proof.Run
import Gyre.Online.Proof.Top
import Gyre.Online.Witness.Play
/-! # The game can be played and won -/
noncomputable section
namespace DealtWrap.Witness
open Classical
open Finset hiding image
open Common hiding law
open Common.Regularity (hi lo hi_of lo_of centred_of cast16 dvd_of_cast hi_lo lo_range hi_add)
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (masks maskSample Short Bounds bounds scale_modq_apply InRange inRange_of_mem passOut pass cOf ctOf rest_eq
  rounded_key makeHint_eq law_bind law_sample law_pure law_map challengeOf_fixed)
open scoped BigOperators ENNReal
open Gyre.Online (mem_masks inRange_zero passOut_valid muOf wins valid law_matrix law_sample_mean law_bind' law_ret)

theorem accepted : Accepted := by
  intro H A s k mu h1 h2
  obtain ⟨x, σ, h⟩ := zero_accepted H A ⟨h1, h2⟩ k mu
  refine ⟨x, σ, ?_⟩
  simp only [law_sign, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨_, mem_masks inRange_zero, _, PMF.mem_support_uniformOfFintype _, _, PMF.mem_support_uniformOfFintype _, h.symm⟩

theorem passes_of_stored {A t c} (d : Drawn) (s : Pair) (e : stored .L A t c (d.view .L s c) = d.V) :
    Passes .V A t c (d.view .V s c) = Passes .L A t c (d.view .L s c) := by
  rw [Passes, Passes, e]
  rfl
theorem bothKinds : BothKinds := by
  intro A s o b xi u hs d c
  have same (h : ∀ i, 196 ≤ ((d.view .L s c).2.1 i).val ∧ ((d.view .L s c).2.1 i).val < M - 196) :
      Passes .V A (image A s) c (d.view .V s c) = Passes .L A (image A s) c (d.view .L s c) :=
    passes_of_stored d s (sameStored A s o b xi u hs h)
  exact ⟨fun ok => same (passes_iff.1 ok).1 ▸ ok, fun ok => (same (passes_iff.1 ok).1).symm ▸ ok⟩

theorem early_view (k : Kind) (d : Drawn) (s : Pair) (c) :
    early k (d.view k s c) = (d.w1, match k with | .V => some d.V | .L => none) := by cases k <;> rfl
theorem readOnce : ReadOnce := by
  intro H pk A s k c c'
  have e : Prod.fst <$> (twice k c c').serve (form.host (fun y => call y) (fixedHash H) pk (real (fixedHash H) A s)) ⟨[], []⟩ =
      sample masks >>= fun m => sample (draw A (maskSample A m)) >>= fun d =>
        pure (early k (d.view k s 0), some (late k (d.view k s c)), none) := rfl
  rw [e]
  simp only [law_bind, law_sample, law_pure, PMF.map_bind]
  refine congrArg _ (funext fun m => (PMF.bind_pure_comp _ _).symm.trans ?_ |>.symm)
  refine congrArg _ (funext fun d => ?_)
  simp only [Function.comp_apply]
  rw [early_view k d s c, early_view k d s 0]

attribute [local irreducible] Form.play
theorem game_val (H : Bytes → Out) (expandA : Rho → Mat) (strong : Bool) (B : form.Forger (.plain H expandA)) :
    (World.plain H expandA).Pr (game _ strong B) = (mean (unif Rho) fun rho => mean Stock.key fun s =>
      let pk := PK.of (rho, expandA rho) (image (expandA rho) s)
      Form.val ((real (fixedHash H) (expandA rho) s).law H pk) (wins H pk strong)
        (B ((rho, expandA rho), image (expandA rho) s)) ⟨[], []⟩).toReal := by
  refine congrArg ENNReal.toReal ?_
  refine (mean_ind_true _).symm.trans ((law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_)))
  refine (law_sample_mean _ _ _).trans (congrArg _ (funext fun s => ?_))
  exact (mean_ind_true _).trans (Form.play_eq H expandA strong B _ s _)

/-- The forger that signs one message, spoils one attempt, and searches for a signature on the empty message. -/
def search (H : Bytes → Out) (expandA : Rho → Mat) : form.Forger (.plain H expandA) := fun pk =>
  .ask (.inr (.sign .V [0])) fun _ => .ask (.inr (.spoil .L)) fun _ => .ask (.inr (.name 0 0)) fun _ =>
    .ret ([], epsilon fun σ => accepts (fixedHash H) 55 (.of pk.1 pk.2) [] σ = pure True)
theorem winnable : Winnable := by
  intro H expandA
  refine ⟨search H expandA, fun pk => ⟨show 1 ≤ 2 by decide, fun _ => ⟨show 1 ≤ 2 - 1 by decide, fun _ =>
    ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩,
    fun h => absurd ((h ((0, 0), 0)).2 (0, none)).1 (show ¬ 1 ≤ 1 - 1 by decide), fun strong => ?_⟩
  rw [game_val, mean_congr _ (g' := fun _ => 1) fun rho _ => ?_, mean_const, ENNReal.toReal_one]
  rw [mean_congr _ (g' := fun _ => 1) fun s hs => ?_, mean_const]
  have hs := Stock.key_short hs
  obtain ⟨x, σ, h⟩ := zero_accepted H (expandA rho) hs .V (muOf H (.of (rho, expandA rho) (image (expandA rho) s)) [])
  have e := epsilon_spec (p := fun σ => accepts (fixedHash H) 55 (.of (rho, expandA rho) (image (expandA rho) s)) [] σ = pure True)
    ⟨σ, passOut_valid (a := (rho, expandA rho)) hs (forward hs inRange_zero h).1⟩
  simp only [search, Form.val]
  refine (mean_congr _ (g' := fun _ => 1) fun r _ => (mean_congr _ (g' := fun _ => 1) fun r' _ => ?_).trans
    (mean_const _ _)).trans (mean_const _ _)
  rw [wins, valid, e, law_pure, PMF.pure_apply_self, one_mul]
  cases strong <;> exact ind_pos (by simp)

theorem replays : Replays := by
  intro H expandA k m out
  rw [game_val, mean_congr _ (g' := fun _ => 0) fun rho _ => ?_, mean_const, ENNReal.toReal_zero]
  rw [mean_congr _ (g' := fun _ => 0) fun s _ => ?_, mean_const]
  refine (mean_congr _ (g' := fun _ => 0) fun r _ => ?_).trans (mean_const _ _)
  exact (congrArg _ (ind_neg (by simp))).trans (mul_zero _)
end DealtWrap.Witness
