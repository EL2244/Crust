import Gyre.Band.Circuit.Proof.Prepares
import Gyre.Band.Circuit.Proof.Finish
import Gyre.Band.Witness.Play
import Gyre.Circuit.Witness.Play
/-! # The circuit with wide masks ends on some tapes, and signs -/
noncomputable section
namespace Gyre.Band.Circuit.Witness
open Common hiding low
open Classical
open Gyre.Circuit (Circ KeyDraw places_lt slotX slotX_iff bitAt size_key nth)
open Gyre.Circuit.Witness (places_all places_none low low_sq bit_low nth_low)
attribute [local irreducible] List.range

theorem fits_low : ∃ h, Fits (seg fun _ => low) h := by
  obtain ⟨p, hp⟩ := places_all (n := 110405) (m := 110402)
    (P := fun i => (seg fun _ => low).a i * (seg fun _ => low).a i ≠ 0)
    (fun i hi => by rw [show (seg fun _ => low).a i = low from nth_low (by omega), low_sq]; exact one_ne_zero) (by norm_num)
  obtain ⟨slot, hs⟩ := places_all (n := 2830) (m := 2816)
    (P := fun k => ¬ IsSquare ((seg fun _ => low).sc k ^ 2 * slotX ((seg fun _ => low).bit p) k)) (fun k hk => by
      rw [show (seg fun _ => low).sc k = low from nth_low (by omega), sq, low_sq, one_mul]
      refine (slotX_iff (V := 0) (by norm_num) fun j _ => ?_).2 (by norm_num [q])
      have := places_lt hp (by norm_num) (23 * k + j)
      rw [Seg.bit, show (seg fun _ => low).a (p (23 * k + j)) = low from nth_low (by omega), bit_low]
      simp [bitAt]) (by norm_num)
  exact ⟨⟨p, slot⟩, hp, hs⟩
attribute [local irreducible] prepare finish Circ.run outcome openings
/-- Some tape gives a prepared attempt, after exactly ten rounds. -/
theorem ten_rounds (A : Mat) : ∃ (τ : Tape Fq) (r : Ready Fq), (prepare A τ).run.2 = some r ∧ (prepare A τ).run.1.length = 10 := by
  obtain ⟨h, hf⟩ := fits_low
  exact ⟨_, _, by rw [prepare_run A hf], by rw [prepare_run A hf]; rfl⟩
/-- Under every hash, matrix and key some tape gives a signature. -/
theorem signs_somewhere (H : Bytes → Out) (A : Mat) (k : KeyDraw) (mu : Bytes) : ∃ (τ : Tape Fq) (r : Ready Fq) (σ : Sig),
    (prepare A τ).run.2 = some r ∧ (finish H A (Common.image A k.key) (modq k.key.1) r mu).run.2 = some σ := by
  obtain ⟨τ, r, h1, -⟩ := ten_rounds A
  obtain ⟨Φ, hΦ⟩ := prepares A
  obtain ⟨x, σ, h⟩ := Band.accepted H A k.key r.d mu (size_key k).1 (size_key k).2
  rw [attempt_law, PMF.mem_support_map_iff] at h
  obtain ⟨δ, -, h⟩ := h
  exact ⟨(Φ (τ, δ)).1, δ.ready A r.d, σ, by rw [hΦ, h1]; rfl, by rw [finish_run, h]⟩
/-- The box game can be won: with no call, it is the game of the first setting. -/
theorem winnable (H : Bytes → Out) (E : Rho → Mat) (strong : Bool) :
    0 < (World.plain H E).Pr (game H E strong (Gyre.Circuit.Witness.search H)) := by
  refine (Gyre.Circuit.Witness.winnable H E strong).trans_eq (congrArg _ ?_)
  unfold game Gyre.Circuit.game
  refine congrArg _ (funext fun κ => ?_)
  rcases (Gyre.Circuit.keyPrepare κ).run with ⟨o, _ | k⟩ <;> rfl
end Gyre.Band.Circuit.Witness
