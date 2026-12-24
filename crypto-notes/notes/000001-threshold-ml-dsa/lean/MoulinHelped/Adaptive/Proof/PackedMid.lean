import MoulinHelped.Adaptive.Proof.PackedBend
import MoulinHelped.Adaptive.Proof.PackedShift
/-! # The streams of a packed batch after the move of the deals and of the covers -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Patch
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Packed
variable {G : Setup} {D : Finset (Party G)} {j h : Party G} {X : Scene G} {δ : Bool → Vals}
variable (H : Due D j X) (hp : X.d.task.slots ≠ 0)
include H hp

theorem mid_packed (T : Table G) : letI := Bad.of D; mid D j X.crew X.d X.κ h δ T = T + (shift D j X.d δ +
    within D X.d (veilP X.d.task (carriers D j X.d) (X.veilMove T (T + shift D j X.d δ)))) := by
  obtain ⟨d, P, own, h₀, κ⟩ := X
  obtain rfl : P = d.task.plan := H.plan.1
  unfold mid
  rw [if_neg hp, add_assoc]
  rfl
theorem mid_point (T : Table G) (b : Bool) : SameAt (.point b) (T + shift D j X.d δ) (mid D j X.crew X.d X.κ h δ T) := by
  let := Bad.of D
  rw [mid_packed H hp, ← add_assoc]
  exact (SameAt.refl _ _).add fun a c => veil_off _ _ _ a c (by simp)
theorem mid_congr {T T' : Table G} (b : Bool) (e : SameAt (.point b) T T') :
    SameAt (.point b) (mid D j X.crew X.d X.κ h δ T) (mid D j X.crew X.d X.κ h δ T') := fun a c => by
  rw [mid_point H hp T b a c, mid_point H hp T' b a c]
  simp only [Pi.add_apply, e a c]
/-- Each table that agrees with the moved one on the streams of points bends the points. -/
theorem bends {T T' : Table G} (e : ∀ b, SameAt (.point b) (T + shift D j X.d δ) T') :
    letI := Bad.of D; X.Bends (bendK D j X.d.task δ) T T' := by
  let := Bad.of D
  refine ⟨fun i hi b hb => ?_, fun b => ?_, fun b c hc => ?_, fun b s hs => ?_⟩
  · rw [Scene.on, (e b).pointsK]
    exact (shift_points H hp T δ 0 (by rwa [corrupt_of] at hi) b).2 hb
  · exact ((rawBend_deg H hp b).map (cutL _)).of_eq fun e => (bendK_eq _ _ _).symm
  · rw [corrupt_of] at hc
    rw [bendK_eq, rawBend_fallen H b (inter_subset_inter_right H.ok.1 hc)]; exact (cutL _).map_zero
  · rw [bendK_eq, rawBend_slot H hp b s hs]; exact (cutL _).map_zero
theorem mid_covers (T : Table G) {i : Party G} (hi : i ∈ X.d.task.parties \ D) : letI := Bad.of D
    toldCovers X.d.task i (X.crew.holds (mid D j X.crew X.d X.κ h δ T) i) = toldCovers X.d.task i (X.crew.holds T i) ∧
    ∀ n < Packed.width X.d.task * coverDealings X.d.task, covers X.d.task i (X.crew.holds (mid D j X.crew X.d X.κ h δ T) i) n =
      covers X.d.task i (X.crew.holds T i) n + (X.veilMove T (T + shift D j X.d δ) (G.point i) n).1 := by
  let := Bad.of D
  have hi' : i ∈ X.d.task.parties \ G.corrupt := by rwa [corrupt_of]
  have hM : X.Bends (bendK D j X.d.task δ) (T, (0 : Party G → Fin 64 → Pair)).1 (T + shift D j X.d δ, (0 : Party G → Fin 64 → Pair)).1 :=
    bends H hp fun b => SameAt.refl _ _
  have hX := H.packed hp; have hK := H.known hp
  have K := (carriers_sub (D := D) (j := j) hp).trans (sdiff_subset_sdiff subset_rfl (subset_insert _ _))
  set V := X.veilMove T (T + shift D j X.d δ)
  have q : Packed.Quiet (shift D j X.d δ + within D X.d (veilP X.d.task (carriers D j X.d) V)) := fun a c hc => by
    have q₁ : shift D j X.d δ a c = 0 ∧ shift D j X.d δ c a = 0 := within_quiet _ _ a c hc
    have q₂ := within_quiet X.d (veilP X.d.task (carriers D j X.d) V) a c hc
    simp only [Pi.add_apply, q₁.1, q₁.2, q₂.1, q₂.2, add_zero, and_self]
  have l₁ (b) : Lifts X.d.task (carriers D j X.d) (shift D j X.d δ + within D X.d (veilP X.d.task (carriers D j X.d) V)) (.point b)
      (rawBend D j X.d.task δ b) := fun a ha c hc hca g => by
    rw [← shift_lifts H hp b a ha c hc hca g]
    simp only [Pi.add_apply, veil_off X.d _ V a c (u := .point b) (by simp), add_zero]
  have l₂ : Lifts X.d.task (carriers D j X.d) (shift D j X.d δ + within D X.d (veilP X.d.task (carriers D j X.d) V)) (.deal false) V := by
    have l := within_lifts (u := .deal false) (Z := veilP X.d.task (carriers D j X.d) V) (R := V) K (fun a c g hca => by
      rw [nth_veil_deal, coverCurve]; by_cases ha : a ∈ carriers D j X.d <;> simp [ha, hca])
      fun c hc => Scene.veil_fallen hX hM (by rwa [corrupt_of])
    intro a ha c hc hca g
    rw [← l a ha c hc hca g]
    have z : shift D j X.d δ a c (.deal false) = 0 := by
      simp only [shift, within, shiftAt, if_neg hp]
      split_ifs
      · exact sub_self (0 : Fin (2 ^ 21) → Twin)
      · rfl
    simp only [Pi.add_apply, z, zero_add]
  rw [mid_packed H hp]
  exact ⟨toldCovers_lift (H.setting hp) q T hi' (rawBend_deg H hp) l₁ (rawBend_slot H hp) (Scene.veil_deg hX hK hM) l₂
      fun s hs => Scene.veil_slot hX hK hM hs,
    fun n hn => covers_lift (H.setting hp) q T hi' (rawBend_deg H hp) l₁ (rawBend_slot H hp) (Scene.veil_deg hX hK hM) l₂
      (fun s hs => Scene.veil_slot hX hK hM hs) hn⟩

/-- The length of the sum in round m. -/
def reach (t : Task G) (m : ℕ) : ℕ := if m = 7 ∨ m = 13 ∨ m = 15 then Redraw.span t m else 0
omit H in
theorem side_packed (m : ℕ) : side X.d.task m = Redraw.padded X.d.task m := by simp only [side, Redraw.padded, hp, false_or]
/-- Each sum is a term in the points under the pad of its round. -/
theorem sum_form (T : Table G) (e : Party G → Fin 64 → Pair) {i : Party G} (hi : i ∈ X.d.task.parties) (m : ℕ) :
    (speech D X.crew X.d T e i m).sum = if i ∈ side X.d.task m then
      cut (reach X.d.task m, 0) (ofP (Redraw.term X.d.task X.d.reply m i (vals X.d.task i (holds D X.crew X.d T e i))) +
        padOver i (side X.d.task m) (holds D X.crew X.d T e i).streams (.opening (.ofNat 32 m))) else 0 := by
  let := Bad.of D
  have z (v : Vals) : cut (0, 0) v = 0 := by funext n; simp [cut]
  rw [speech_at H hp, side_packed hp]
  by_cases o : m = 7 ∨ m = 13 ∨ m = 15
  swap
  · rw [reach, if_neg o, z, ite_self]
    obtain l | rfl | rfl | ⟨l, l'⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | l := flight_cases m
    any_goals rfl
    · rw [sentAt_one l]
    · rw [sentAt_show l l']; exact if_neg (by omega)
    · omega
    · omega
    · rw [sentAt_lock l]
  rw [reach, if_pos o]
  obtain rfl | rfl | rfl := o
  · rw [sentAt_show (by omega) (by omega)]
    simp only [if_true, PartyState.padded, Redraw.padded, Redraw.span]
    split_ifs with hD
    · funext k
      simp only [cut, Nat.not_lt_zero, if_false]
      rfl
    · simp only [weightIn, padOver, if_neg hD, zero_smul, add_zero]; exact (cutL _).map_zero
  · rw [sentAt_thirteen, if_pos (show i ∈ Redraw.padded X.d.task 13 from hi)]; rfl
  · rw [sentAt_fifteen, if_pos (show i ∈ Redraw.padded X.d.task 15 from hi)]
    have : 16 * (plan X.d.task).fourth.len - 16 = Redraw.span X.d.task 15 := by
      change 16 * ((plan X.d.task).k2 + 1) - 16 = 16 * (plan X.d.task).k2; omega
    rw [this]; rfl
end MoulinHelped.Adaptive.Patch
