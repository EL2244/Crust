import MoulinMajority.Sealed.Adaptive.Moves.Quantum.Proof.Shape
import MoulinMajority.Sealed.Adaptive.Moves.Proof.Top
import MoulinMajority.Sealed.Adaptive.OnBytes.Tables.Claims
/-! # The quantum bounds on bytes from the steps -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Superposed
open Classical Common Common.Threshold Common.Hop Finset Moulin.Proof
open _root_.Adaptive.Tables (Box)
open MoulinMajority.Adaptive.OnBytes.Superposed (Walk near_mono)
open MoulinMajority.Adaptive.OnBytes.Superposed.Beside
open Moulin.Proof.Box (X)
set_option exponentiation.threshold 6000
variable {G : Setup} {α : Type} {T : Site} {K : MoulinMajority.Kem} {fin : α → Seats (gear K G) → X Bool} {A : Foe T K G α} {w : Walk} {c s : ℝ} {r q d h M : ℕ}

theorem above_reads (rel : Relays) (hG : G.Fit) (caps : Caps A r q d h M) :
    (above T fin).Own Threshold.Move.isOracle (tally true) A.shadow (4 * M + G.n + own G (M + G.n)) := by
  simpa only [Bool.toNat_true, one_mul, Nat.add_comm (own ..)] using above_own caps.2.1 ((rel G T K α).2.2 0 M r _ caps.2).1 fun _ => upper_own hG
theorem above_decaps (rel : Relays) (hG : G.Fit) (caps : Caps A r q d h M) : (above T fin).Own Threshold.Move.isOracle (tally false) A.shadow (2 ^ 8 * (M + G.n)) := by
  simpa only [Bool.toNat_false, zero_mul, add_zero] using above_own caps.2.1 ((rel G T K α).2.2 0 M r _ caps.2).1 fun _ => upper_decaps hG
theorem ring_step (rel : Relays) (fair : RingIsFair) (m : Met w fin r A c s q d h M) : let k := kit (gear K G) (pairs G) r; let B := (upper (gear K G) fin).run ((relay T K G α).run A.shadow)
    Near ((Adaptive.OnBytes.ring k false).chance B) ((Adaptive.OnBytes.ring k true).chance B) (w.root k c q d (reads G h M)) (w.rest k c s q d (reads G h M)) := by
  obtain ⟨-, ⟨room, -, -, len⟩, caps, spread, holds, small⟩ := m
  obtain ⟨meets, same⟩ := ringed_meets A caps.1 (above_reads (fin := fin) rel room.1 caps)
  have hM := ((rel G T K α).2.2 0 M r _ caps.2).2.1.1
  exact ring_near meets (tabled above_shape) (fun Γ => (chance_under above_shape Γ _ same).trans (congrArg _ (tools.composes ..))) len (upper_fair fair room.1 len hM).1
    (fun pk => Law.calls_mono (theirs_calls upper_pointwise (tally_true ▸ upper_own room.1 hM) pk) (by unfold reads; omega)) spread holds small
theorem relay_gains (rel : Relays) (caps : Caps A r q d h M) : (relayed q d h (4 * M + G.n)).Bounds Threshold.Move.isOracle ((relay T K G α).run A.shadow) :=
  (tools.passes _ _ _ _ _ _ _ _ (relay T K G α) _ _ _ (rel G T K α).2.1).1 ⟨(fun _ => [], fun _ => [], fun _ => [])⟩ _ _ _ ((rel G T K α).2.2 0 M r _ caps.2).1
    ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A q d h caps.1)
/-- The premises of the bounds in the game, around the relay and the reduction. -/
theorem game_premises (rel : Relays) (pick : Pick G α) (f : Fits (gear K G) (2 * (q + d + h) + 4 * M + G.n) (M + G.n)) (caps : Caps A r q d h M) :
    let m := M + G.n; let u := relayed q d h (4 * M + G.n); let v := u.under (max · 1) (own G m); let B := (unlayer (gear K G) pick).run ((relay T K G α).run A.shadow)
    v.Bounds Act.isOra B ∧ Common.Sends Act.isOra B (moves m) ∧
      (∀ j ≤ 4096 * (moves m + 2), max 0 (v.search 1 j (1 / 2 ^ 512)) ≤ u.search 1 (own G m + 4096 * (moves m + 2)) (1 / 2 ^ 512)) ∧
      ∀ j ≤ 2 ^ 150, let E := v.freshE 1 j G.maxAttempts Moulin.Proof.Chain.eCell; 0 ≤ E ∧ E ≤ 1 / 2 ^ 4996 ∧ v.freshX 1 j G.maxAttempts Moulin.Proof.Chain.eCell ≤ √E := by
  intro m u v B
  obtain ⟨room, hs, hn, -⟩ := f
  have hM := ((rel G T K α).2.2 0 M r _ caps.2).2.1.1
  replace hn : 2 * (q + d + h) + (4 * M + G.n) + own G m ≤ 2 ^ 258 := by simpa only [Nat.add_assoc] using hn
  refine ⟨both_gains pick room.1 hM (relay_gains rel caps), ((counted_holds G α _ pick).2.2 _ _ room.1 hM).2.1, fun j hj => ?_, fun j hj => ⟨?_, ?_, ?_⟩⟩ <;>
    simp only [v, u] <;> generalize own G m = o at * <;> generalize 4 * M + G.n = n at *
  · show max 0 ((relayed q d h n).search (max 1 1) (j + 1 * o) _) ≤ _
    rw [max_self 1]
    exact search_relayed q d h n (by positivity) (by omega)
  · simp only [Gains.under, max_self]; simp only [Gains.quantum]; unfold Moulin.Proof.Chain.eCell; positivity
  · have := MoulinMajority.KeyOnly.fresh_small (n := (1 + 1) * q + (j + 1 * o + 1 * n + (1 + 1) * h)) (by omega) hs.2.2.2.1
    simp only [Gains.under, max_self]; simp only [Gains.quantum]; exact_mod_cast this
  · simp only [Gains.under, max_self]; exact le_rfl
/-- The last step, from the process to the game on bytes. -/
theorem near_bytes {p p' x y : ℝ} (m : Met w fin r A c s q d h M) (t : p ≤ p' + byteTerm K G) (l : x ≤ y) (x0 : 0 ≤ x) :
    let m := M + G.n; let v := relayed q d h (4 * M + G.n); let o := own G m; let k := kit (gear K G) (pairs G) r; let n := reads G h M
    Near p' x (rootTerm v G o m + w.root k c q d n) (addedTerm v G o m + (#(pairs G) * r ^ 2 * K.clash + w.rest k c s q d n)) →
      Near p y (rootTerm v G o m + w.root k c q d n) (addedTerm v G o m + w.rest k c s q d n + #(pairs G) * r ^ 2 * K.clash + byteTerm K G) := by
  intro m' v o k n u
  obtain ⟨a, b⟩ := terms_nonneg (k := k) m.2.2.2.1 m.2.2.2.2.1.1 m.2.2.2.2.2
  have a' : 0 ≤ rootTerm v G o m' := by simp only [v, rootTerm, Gains.under, Gains.quantum]; positivity
  have b' : 0 ≤ addedTerm v G o m' := by simp only [v, addedTerm, Gains.under, Gains.quantum]; positivity
  have k0 : 0 ≤ sameKey K := ENNReal.toReal_nonneg
  exact near_mono (near_add t u (add_nonneg x0 (add_nonneg b' (add_nonneg (clash_nonneg (gear K G) ..) b))) (add_nonneg a' a) (by unfold byteTerm; positivity)) le_rfl
    (add_le_add l (le_of_eq (by ring))) le_rfl
section
variable (S : AllSteps) (t : ToProcess) (rel : Relays)
include S t rel
theorem unforgeable_of : UnforgeableQuantum := fun G T K r A w c s q d h M m => by
  obtain ⟨x0, e0⟩ := terms_nonneg (k := kit (gear K G) (pairs G) r) m.2.2.2.1 m.2.2.2.2.1.1 m.2.2.2.2.2
  obtain ⟨a, b, c, e⟩ := game_premises rel (forging G) m.2.1 m.2.2.1
  refine near_bytes m ((t G T K m.2.1.1.1 m.1).1 _) ?_ (chance_nonneg ..) (near_forgery S m.2.1.1 m.2.1.2.2.2 (mono_relayed ..) (fun _ => collide_relayed _ _ _ _ _ (by positivity))
    (relay_gains rel m.2.2.1) ((rel G T K _).2.2 0 M r _ m.2.2.1.2).2.1 x0 e0 (ring_step rel S.fair m))
  simpa only [Late.advantage_false, Gains.under, max_self, one_mul, Nat.add_comm (own G (M + G.n)), if_true] using Late.wins_of m.2.1.2.1 _ _ a b c e false
theorem secret_of : SecretQuantum := fun G T K r A w c s q d h M pre m => by
  obtain ⟨x0, e0⟩ := terms_nonneg (k := kit (gear K G) (pairs G) r) m.2.2.2.1 m.2.2.2.2.1.1 m.2.2.2.2.2
  obtain ⟨a, b, c, e⟩ := game_premises rel (naming G) m.2.1 m.2.2.1
  exact near_bytes m ((t G T K m.2.1.1.1 m.1).2 _) ((Late.Silent.signer_alone m.2.1.2.1 _ (naming_silent _) _ a b c e pre).trans_eq (add_zero _).symm) (chance_nonneg ..)
    (near_exposure S m.2.1.1 m.2.1.2.2.2 (mono_relayed ..) (fun _ => collide_relayed _ _ _ _ _ (by positivity))
      (relay_gains rel m.2.2.1) ((rel G T K _).2.2 0 M r _ m.2.2.1.2).2.1 x0 e0 (ring_step rel S.fair m))
end
theorem playerCounts (rel : Relays) : PlayerCounts := fun _ _ _ _ _ _ _ A _ _ _ _ hG caps =>
  let l := (ringed_meets A caps.1 (above_reads rel hG caps)).1
  ⟨⟨l.1, fun pub => caps_toBox answer_calls _ (l.2 pub.1) _⟩, tabled above_shape⟩
theorem solverCalls (rel : Relays) : SolverCalls := fun _ _ T _ fin _ _ A _ _ _ _ hG caps =>
  let l := (ringed_meets A caps.1 (above_reads rel hG caps)).1
  ⟨⟨l.1, fun pub => (caps_toBox answer_opens _ (l.2 pub.1) _).mono (fun _ _ => trivial) le_rfl le_rfl le_rfl⟩, fun pub => live_toBox (l.2 pub.1)
    (live_cut _ ((through_live (L := lay (above T fin)) A ring_pointwise (fun _ _ => queried_silent) caps.1 (own_lay (above_decaps rel hG caps)) _).mono (by simp)) _) _, side_pointwise above_shape⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Superposed
