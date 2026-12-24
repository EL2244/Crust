import MoulinMajority.Sealed.Adaptive.Keys.Quantum.Proof.Shape
import MoulinMajority.Sealed.Adaptive.Keys.Proof.Top
/-! # The quantum bounds from the steps -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Superposed
open Classical Common Common.Threshold Common.Hop Finset Moulin.Proof
open _root_.Adaptive.Tables (Box)
open MoulinMajority.Adaptive.OnBytes.Superposed (Walk near_mono)
open MoulinMajority.Adaptive.OnBytes.Superposed.Beside
open Moulin.Proof.Box (X)
set_option exponentiation.threshold 6000
variable {G : Setup} {α : Type} {W : Gear G} {fin : α → Seats W → X Bool} {A : Foe W α} {P : Finset (Party G × Party G)} {w : Walk} {c s : ℝ} {r q d h M : ℕ}

theorem ringed_meets (hG : G.Fit) (caps : Caps A P r q d h M) :
    (ringed fin A (h + own G M)).Meets kemRead (Law.Plain queried · 1) q d (h + own G M) ∧
      ∀ j, Quantum.Same ((codeOf (upper W fin)).run A.shadow j) ((ringed fin A (h + own G M)).shadow j) := by
  rw [Nat.add_comm]
  exact through_trimmed A false upper_pointwise caps.1 (upper_own hG caps.2.1)
theorem side_tabled : Quantum.Tabled (side fin) fun _ => true := (Quantum.Lift.lift.1.1 _ _ _).2 _
theorem ring_step (fair : RingIsFair) (m : Met w fin P r A c s q d h M) :
    Near ((OnBytes.ring (kit W P r) false).chance ((upper W fin).run A.shadow)) ((OnBytes.ring (kit W P r) true).chance ((upper W fin).run A.shadow))
      (w.root (kit W P r) c q d (h + own G M)) (w.rest (kit W P r) c s q d (h + own G M)) := by
  obtain ⟨⟨room, -, -, len⟩, caps, spread, holds, small⟩ := m
  obtain ⟨meets, same⟩ := ringed_meets (fin := fin) room.1 caps
  exact ring_near meets side_tabled (fun Γ => chance_through Γ _ same) len (upper_fair fair room.1 len caps.2.1).1
    (fun pk => Law.calls_mono (theirs_calls upper_pointwise (upper_own room.1 caps.2.1) pk) (Nat.le_add_left ..)) spread holds small
/-- The premises of the bounds in the game, around the reduction. -/
theorem game_premises (pick : Pick G α) (f : Fits W (q + d + h) M) (caps : Caps A P r q d h M) :
    let v := (Gains.quantum q d h).under (max · 1) (own G M); let B := (unlayer W pick).run A.shadow
    v.Bounds Act.isOra B ∧ Common.Sends Act.isOra B (moves M) ∧
      (∀ j ≤ 4096 * (moves M + 2), max 0 (v.search 1 j (1 / 2 ^ 512)) ≤ (Gains.quantum q d h).search 1 (own G M + 4096 * (moves M + 2)) (1 / 2 ^ 512)) ∧
      ∀ j ≤ 2 ^ 150, let E := v.freshE 1 j G.maxAttempts Moulin.Proof.Chain.eCell; 0 ≤ E ∧ E ≤ 1 / 2 ^ 4996 ∧ v.freshX 1 j G.maxAttempts Moulin.Proof.Chain.eCell ≤ √E := by
  intro v B
  obtain ⟨room, hs, hn, -⟩ := f
  refine ⟨both_gains pick room.1 caps.2.1 ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A q d h caps.1), ((counted_holds G α W pick).2.2 M A.shadow room.1 caps.2.1).2.1,
    fun j hj => ?_, fun j hj => ⟨?_, ?_, ?_⟩⟩ <;> simp only [v] <;> generalize own G M = o at *
  · simp only [Gains.under, max_self, one_mul]
    exact search_le q d h (by positivity) (by omega)
  · simp only [Gains.under, max_self]; simp only [Gains.quantum]; unfold Moulin.Proof.Chain.eCell; positivity
  · have := MoulinMajority.KeyOnly.fresh_small (n := 1 * q + (j + o + 1 * h)) (by omega) hs.2.2.2.1
    simp only [Gains.under, max_self, one_mul o]; simp only [Gains.quantum]; exact_mod_cast this
  · simp only [Gains.under, max_self]; exact le_rfl
theorem unforgeable_of (S : AllSteps) : UnforgeableQuantum := fun G W P r A w c s q d h M m => by
  obtain ⟨x0, e0⟩ := terms_nonneg (k := kit W P r) m.2.2.1 m.2.2.2.1.1 m.2.2.2.2
  have u := near_forgery S m.1.1 m.1.2.2.2 (mono_quantum q d h) (fun _ => collide_quantum _ _ _ _ (by positivity))
    ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A q d h m.2.1.1) m.2.1.2 x0 e0 (ring_step S.fair m)
  obtain ⟨a, b, c, e⟩ := game_premises (forging G) m.1 m.2.1
  refine near_mono u le_rfl (add_le_add ?_ le_rfl) le_rfl
  simpa only [Late.advantage_false, Gains.under, max_self, one_mul, Nat.add_comm (own G M), if_true] using Late.wins_of m.1.2.1 _ _ a b c e false
theorem secret_of (S : AllSteps) : SecretQuantum := fun G W P r A w c s q d h M pre m => by
  obtain ⟨x0, e0⟩ := terms_nonneg (k := kit W P r) m.2.2.1 m.2.2.2.1.1 m.2.2.2.2
  have u := near_exposure S m.1.1 m.1.2.2.2 (mono_quantum q d h) (fun _ => collide_quantum _ _ _ _ (by positivity))
    ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A q d h m.2.1.1) m.2.1.2 x0 e0 (ring_step S.fair m)
  obtain ⟨a, b, c, e⟩ := game_premises (naming G) m.1 m.2.1
  exact near_mono u le_rfl (add_le_add ((Late.Silent.signer_alone m.1.2.1 _ (naming_silent _) _ a b c e pre).trans_eq (add_zero _).symm) le_rfl) le_rfl
theorem playerCounts : PlayerCounts := fun _ _ _ _ _ _ _ _ _ _ _ _ hG caps =>
  let l := (ringed_meets hG caps).1
  ⟨⟨l.1, fun pub => caps_toBox answer_calls _ (l.2 pub.1) _⟩, side_tabled⟩
theorem solverCalls : SolverCalls := fun _ _ _ _ _ _ _ A _ _ _ _ hG caps =>
  let l := (ringed_meets hG caps).1
  ⟨⟨l.1, fun pub => (caps_toBox answer_opens _ (l.2 pub.1) _).mono (fun _ _ => trivial) le_rfl le_rfl le_rfl⟩, fun pub => live_toBox (l.2 pub.1)
    (live_cut _ ((through_live A upper_pointwise (fun _ _ => queried_silent) caps.1 (upper_decaps hG caps.2.1) _).mono (by simp)) _) _⟩
end MoulinMajority.Adaptive.Sealed.Keys.Superposed
