import MoulinHelped.Adaptive.OnBytes.Statement
/-! # The bounds on bytes from the step to ideal channels -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes
open Classical Common Finset Shared.Games Moulin.Proof
set_option exponentiation.threshold 600
variable {G : Setup}

theorem wins_outward (onMu : Bool) : Outward (Stand.wins (G := G) onMu) := fun o z z' f s op r => by
  have fl : z.fallen = z'.fallen := by unfold Stand.fallen; rw [f]
  have cnt (p : Party G × Transcript G → Bool) : z.w.runs.countP (fun a => p (a.party, a.transcript)) = z'.w.runs.countP fun a => p (a.party, a.transcript) := by
    have := congrArg (List.countP p) r
    rwa [List.countP_map, List.countP_map] at this
  have cap : z.Capped ↔ z'.Capped := by
    unfold Stand.Capped
    rw [fl, op]
    refine forall₂_congr fun D _ => and_congr_left' (forall_congr' fun t => ?_)
    rw [cnt fun y => letI := Bad.of D; decide (y.2.task.IsLeader y.1 ∧ y.2.task.cap.1 = t.cap.1)]
  unfold Stand.wins Stand.Counts
  rw [cap, fl, s]
theorem outward : VerdictsOutward := fun _ all onMu =>
  ⟨fun o z z' f s op r => by unfold stock; rw [wins_outward onMu o z z' f s op r], wins_outward onMu⟩
theorem counted_of (rc : ReducedCounts) {k : Kit G} {A : ByteAdversary G Win} {n M : ℕ} (h : Fits k A n M) :
    CountedFalls G (reduced (k := k) A) (2 * n + 8 * (M + 2)) (moves k M) := by
  obtain ⟨ok, sz, hn, c⟩ := h
  have m : 2 ^ 17 * (M + 2) ≤ moves k M := Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  have := sz.2.2.2.2
  exact ⟨sz, by omega, rc G k Win A n M ok c⟩
theorem carry (ci : ChannelsIdeal) {k : Kit G} {A : ByteAdversary G Win} {n M : ℕ} (h : Fits k A n M) (all : Bool) {x : ℝ}
    (hx : (gameFalls (stock all false)).chance (reduced (k := k) A) ≤ x) : (onBytes k (stock all false)).chance A ≤
      x + hashTerms k (2 * n + calls M) (calls M) + kemTerm k (stock all false) A (2 * n + calls M) :=
  (ci G k Win _ A n M h.1 (outward G all false).1 h.2.2.2).trans (add_le_add (add_le_add hx le_rfl) le_rfl)
section
variable (ci : ChannelsIdeal) (rc : ReducedCounts)
include ci rc
theorem unforgeable_of (u : Adaptive.Unforgeable) : Unforgeable := fun G _ _ _ _ h => carry ci h false (u G _ _ _ (counted_of rc h))
theorem secret_of (u : Adaptive.Secret) : Secret := fun G _ _ _ _ pre h => carry ci h true (u G _ _ _ pre (counted_of rc h))
theorem fromStock_of (u : Adaptive.UnforgeableFromStock) : UnforgeableFromStock := fun G _ _ _ _ h L pre S l₁ l₂ =>
  carry ci h false (u G _ _ _ (counted_of rc h) L pre S l₁ l₂)
theorem fromLattices_of (u : Adaptive.UnforgeableFromLattices) : UnforgeableFromLattices := fun G _ _ _ _ h =>
  carry ci h false (u G _ _ _ (counted_of rc h))
end
theorem figure_holds : Figure := fun G k n M => by
  intro c
  have key {a b e f : ℕ} (hn : n ≤ 2 ^ a) (hM : M ≤ 2 ^ b)
      (h1 : ((2 : ℝ) ^ 40 * (2 ^ b + 2)) / 2 ^ 256 + 7 * (2 * 2 ^ a + 2 ^ 40 * (2 ^ b + 2)) ^ 2 / 2 ^ 512 ≤ 1 / 2 ^ e)
      (h2 : 4 * (2 * 2 ^ a + (2 : ℝ) ^ 40 * (2 ^ b + 2)) / 2 ^ 256 ≤ 1 / 2 ^ f) :
      hashTerms k c (calls M) ≤ 1 / 2 ^ e + placeTerms k ∧ 4 * c / 2 ^ 256 ≤ 1 / 2 ^ f := by
    have hn' : (n : ℝ) ≤ 2 ^ a := by exact_mod_cast hn
    have hM' : (M : ℝ) ≤ 2 ^ b := by exact_mod_cast hM
    have m : (calls M : ℝ) ≤ 2 ^ 40 * (2 ^ b + 2) := by
      unfold calls; rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]; gcongr
    have c0 : 0 ≤ c := by positivity
    have hc : c ≤ 2 * 2 ^ a + 2 ^ 40 * (2 ^ b + 2) := add_le_add (by gcongr) m
    exact ⟨add_le_add (le_trans (by gcongr) h1) le_rfl, le_trans (by gcongr) h2⟩
  refine ⟨fun a b => ?_, fun a b => key a b (by norm_num) (by norm_num)⟩
  obtain ⟨u, v⟩ := key (e := 151) (f := 124) a b (by norm_num) (by norm_num)
  refine ⟨u, v, fun p => ?_⟩
  rw [sum_const, nsmul_eq_mul]
  have p' : (#k.pairs : ℝ) ≤ 2 ^ 14 := by exact_mod_cast p
  exact (mul_le_mul p' v (by positivity) (by positivity)).trans (by norm_num)
end MoulinHelped.Adaptive.OnBytes
