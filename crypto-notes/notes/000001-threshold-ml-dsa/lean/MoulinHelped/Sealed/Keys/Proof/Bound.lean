import MoulinHelped.Sealed.Keys.Claims
import MoulinHelped.Sealed.Keys.Proof.Top
import MoulinHelped.LateNames.Proof.KeyOnly
/-! # The key-only bound around the reduction -/
noncomputable section
namespace MoulinHelped.Sealed.Keys
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority Moulin.Proof
set_option exponentiation.threshold 6000

theorem steps_le {G : Setup} {M} (room : Room G M) (s : Clean.Sizes G (moves M)) : M ≤ 2 ^ 64 := room.2.2.1.trans s.2.1
theorem unforgeable_of (h : ToLate) (u : LateNames.Unforgeable) : Unforgeable := fun G W n M A ⟨room, s, c⟩ a m => by
  intro _
  have k := counted_holds G W n M A room.1 a m
  exact (h G W n M A room (steps_le room s) a m).trans (add_le_add (u G _ _ _ _ ⟨room.1, s, c, k.1, k.2.1⟩ k.2.2) le_rfl)
theorem quantum_of (h : ToLateQuantum) (sim : SimulatedLate) : UnforgeableQuantum := fun G W n d k M A ⟨room, hs, hn⟩ caps m => by
  intro N v c
  refine near_up (h G W n d k M A room (steps_le room hs) caps m) le_rfl (add_le_add ?_ le_rfl)
  rw [← KeyOnly.bound_eqLate]
  obtain ⟨hv', hS⟩ := unlayer_passes (W := W) (pick := passedOn G) room.1 m
  replace hv' : (v.under (max · 1) c).Bounds Move.isOra _ := hv' _ ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d k caps)
  replace hn : n + d + k + c ≤ 2 ^ 258 := hn
  clear_value c
  refine (KeyOnly.wins_of_sim sim room.1 hs.1 hs.2.1 hs.2.2.1 (hs.2.2.2.trans (by norm_num)) _ _ hv' hS (tests_by room.1 m)
    (e := v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) (fun j hj => ?_) (fun j hj => ⟨?_, ?_, ?_⟩) false).2.trans (le_of_eq ?_)
  · simp only [Gains.under, max_self, one_mul]
    exact search_le n d k (by positivity) (by omega)
  · simp only [Gains.under, max_self, v]; simp only [Gains.quantum]; unfold Moulin.Proof.Chain.eCell; positivity
  · have := KeyOnly.fresh_small (n := 1 * n + (j + c + 1 * k)) (by omega) hs.2.2.1
    simp only [Gains.under, max_self, one_mul c, v]; simp only [Gains.quantum]; exact_mod_cast this
  · simp only [Gains.under, max_self]; exact le_rfl
  · simp only [Gains.under, max_self, one_mul, N, Nat.add_comm c]; rfl
theorem pointwise_holds : Pointwise := fun G W => ⟨fun x s u => let ⟨f, e, w⟩ := unlayer_profile (pick := passedOn G) x s u; ⟨f, Made.weigh_plain (w 1), e⟩,
  unlayer_profile (pick := passedOn G), fun M A hG hM => unlayer_own (pick := passedOn G) (o := 1) (m := 0) hG _ (fun _ => le_rfl) (fun x w => by simpa using w) hM (by
    have := fee_le G M; have : fee G 1 (3 * 0) 0 0 * M ≤ fee G 1 0 1 0 * M := Nat.mul_le_mul_right _ (by unfold fee; omega); omega)⟩
end MoulinHelped.Sealed.Keys
