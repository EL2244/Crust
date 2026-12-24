import Common.Hops.Proof.ToolsHold
import MoulinHelped.Proof.ByteJoin
import MoulinHelped.Proof.Game.Real
open Common.Hop
noncomputable section
namespace MoulinHelped.Byte
open Classical Finset Shared.Games Moulin.Proof MoulinHelped
open Common (Layer Gains Sends)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

theorem real_bound (rc : ReducedCounts) (linked : ChannelsIdeal) (bound : Bound) : ByteMove.Bound := by
  intro G k a hk ha1 ha2
  have each : ∀ (A : ByteAdversary G Win) (v : Gains) (M : ℕ), v.Bounds ByteMove.isOra A → Sends ByteMove.isOra A M →
      let u := ((v.under (2 * ·) (2 ^ 3 * (M + 2))).under id 0).under (max · 1) 0; let N := 2 ^ 30 * (M + 2) + 2
      let x := checkError G + samplerFactor G * MoulinMajority.Reduction.bound G.caps Chain.law21 a (u.under id (1024 * N)) (32 * N) ((simulator G).run (reduced (k := k) A))
      Close (k := k) (adversaryWins true) v M A x ∧ Close (k := k) (adversaryWins false) v M A (x + u.collide 1 (1024 * N) (1 / 2 ^ 512)) := by
    intro A v M hv hM
    obtain ⟨hu, hs⟩ := rc G k Win hk A v M hv hM
    obtain ⟨U1, U2⟩ := (bound G a hk.1 ha1 ha2).1 (reduced (k := k) A) _ (2 ^ 30 * (M + 2)) hu hs
    exact ⟨close_mono ((linked G k Win (adversaryWins true) hk (unpadded_verdict _)).1 A v M hv hM) U1,
      close_mono ((linked G k Win (adversaryWins false) hk (unpadded_verdict _)).1 A v M hv hM) U2⟩
  refine ⟨each, fun A n M hn hM => each A _ M ((tools.meets _ _ _ _ _).1 A n hn) hM, fun A n d h M hA hM =>
    each A.shadow _ M ((tools.meets _ _ _ _ _).2 A n d h hA) hM⟩

theorem real_keyWhole (linked : ChannelsIdeal) (keyWhole : KeyConsistent) : ByteMove.KeyConsistent := by
  intro G k hk
  obtain ⟨l1, l2, l3⟩ := linked G k Unit inconsistent hk unpadded_broken
  have K (A : ByteAdversary G Unit) : (game inconsistent).chance (reduced (k := k) A) ≤ checkError G + G.maxKeys / 2 ^ 146 := keyWhole G _ hk.1
  exact ⟨fun A v M hv hM => close_mono (l1 A v M hv hM) (K A), fun A n M hn hM => close_mono (l2 A n M hn hM) (K A),
    fun A n d h M hA hM => close_mono (l3 A n d h M hA hM) (K A.shadow)⟩
end MoulinHelped.Byte
