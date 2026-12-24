import Common.Hops.Proof.ToolsHold
import MoulinMajority.Model.Bytes.Game
open Common Common.Hop
noncomputable section
namespace MoulinMajority.Byte
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open Common (Layer Gains Sends)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α : Type}

def ReducedCounts : Prop := ∀ (G : Setup) (k : Kit G) (α : Type), k.Ok → ∀ (A : ByteAdversary G α) (v : Gains) (M : ℕ),
  v.Bounds ByteMove.isOra A → Sends ByteMove.isOra A M →
    (((v.under (2 * ·) (2 ^ 3 * (M + 2))).under id 0).under (max · 1) 0).Bounds Move.isOra (reduced (k := k) A) ∧
    Sends Move.isOra (reduced (k := k) A) (2 ^ 30 * (M + 2))

theorem close_mono {k : Kit G} {last : α → State G → X Bool} {v : Gains} {M : ℕ} {A : ByteAdversary G α} {x y : ℝ}
    (h : Close (k := k) last v M A x) (l : x ≤ y) : Close (k := k) last v M A y := by
  unfold Close Near at *
  refine h.trans ?_
  gcongr

theorem real_bound (rc : ReducedCounts) (linked : ChannelsIdeal) (bound : Bound) : ByteMove.Bound := by
  intro G k a hk ha1 ha2
  have each : ∀ (A : ByteAdversary G Win) (v : Gains) (M : ℕ), v.Bounds ByteMove.isOra A → Sends ByteMove.isOra A M →
      let u := ((v.under (2 * ·) (2 ^ 3 * (M + 2))).under id 0).under (max · 1) 0; let N := 2 ^ 30 * (M + 2) + 2
      let x := checkError G + samplerFactor G * Reduction.bound G.caps Chain.law21 a (u.under id (1024 * N)) (32 * N) ((simulator G).run (reduced (k := k) A))
      Close (k := k) (adversaryWins true) v M A x ∧ Close (k := k) (adversaryWins false) v M A (x + u.collide 1 (1024 * N) (1 / 2 ^ 512)) := by
    intro A v M hv hM
    obtain ⟨hu, hs⟩ := rc G k Win hk A v M hv hM
    obtain ⟨U1, U2⟩ := (bound G a hk.1 ha1 ha2).1 (reduced (k := k) A) _ (2 ^ 30 * (M + 2)) hu hs
    exact ⟨close_mono ((linked G k Win (adversaryWins true) hk).1 A v M hv hM) U1,
      close_mono ((linked G k Win (adversaryWins false) hk).1 A v M hv hM) U2⟩
  refine ⟨each, fun A n M hn hM => each A _ M ((tools.meets _ _ _ _ _).1 A n hn) hM, fun A n d h M hA hM =>
    each A.shadow _ M ((tools.meets _ _ _ _ _).2 A n d h hA) hM⟩

theorem real_keyWhole (linked : ChannelsIdeal) (keyWhole : KeyConsistent) : ByteMove.KeyConsistent := by
  intro G k hk
  obtain ⟨l1, l2, l3⟩ := linked G k Unit inconsistent hk
  have K (A : ByteAdversary G Unit) : (game inconsistent).chance (reduced (k := k) A) ≤ checkError G + G.maxKeys / 2 ^ 146 := keyWhole G _ hk.1
  exact ⟨fun A v M hv hM => close_mono (l1 A v M hv hM) (K A), fun A n M hn hM => close_mono (l2 A n M hn hM) (K A),
    fun A n d h M hA hM => close_mono (l3 A n d h M hA hM) (K A.shadow)⟩
end MoulinMajority.Byte
