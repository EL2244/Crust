import MoulinMajority.Proof.Reduction.All
import MoulinMajority.Proof.Top
open MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority
open Classical Shared.Games Moulin.Proof Common
open Common (Gains Sends)
open Common.Hop (tools)

theorem under_of (simulated : Simulated) (profiles : Profiles) (clashes : Clashes) {G : Setup} (ok : G.Ok) {a : ℝ}
    (h1 : 1 < a) (h2 : a ≤ 2 ^ 16) (A : Adversary G Win) (v : Gains) (M : ℕ) (hv : v.Bounds Move.isOra A)
    (hs : Sends Move.isOra A M) : BoundAt G Chain.law21 a v M A := by
  have met := reduction.2.2.2.2.1
  have box := reduction.1.1
  obtain ⟨⟨ans, r⟩, Inv, w, m⟩ := profiles G
  have p := tools.passes _ _ _ _ _ _ _ _ (simulator G) _ _ id (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1
  have o := (tools.owns _ _ _ _ _ _ _ _ (simulator G) _ _ A M hs).1 _ _ (Chain.steps_below w)
  have o' := (tools.owns _ _ _ _ _ _ _ _ (simulator G) _ _ A M hs).1 _ _ m
  have r0 : 0 ≤ samplerFactor G := (Real.exp_pos _).le
  have one : (game (adversaryWins true)).chance A ≤ checkError G + samplerFactor G * bound G.caps Chain.law21 a
      (v.under id (1024 * (M + 2))) (32 * (M + 2)) ((simulator G).run A) :=
    (simulated G A ok).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (box _ _ a met.1 met.2 h1 h2 _ _ _ (p.1 ⟨GameState.init⟩ A v _ o hv) (p.2.1 A _ o')) r0))
  exact ⟨one, (clashes G A v M hv hs).trans (add_le_add one le_rfl)⟩

theorem bound_of (simulated : Simulated) (profiles : Profiles) (clashes : Clashes) : Bound := by
  intro G a ok h1 h2
  have u := under_of simulated profiles clashes ok h1 h2
  exact ⟨fun A v M hv hs => u A v M hv hs,
    fun A n M hn hs => u A _ M ((tools.meets _ _ _ _ Move.isOra).1 A n hn) hs,
    fun A n d h M hn hs => u _ _ M ((tools.meets _ _ _ _ Move.isOra).2 A n d h hn) hs⟩
end MoulinMajority
