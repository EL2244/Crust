import ExactSeeds.Shares.Witness.ControlsOwnPads
import ExactSeeds.Shares.Witness.ControlsChecks
/-! # The controls on Verdict at a false reply to Low

The view after a false reply to Low meets the premises of the controls on blinds and pads. -/
noncomputable section
namespace ExactSeeds.Shares.Witness
open Classical Finset Function Common Engine
variable {Γ : Profile} {G : Engine Γ} {A : Mat} {t₀ : Vec 6 Fq} {d : Dealt G} {u : G.Sight} {C : Finset G.H} {l v : G.H}
  {a : Fin G.most} {g : ℕ} {ch : ℕ → Bytes × Chal}

/-- Let the reply to Low be the true one plus errors `δ` that do not cancel under the weights, and let the party go on to check 2. Its
tested wire is not zero. With one blind for all targets the move of the coordinator passes. With all blinds and pads in place each
function of the messages passes with chance at most `1/k`. -/
theorem false_low_verdict (V : G.Valid) (T : 2 * Γ.f < Γ.T) (h : C ⊆ G.plus.1) (low : AtLow Γ t₀ u a g ch) (hl : l ∈ u.req.O ∩ C)
    (hv : v ∈ u.req.O \ C) (μ known : G.Streams) (δ : Vec 6 Fq) (y : G.Dg × G.Coins) (bad : weighed (y.2 .long).1 δ ≠ 0) :
    let u' := u.next t₀ (lowReply a (trueLow A t₀ d (μ.mix C known) u a + δ)) ch y
    u'.step t₀ = .verdict .second a g → testedAt A d (μ.mix C known) u' .second a .long none none ≠ 0 ∧
      (∀ v₀ hid, let t := (oneBlind v₀ hid).mix C (oneBlind v₀ known)
        Passes A t₀ d t u' v (forged A t₀ d t (oneBlind v₀ known) u' l v)) ∧
      ∀ F : (G.H → G.Sent) → G.Ver, mean (unif G.Streams) (fun hid => let t := Streams.mix C { hid with mask := μ.mask } known
        ind (Passes A t₀ d t u' v (F fun j => speech A t₀ d t u' j))) ≤ 1 / Fintype.card (G.K .long) := by
  intro u' n
  have q : u'.check t₀ = some (Check.second, a.val) := by simp only [Sight.check, n]
  have ne : testedAt A d (μ.mix C known) u' .second a .long none none ≠ 0 := by
    rw [tested_next V low δ y n]; exact neg_ne_zero.2 bad
  exact ⟨ne, fun v₀ hid => blinds_shared (u := u') V h hl (mem_sdiff.1 hv).1 v₀ hid known, verdict_sound (u := u') V h hv μ known q
    ⟨_, _, q, .low 0, trivial⟩ (lies_tested V _ _) (by have := low.online; change _ < #u.req.O; omega) ne⟩
end ExactSeeds.Shares.Witness
