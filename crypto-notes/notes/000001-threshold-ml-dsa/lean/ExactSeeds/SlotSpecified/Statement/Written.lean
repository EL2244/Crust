import ExactSeeds.SlotSpecified.Statement.Claims
import ExactSeeds.SlotBatch.Statement.Written
/-! # The whole protocol on slots, on the engine as specified: the written draw

Under the guessed key the reduction runs the program of `SlotBatch.Statement.Written` in place of the conditional draw of `rule`. At a spoil of key
generation the simulator of the engine runs the written sampler. The step to the stock signer keeps one conditional draw, a uniform vector with given high bits (`ExactSeeds.Statement.Online`), which splits by coefficient.

**Limits.** The reduction is not written to the end. Right inverses of codes, the walk along digests, the test of offers and the pickers are named by their
properties. The written sampler of the engine also draws a value for each place. No claim counts the cost of the reduction, and no control plays a spoil. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified
open Classical Finset Function Common Common.Regularity Suite
open SlotRuns (Engine)
open SeedEngine.Specified (Sizes price)
open SeedEngine.Setup.Setting (Serves)
open scoped BigOperators

/-- **The bound of `Unforgeable` holds for the reduction that runs the program.** -/
def Written : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G)
    (h : ∀ A, (S.J A).D.Sound) (Z : Paging S) (P : SeedEngine.Setup.Setting) (T : Serves S.E Z.top.short P)
    (F : P.Dg → Z.top.short.Fn) (C : Finset G.H) (Q L r t β : ℕ) (z : Sizes) (η ε : ℝ) (strong : Bool)
    (m : SeedEngine.Setting.Counts) (n : Counts), P.Ok → Z.Fits expandA C z → m.names ≤ r + 1 → (∀ M, (S.J M).stepReads ≤ β) →
    (∀ M, reading Z M z n t ≤ η) → (∀ M, (S.J M).term (more n) z.k ≤ ε) → Γ.σ.delta < 1 →
  let W : World := .plain H expandA
  let U := Γ.setting
  let stock {B : Type} {RB : B → Type} (opens) (V : P.Simulator B RB) (A : Attacker Z P RB) :=
    Online.toStock W U L (Protocol.toOnline W Γ (written S.J h) C Q (toWritten S.J h W C (toOne T F opens V H C r A)))
  Bounded H C Q strong T F (Keeps · m n t) (fun opens V A => price Z.Y₀ S.X z (raw m) m.hashes (allReads G m n t β) + (r + 1) *
    ((n.batch.hashes + n.hashes : ℕ) / 2 ^ 256 + η + ε + G.bound (more n).runs z.k + U.theta ^ Q *
      ((if strong then W.suf65 true (L + 1) (stock opens V A) else W.euf65 true (L + 1) (stock opens V A)) +
        (𝔼 rho, min 1 (Q * (if strong then Further.strongTerm U L else U.term) (expandA rho))) + Q / 2 ^ 299))) ∧
  ∀ (B : Type) (RB : B → Type) opens (V : P.Simulator B RB) A pk, (stock opens V A pk).Calls Sum.isRight Q
end ExactSeeds.SlotBatch.Joined.Specified
