import RobustTools.Statement.BatchSimulator
import SeedEngine.Statement.Figures
/-! # Tools for robust signers on seeds: the side of the simulator of batches, and the bound at size -/
noncomputable section
namespace RobustTools
open Finset Function Classical Common
open SeedEngine (Setting)
open SeedEngine.Setting

/-- **The simulator stays on its side.** A draw, a start and a result are one call on the side of honest parties, and what follows a start
reads its answer and no private value. Before a message of a run, the fixed entry may be handed in for this run, once. All other
calls are those of the adversary. The claim is stated for the core over the functionality alone, without the two further hashes. -/
def BatchSide : Prop := ∀ (G : Setting) [G.Chosen] (E : Extra G) (X : G.Profile) (M : G.Program → G.Matching),
  let core : E.Core G.Both (Both.Ans G) E.Sim := Extra.simulator X M call
  let Gives (i : G.H) (n : ℕ) {α : Type} (p : Prog G.Both (Both.Ans G) α) : Prop :=
    p.Calls Sum.isLeft 1 ∧ p.Calls (fun | .inl u => decide (u ≠ .give i n fun _ => E.entry) | .inr _ => false) 0
  (∀ i s, core.draw i s = (·, s) <$> call (Sum.inl (User.draw i))) ∧ (∀ i n s, core.result i n s = call (Sum.inl (User.result i n))) ∧
  (∀ i x s, ∃ k : Option (G.Dg × ℕ) → Prog G.Both (Both.Ans G) _, (∀ a, (k a).Calls Sum.isLeft 0) ∧
    ∀ priv, core.start i x priv s = call (Sum.inl (User.start i x priv)) >>= k) ∧
  ∀ s i n, (∀ k k', (core.fix k k' s).Calls Sum.isLeft 0) ∧ Gives i n (core.go i n s) ∧ (∀ e, Gives i n (core.reply i n e s)) ∧
    (core.finish i n s).Calls Sum.isLeft 0 ∧ ∀ m u, (∀ b, (core.entry m i n b u s).Calls Sum.isLeft 0) ∧ (core.shows m i n u s).Calls Sum.isLeft 0

/-- **The bound at size.** Take the sizes and caps of the engine, with one modulus or two, salts and strings of 32 bytes, `2⁸⁰` roots, `2¹²⁸` calls on commitments and
on notes, and `2¹⁶¹` for all calls and digests of tallies. Then the bound is under `2⁻¹²⁰`. -/
def BatchBound : Prop := ∀ (G : Setting) [G.Chosen] (E : Extra G) (X : G.Profile) (l : ℕ), G.Sized l ∨ G.Paired l → G.Rings l X.rowed →
  Fintype.card E.Salt = 2 ^ 256 → Fintype.card E.Seed = 2 ^ 256 → E.least = q ^ 11 → ∀ (N : Extra.Counts) (link : ℕ), link ≤ 1 →
  let n : Committing.Counts := ⟨N.leaves, N.tops, N.starts + N.replies, N.roots, N.lists⟩
  (N.engine G).Capped X → N.roots ≤ 2 ^ 80 → E.commits.tries n ≤ 2 ^ 128 → E.commits.all n ≤ 2 ^ 161 →
  N.latches + Fintype.card G.H * N.readies ≤ 2 ^ 128 → E.bound X N link < 1 / 2 ^ 120

/-- **Batches at size.** At these sizes and caps, parties and simulator lie within `2⁻¹²⁰`. -/
def BatchesAtSize : Prop := ∀ (G : Setting) [G.Chosen] [Subsingleton G.Entry] [Subsingleton G.Read] (E : Extra G), G.Ok →
  ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M → (∀ x y, X.parse x = some y → Extra.Robust y.prog) →
  ∀ l, G.Sized l ∨ G.Paired l → G.Rings l univ → Fintype.card E.Salt = 2 ^ 256 → Fintype.card E.Seed = 2 ^ 256 → E.least = q ^ 11 →
  ∀ (α : Type) (A : Prog E.Call (Extra.Call.Ans E) α) (N : Extra.Counts), N.Bound A →
  let n : Committing.Counts := ⟨N.leaves, N.tops, N.starts + N.replies, N.roots, N.lists⟩
  (N.engine G).Capped X → N.roots ≤ 2 ^ 80 → E.commits.tries n ≤ 2 ^ 128 → E.commits.all n ≤ 2 ^ 161 →
  N.latches + Fintype.card G.H * N.readies ≤ 2 ^ 128 → statDist (E.real X A) (E.ideal X M A) < 1 / 2 ^ 120

end RobustTools
