import Freshet.Dealing.Statement.Unnumbered
import Freshet.Statement.Opened
/-! # Freshet: the joined bound, paid for the sessions that honest parties join

In the games of this folder the number of a session stands for its name `sid` in all oracles of the dealing. In the specification a name is a hash over
values of all parties, so the adversary forms a new one by one call, and may call the other hashes under it before any honest party hears of it. To play such
an adversary, `U` counts each name under which it calls an oracle. The bounds of `Dealing.Statement.Joined` pay the terms of the core `U K` times.

The bounds here pay them `K m` times, for an adversary that sends requests to honest parties in at most `m` sessions, which it picks among the `U` names as it
goes. Calls of oracles and submissions of corrupt dealers under other names are free. This is the count of keys in Theorem 1 of `proofs/freshet.md`. The
number `U` is left in one term, the guesses of hidden values in `lossDeal`. The games, the events and the premises are those of `UnforgeableLate` and
`Unnumbered.UnforgeableLate`, with all their limits. The reductions keep values only for names that
were called or opened, and their one search over sessions (`served`) needs the opened ones alone. A move that is no call counts as `K` more calls of `G` than there. -/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function

variable {G : Setting}
/-- The session in which a move sends a request to an honest party. -/
def Move.session : Move G → Option (Fin G.U) | .ask κ .. => some κ | _ => none
def Showing.Move.session : Showing.Move G → Option (Fin G.U) | .base x => x.session | .show κ _ => some κ | _ => none
/-- The bound for an adversary with requests in at most `m` sessions: forged identity keys, the loss of the dealing, the core's second bound for each of the
`K m` keys in the order in which they are made, and the loss of the locks. -/
def boundOpened (w : ℕ) (W : Widths) (eS e δ : ℝ) (𝒜 : Adversary G) (m qh qm : ℕ) : ℝ :=
  forged 𝒜 + lossDeal G (qh + qm * G.perMove) +
    ∑ n ∈ range (G.K * m), perKeyLate W eS e δ (G.coreCalls w qh qm) (Views.toNth n (toViews 𝒜)) +
    Views.lockLoss G.views (qh + (2 * G.N + 2 * G.K + 10) * qm)
/-- **The forgery theorem, paid for opened sessions.** -/
def UnforgeableOpened : Prop := ∀ (G : Setting) (w : ℕ), G.Fit → G.SchemeCalls w → ∀ (W : Widths) (eS μ e δ : ℝ),
  G.views.S.Fit W eS μ → 0 ≤ e → Core.Late.RawNear W e δ → 0 ≤ δ → ∀ (𝒜 : Adversary G) (m qh qm : ℕ),
  (∀ i, NamesAtMost Move.session m (𝒜 i) ∅) → (∀ i, (𝒜 i).Calls Move.isHash qh) → (∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) →
  chance 𝒜 Ending.Forged ≤ boundOpened w W eS e δ 𝒜 m qh qm
/-- **The same with leaves, on tables that name no session.** -/
def Unnumbered.UnforgeableOpened : Prop := ∀ (G : Setting) (w : ℕ), G.Fit → G.SchemeCalls w → ∀ (W : Widths) (eS μ e δ : ℝ),
  G.views.S.Fit W eS μ → 0 ≤ e → Core.Late.RawNear W e δ → 0 ≤ δ → ∀ (𝒜 : Showing.Adversary G) (m qh qm : ℕ),
  (∀ i, NamesAtMost Showing.Move.session m (𝒜 i) ∅) → (∀ i, (𝒜 i).Calls Showing.Move.isHash qh) →
  (∀ i, (𝒜 i).Calls (fun x => !Showing.Move.isHash x) qm) →
  Unnumbered.chance 𝒜 Ending.Forged ≤
    boundOpened w W eS e δ (Showing.toBase (Unnumbered.toNumbered 𝒜)) m (qh + G.D * qm) qm + Unnumbered.added G qh qm
/-- **What the solvers call**: as in `LateCalls`, at most `coreCalls + 4 L + 6` calls of `H` each. -/
def OpenedCalls : Prop := ∀ (G : Setting) (w : ℕ), G.SchemeCalls w → ∀ (W : Widths) (𝒜 : Adversary G) (qh qm : ℕ),
  (∀ i, (𝒜 i).Calls Move.isHash qh) → (∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) →
  ∀ (n : ℕ) (a : Rho × Mat) (t : Vec 6 Fq),
  (Core.Late.toKey W (Views.toNth n (toViews 𝒜)) a t).Calls (fun _ => true) (G.coreCalls w qh qm + 4 * G.L + 6) ∧
  ∀ guess, (Core.Late.toSis W guess (Views.toNth n (toViews 𝒜)) a t).Calls (fun _ => true) (G.coreCalls w qh qm + 4 * G.L + 6)
/-- **Each adversary meets the new premise**, at the number of all names and at the number of its moves that are no calls. The game plays no approval, so a smaller `m` is a premise on the adversary. -/
def OpensMet : Prop := ∀ (G : Setting) (𝒜 : Adversary G) (i), NamesAtMost Move.session G.U (𝒜 i) ∅ ∧
  ∀ qm, (𝒜 i).Calls (fun x => !Move.isHash x) qm → NamesAtMost Move.session qm (𝒜 i) ∅
end Freshet.Dealing
