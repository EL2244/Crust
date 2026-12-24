import MoulinHelped.Model.Coordinator
/-! # Key consistency and identification without the term for the fast rounds, and stored shares -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Tight
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup}

/-- Reported shares lie on one valid key, but for 2^-329 for each run and 2^-146 for each key. -/
def KeyConsistent : Prop := ∀ (G : Setup) (A : Adversary G Unit), G.Ok → (game inconsistent).chance A ≤ G.maxRuns / 2 ^ 329 + G.maxKeys / 2 ^ 146
/-- Twice the check's error, and the term for each key. -/
def blameError (G : Setup) : ℝ := 2 * (G.maxRuns / 2 ^ 329) + G.maxKeys / 2 ^ 146
/-- No honest party is blamed, no two are paired, and each finding is true. -/
def NoHonestBlamed : Prop := ∀ (G : Setup) (B : Cheaters G) n, G.Ok → odds B n (fun (key, p, l, missed) => (∃ i ∈ p.blamed, i ∉ G.corrupt) ∨
  (∃ e ∈ p.disputes, Disjoint e G.corrupt) ∨ ∃ y ∈ l, ¬ y.2.Sound key.committee G.corrupt (G.corrupt ∪ missed) y.1) ≤ blameError G
/-- A failure gives a finding, but for 2^-22.88 times the cap on batches and phases. -/
def FailureGivesFinding : Prop := ∀ (G : Setup) (B : Cheaters G) n, G.Ok → odds B n (fun y => ∃ x ∈ y.2.2.1, ¬ x.2.Nonempty) ≤ n / 2 ^ (22.88 : ℝ)
/-- With few corrupt or late parties the failed sets stay within the bound. -/
def FailedSetsBounded : Prop := ∀ (G : Setup) (B : Cheaters G) n, G.Ok → odds B n (fun (key, p, l, missed) =>
  let K := (G.corrupt ∪ missed) ∩ G.members key.committee; let e := #(G.members key.committee) - G.minBatch key.committee
  K.card ≤ e ∧ (maxFailures (G.f key.committee) e K.card < l.countP (·.2.Nonempty) ∨ ∃ z, (p.pick key.committee z).2 = none)) ≤ blameError G
/-- For some key, the stored shares lie on no polynomials of degree f through one value with true tags. -/
def Apart (s : State G) : Prop := ∃ of, ¬ ∃ v : Vals, byCoef (369, 81) (fun b => shareBlock v b * tagKey v - tagAt v b) = 0 ∧
  ∀ x ∈ s.stored, x.2.1.keyNo = of → ∃ c : ℕ → Vals, c 0 = v ∧
    ∀ j ∈ G.members x.2.1.committee \ G.corrupt, ∀ y, (j, x.2.1, y) ∈ s.stored → y = curve (G.f x.2.1.committee) c (G.point j)
/-- All stored shares of a key, reported or not, lie on polynomials through one value with true tags, record by record. A
record with at most f shares binds nothing. -/
def Stored : Prop := ∀ (G : Setup) (A : Adversary G Unit), G.Ok → (game fun _ s => pure (decide (Apart s))).chance A ≤ G.maxRuns / 2 ^ 329
def Claims : Prop := KeyConsistent ∧ NoHonestBlamed ∧ FailureGivesFinding ∧ FailedSetsBounded ∧ Stored
end MoulinHelped.Tight
