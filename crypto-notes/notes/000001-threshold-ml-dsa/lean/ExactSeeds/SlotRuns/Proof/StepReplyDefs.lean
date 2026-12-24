import ExactSeeds.SlotRuns.Proof.Check
import ExactSeeds.SlotRuns.Proof.Facts
import ExactSeeds.SlotRuns.Proof.Sums
/-! What the act of taking a reply changes in the ideal engine. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (chalOf hintOf stepAt HasSent Has Reach Keeps)
open Protocol (MayPass Sent Shows)
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st st' st₁ st₁' : X.St} {L : BoxLog X.G} {T : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G} {p : X.Pub} {pend : X.Pend} {u v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {i j : X.G.H} {n a g : ℕ}
  {k : Check} {c : Rg}

/-- The hosts of the two middle games. -/
abbrev leftHost (X : Setup) := beside (boxIdeal X.C) (ro X.G.uniform)
abbrev rightHost (X : Setup) (μ : X.G.Streams) := beside (X.inner (vaultReal μ)) (ro X.G.uniform)
/-- The two states agree but for errors and shown values. -/
def Same (st st' : X.St) : Prop := st = { st' with errors := st.errors, seen := st.seen }
/-- Party `i` has moved its run `n` on the request `r` from the view `v` to the view `w`, or has closed it. -/
structure Moved (st st₁ : X.St) (i : X.G.H) (n : ℕ) (r : RunReq X.Γ.N) (v w : List Reply) (live : Bool) : Prop where
  reach : Reach X.Γ X.C X.cap (hintOf X.Γ X.H X.pk) X.topOf st → Reach X.Γ X.C X.cap (hintOf X.Γ X.H X.pk) X.topOf st₁
  keeps : Keeps st st₁
  batches : st₁.batches = st.batches
  values : st₁.values = st.values
  errors : st₁.errors = st.errors
  old : (st.party i).runs[n]? = some ⟨r, true, v, true⟩
  pre : v <+: w
  runs : ∀ j, (st₁.party j).runs = if j = i then (st.party i).runs.set n ⟨r, true, w, live⟩ else (st.party j).runs
  tokens : ∀ j, ∀ y ∈ (st₁.party j).tokens, y ∈ (st.party j).tokens
  low : ∀ w' a g, w' <+: w → ¬ w' <+: v → stepAt X.Γ (hintOf X.Γ X.H X.pk) r w' = .low a g → Sent X.Γ X.C st₁ r w' →
    (r, w', a, .residues (lowOf st.values r w' a g)) ∈ st₁.seen
  band : ∀ w' a g D, w' <+: w → ¬ w' <+: v → stepAt X.Γ (hintOf X.Γ X.H X.pk) r w' = .band a g D →
    (r, w', a, .residues fun k => if k ∈ D then ((st.values.gate (r.gates.getD g default) k : ℤ) : Fq) else 0) ∈ st₁.seen
/-- The test of Verdict in the second game. -/
def Passes (m : X.Mem) (x : X.G.Log) (i : X.G.H) (u : X.G.Sight) (y : X.G.Ver) : Prop :=
  Others X.C u.req.O i (x.sent u.g) ∧ ∀ c, u.Tests X.t c →
    x.Sound X.t u c ∧ y c + offsetTo X.C X.A X.t m u i c - x.toward X.C u i i c = 0
/-- The check of the round of `u` may pass in the ideal engine. The check beside Mark passes after the reply to Mark. -/
def Allows (st : X.St) (u : X.G.Sight) : Prop := ∀ k a φ, u.check X.t = some (k, a) →
  MayPass X.Γ X.C st u.req (if k = .early then u.view ++ [.marks φ] else u.view) k a (X.topOf (u.req.attempts.getD a default) st.values)
end ExactSeeds.SlotRuns.Proof.Setup
