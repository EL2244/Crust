import Refine.ChainRelay.Spec.Queue
/-!
# What a set of peers draws from one holder
-/
namespace Refine.ChainRelay.Spec
variable (C : Conf)

/-- The bytes of parts in the Fill that a turn sends: all of it but the tag, the digest and the bitmap. -/
def Turn.parts (t : Turn) : ℕ :=
  match keptFor t.state t.ask, t.bill C with
  | some k, some b => b.message.length - (1 + C.size + (k.digests.length + 7) / 8)
  | _, _ => 0

/-- **The draw at a price.** Take at most x peers, and let each Fill to one of them have a price of x or more and a
certificate that is not repeated. Then these Fills hold in all at most N - 1 - f lengths of parts, and share lengths for
each announcement. In calm x is f, and the peers are the f cheaters. -/
def Drawn (events : List Event) (out : List Action) : Prop :=
  ∀ share len x (S : Finset ℕ), C.share = some share → (∀ t m k, Sent C events t m k → k.length ≤ len) → S.card ≤ x →
    (∀ t ∈ turns C events, t.ask.peer ∈ S → ∀ b ∈ t.bill C, x ≤ b.price ∧ b.repeated = false) →
    (((turns C events).filter (·.ask.peer ∈ S)).map (·.parts C)).sum ≤
      (C.n - 1 - C.faults) * len + share * len * out.countP (·.announces [])

/-- The turn sends a Fill at a price of x or more, for a certificate that is not repeated. -/
def Turn.dear (x : ℕ) (t : Turn) : Bool := (t.bill C).any fun b => x ≤ b.price ∧ b.repeated = false

/-- **The draw in any run.** Take at most x peers. Those Fills to them that have a price of x or more and a certificate
that is not repeated keep the bound of Drawn, whatever other Fills the run holds. The bound counts all announcements of
the run, calm or not, repeats included. -/
def Mixed (events : List Event) (out : List Action) : Prop :=
  ∀ share len x (S : Finset ℕ), C.share = some share → (∀ t m k, Sent C events t m k → k.length ≤ len) → S.card ≤ x →
    (((turns C events).filter fun t => t.ask.peer ∈ S ∧ t.dear C x).map (·.parts C)).sum ≤
      (C.n - 1 - C.faults) * len + share * len * out.countP (·.announces [])

end Refine.ChainRelay.Spec
