import Block.Engine.Proof.FormCalc
import Block.Engine.Proof.RunInv
/-! # The first two messages of a party, and what the runs of blocks hold of toss 1 -/
open Common
noncomputable section
namespace MoulinBlock.Engine.Toss
open Classical Finset
variable {G : Setup} {β : Type}

/-- After the first reply the party stops, or it opens a uniform piece of toss 1, and what it keeps lists the signs of the reply. -/
inductive Second : PartyProg G (Option (Kept G)) → Prop
  | stop : Second (.ret none)
  | coin {n k} : (∀ i, Second (k i)) → Second (.coin n k)
  | draw {l k} : (∀ z, Second (k z)) → Second (.ask (.draw l) k)
  | toss {m : Sent G} {k : Got G → PartyProg G (Option (Kept G))} : m.echo = some .one →
      (∀ got, Hiding.Ends (fun κ => κ.signs = got.coin.1.2) (k got)) →
      Second (Coin.unif (Coins G) >>= fun v => .ask (.send { m with coin := some v }) k)
/-- The party stops, or it sends a first message with no echo. -/
inductive First : PartyProg G (Option (Kept G)) → Prop
  | stop : First (.ret none)
  | coin {n k} : (∀ i, First (k i)) → First (.coin n k)
  | draw {l k} : (∀ z, First (k z)) → First (.ask (.draw l) k)
  | send {m : Sent G} {k : Got G → PartyProg G (Option (Kept G))} : m.echo = none → (∀ got, Second (k got)) →
      First (.ask (.send m) k)
/-- The run is that of `i₀` in a block. -/
def Block (a : Run G) : Prop := a.dg.1.kind matches .batch .. ∧ a.Leads
/-- The list `L` holds, under the number of each run of a block that opened toss 1, the image of its signs. -/
structure Inv (φ : Signs → β) (ρ : Rules G) (w : World G) (L : List (ℕ × β)) : Prop where
  sane : w.Sane ρ
  keys : ∀ p ∈ L, ∃ a ∈ w.runs[p.1]?, a.dg.2 ≠ []
  zero : ∀ (c : ℕ) a, w.runs[c]? = some a → Block a → a.dg.2 = [] →
    a.kept = none ∧ ∀ e k, a.wait = some (e, k) → e = none ∧ ∀ got, Second (k got).run
  late : ∀ (c : ℕ) a, w.runs[c]? = some a → Block a → a.dg.2 ≠ [] → (∀ κ ∈ a.kept, L.lookup c = some (φ κ.signs)) ∧
    ∀ e k, a.wait = some (e, k) → (∀ got, Hiding.Ends (fun κ => L.lookup c = some (φ κ.signs)) (k got).run) ∨
      e = some .one ∧ ∀ got : Got G, got.coin = w.coin .one a.dg → Hiding.Ends (fun κ => L.lookup c = some (φ κ.signs)) (k got).run
end MoulinBlock.Engine.Toss
