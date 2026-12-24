import LargeTables.Statement.Programs.Joined
import LargeTables.Statement.Engine.Honest
import MoulinCores.Statement.Engine.Counted

/-! # What the witnesses of the premises are built from -/
noncomputable section
namespace LargeTables.Witness
open Common Finset Function Classical SeedEngine LargeTables.Setting LargeTables.Run

/-- The program with another layout of its check. -/
def relaid {G : Setting} (P Q : G.Program) : G.Program := { P with
  pair := Q.pair, scale := Q.scale, formPair := Q.formPair, formScale := Q.formScale, blocks := Q.blocks, entry := Q.entry, lead := Q.lead, atX := Q.atX, atY := Q.atY }
/-- The program with another supply. -/
def resupplied {G : Setting} (P : G.Program) (draft : G.H → G.Streams × G.Priv →+ G.Drafts) (list : G.H → G.Streams × G.Priv →+ G.Listed) : G.Program :=
  { P with draft := fun _ => draft, list := fun _ => list }
/-- **Each program has a layout** with at most the allowed number of levels, each of 1 to 8 blocks, if the weights have a name for each row and wire and 8^L entries hold all products.
The proof takes L levels of 8 blocks. -/
def LayoutExists : Prop := ∀ (G : Setting) (P : G.Program) (K L : ℕ), 1 ≤ L → L ≤ G.top →
  (∀ ρ, Fintype.card (G.Row ρ) ≤ Fintype.card G.A ∧ 2 * Fintype.card (G.Held ρ) ≤ Fintype.card G.A ∧ Fintype.card (G.Row ρ) * K + 2 ≤ 8 ^ L) →
  (∀ ρ y (z : G.Row ρ), (P.row y z).length ≤ K) → ∃ Q : G.Program, ∀ ρ, let P' := relaid P Q
    P'.blocks ρ ≠ [] ∧ (P'.blocks ρ).length ≤ G.top ∧ (∀ b ∈ P'.blocks ρ, 1 ≤ b ∧ b ≤ 8) ∧ P'.Laid ρ ∧ P'.Separates ρ
/-- The domain is a direct summand. -/
def Splits {H σ : Type} [Fintype σ] {k : Ring H σ} (h : k.Shape) : Prop := ∃ π : (σ → k.P) →+ σ → k.P, (∀ m, π m ∈ h.domain) ∧ ∀ m ∈ h.domain, π m = m
/-- Under each digest g the supply of P is a dealing on pair keys, whose dealers are those that dl names for g, or feed a chosen wire. Its corrections are additive. -/
def OnPairs {G : Setting} (dl : G.Dg → Fin 1 ⊕ Fin G.f ↪ G.H) (P : G.Program) : Prop :=
  (∃ D : G.Dg → G.Dealing, ∀ g, (D g).Serves P g ∧ (D g).Apart ∧ (D g).Codes P ∧ (∀ i, ((D g).pool i).Meets) ∧ (∀ C', #C' = G.f → ∀ i, ((D g).pool i).Onto C') ∧
    ∀ i c, ((D g).pool i).dealer c ∈ Set.range (dl g) ∨ ∃ ρ x feed, P.role ρ x = .chosen feed ∧ feed (((D g).pool i).dealer c) ≠ 0) ∧
  P.Local ∧ ∃ fix : G.Dg → (G.H → G.Listed) →+ G.H → G.Drafts, P.Corrects fun g => fix g
/-- **Each good program has a supply on pair keys,** for each rule that names f + 1 distinct dealers for each digest, if streams and lists have room and domains are
direct summands. The rings are modulo powers of 2 or modulo primes. -/
def SupplyExists : Prop := ∀ (G : Setting) (P : G.Program) (key : G.H → G.H → G.Key) (read : G.St →+ Fin 256 → G.H → G.H → G.Drafts)
  (pack : (Fin 256 → G.H → G.H → G.Drafts) →+ G.Listed) (unpack : G.Listed →+ Fin 256 → G.H → G.H → G.Drafts), G.Ok → P.Good → Fintype.card G.H ≤ 256 → (∀ j l, G.members (key j l) = {j, l}) →
  Surjective read → LeftInverse unpack pack → (∀ ρ x, Splits (P.held (ρ := ρ) x)) →
  (∀ ρ, (∃ n, (G.kind ρ).N = 2 ^ n) ∨ (G.kind ρ).N.Prime) →
  ∀ dl, ∃ (draft : _) (list : _), let P' : G.Program := { P with draft, list }; OnPairs dl P' ∧ ∀ C', #C' = G.f → P'.Shifts C'
/-- **Written circuits,** with bounds on gates and on the products of each form. -/
def GatesExist : Prop :=
  (∃ c : KitGates, c.Ok ∧ c.drawn ≤ 2 ^ 10 ∧ c.toss.Within (2 ^ 12) 64 128 (2 ^ 8) ∧ c.cells.Within (2 ^ 10) 8 128 (2 ^ 8) ∧
    (∀ i, (c.low i).prods.length ≤ 128) ∧ ∀ j, (c.verdict j).prods.length ≤ 128) ∧
  (∃ c : KeyGates, c.Ok ∧ c.drawn = 44 ∧ c.gates.Within (2 ^ 10) 64 128 (2 ^ 8) ∧ ∀ i, (c.out i).prods.length ≤ 128) ∧
  ∃ c : CompareGates, c.Ok ∧ c.gates.Within (2 ^ 10) 64 128 (2 ^ 8)

end LargeTables.Witness
