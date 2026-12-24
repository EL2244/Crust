import Rep3.Spec.Plans
/-! # The implemented check for any list of products, and the randomness that a check draws -/
namespace Faest.Rep3.Three
open List (range)

/-- Product number `t`, recorded as a gate of its own. -/
def one (ps : List Product) (t : Nat) : Recorded := ps[t]?.elim {} fun p =>
  ⟨[cell (.x t), combine (((packing p.field).zip [t]).map fun t => (t.1, cell (.y t.2)))], [(p.field, [t])]⟩

/-- One product in each gate, with the gates packed into full tiles. -/
def single (ps : List Product) : Transcript :=
  ⟨[.product], fun _ => (ps.length + 32767) / 32768, fun k tile lane n => if k = .product then one ps (32768 * tile + 512 * n + lane) else {},
    (range ps.length).filter (!isSmall ps ·)⟩

/-- Every check is the implemented one, on this record. -/
def recordedSettings : Settings := ⟨0, fun _ => { shamir _ := true }, fun before => (single (unchecked before)).plan⟩

/-- The number of random elements of `K` that a check draws: the tosses, the masks of the reshares and the random parts. -/
def Plan.elements (p : Plan) : Nat :=
  ((range (p.folds.length + 2)).map p.tossed).sum + ((range (p.folds.length + 1)).map fun s => (p.slots s).length).sum + 2 * p.length

end Faest.Rep3.Three
