import MoulinCores.Statement.Lift
import MoulinCores.Statement.Circuits

/-! # Serac on the engine: circuits on bits, and what the programs ask of them

Each of the three programs keeps gates on bits. A gate is a sum of products of two sums of bits, with coefficients that read public
values. This file defines such circuits, on values alone, and says what the circuits for blocks, nonces and kits must compute. The
programs take any circuits that do so. -/
noncomputable section
namespace MoulinCores.Run
open Common Finset Classical Circuits

/-- A sum of bits named in `V` and a constant. The coefficients read the public value in `Pub`. -/
structure Lin (Pub V : Type) where (terms : List (V × (Pub → Bit))) (const : Pub → Bit)
/-- A sum of products of two such sums, and one more. -/
structure Quad (Pub V : Type) where (prods : List (Lin Pub V × Lin Pub V)) (lin : Lin Pub V)
variable {Pub V I : Type}
def Lin.value (l : Lin Pub V) (π : Pub) (x : V → Bit) : Bit := (l.terms.map fun t => t.2 π * x t.1).sum + l.const π
def Quad.value (φ : Quad Pub V) (π : Pub) (x : V → Bit) : Bit := (φ.prods.map fun t => t.1.value π x * t.2.value π x).sum + φ.lin.value π x
/-- All bits that the sum names meet `T`. -/
def Lin.Reads (l : Lin Pub V) (T : V → Prop) : Prop := ∀ t ∈ l.terms, T t.1
def Quad.Reads (φ : Quad Pub V) (T : V → Prop) : Prop := (∀ t ∈ φ.prods, t.1.Reads T ∧ t.2.Reads T) ∧ φ.lin.Reads T

/-- Gates on the input bits `I`, in the layers 1 to `depth`. -/
structure Circuit (Pub I : Type) where
  Gate : Type
  [gates : Fintype Gate]
  layer : Gate → ℕ
  depth : ℕ
  form : Gate → Quad Pub (I ⊕ Gate)
attribute [instance] Circuit.gates
namespace Circuit
variable (c : Circuit Pub I)
/-- A gate reads inputs and gates of earlier layers. -/
def Layered : Prop := ∀ g, 1 ≤ c.layer g ∧ c.layer g ≤ c.depth ∧ (c.form g).Reads (Sum.elim (fun _ => True) (c.layer · < c.layer g))
/-- The gates through layer `r`, and zeros above it. -/
def upTo (π : Pub) (x : I → Bit) : ℕ → c.Gate → Bit
  | 0 => 0
  | r + 1 => fun g => if c.layer g = r + 1 then (c.form g).value π (Sum.elim x (upTo π x r)) else upTo π x r g
/-- Inputs and all gates. -/
def wires (π : Pub) (x : I → Bit) : I ⊕ c.Gate → Bit := Sum.elim x (c.upTo π x c.depth)
end Circuit

/-! ## Blocks -/
/-- The 26 bits that a dealer inputs: 23 of `B`, then the bits 1 to 3 of `a`. -/
abbrev Digit := Fin 23 ⊕ Fin 3
/-- The bits of a word, with true upper bits. -/
def spell (B : Word) : Digit → Bit | .inl i => bitAt B i | .inr i => bitAt (upper B).val (i + 1)

/-- The circuits for the chain `e`, in the binary form. `make` runs once for a new group, and each place keeps `kept` bits: its top digits
and the products of its middle digits. `carry` runs for each attempt at each place. It reads the reply `J/2^(r - r₂)`, the kept bits and the
four bits of each of `holders` dithers, and gives the four bits of `W`. -/
structure CoreCircuit (e : Engine) where
  (kept holders : ℕ)
  /-- The own claims of a dealer on its upper bits. -/
  upper : Fin 3 → Quad Unit Digit
  make : Circuit Unit (Fin e.dealers × Digit)
  keep : Fin e.lines → Fin kept → Lin Unit (Fin e.dealers × Digit ⊕ make.Gate)
  carry : Circuit ℕ (Fin kept ⊕ Fin holders × Fin 4)
  top : Fin 4 → Lin ℕ ((Fin kept ⊕ Fin holders × Fin 4) ⊕ carry.Gate)
namespace CoreCircuit
variable {e : Engine} (c : CoreCircuit e)
/-- The kept bits of a line. -/
def keptBits (β : Fin e.dealers → Digit → Bit) (l : Fin e.lines) (i : Fin c.kept) : Bit :=
  (c.keep l i).value () (c.make.wires () fun y => β y.1 y.2)
/-- The bits of `W`. -/
def topBits (J : ℕ) (k : Fin c.kept → Bit) (u : Fin c.holders → Fin 4 → Bit) (i : Fin 4) : Bit :=
  (c.top i).value J (c.carry.wires J (Sum.elim k fun y => u y.1 y.2))
/-- What the program asks, for cells of `r` bits and a reply of `r₂` bits. The own claims hold just for the spelling of a word, and
`W + ⌊J/2^(r - 4)⌋` is the sum of the dithers and the arc of `Lift`. -/
structure Ok (r r₂ : ℕ) : Prop where
  layered : c.make.Layered ∧ c.carry.Layered
  claims : ∀ β, (∀ i, (c.upper i).value () β = 0) ↔ ∃ B, β = spell B
  top : ∀ B l J u, J < 2 ^ r₂ → ((number (c.topBits J (c.keptBits (fun d => spell (B d)) l) u) + J * 2 ^ (r - r₂) / 2 ^ (r - 4) : ℕ) : ZMod 16) =
    (∑ h, number (u h) : ℕ) + e.arc r r₂ B l (J * 2 ^ (r - r₂))
end CoreCircuit

/-! ## Nonces and kits -/
/-- The circuit for one place of a nonce. It reads drawn bits and the sign bit (`none`), and gives the five bits `m_i ⊕ s`, each as one more
form. -/
structure NonceCircuit where
  drawn : ℕ
  gates : Circuit Unit (Option (Fin drawn))
  out : Fin 5 → Quad Unit (Option (Fin drawn) ⊕ gates.Gate)
/-- `x = ∑ 2^i (m_i ⊕ s) - 31 s`. -/
def NonceCircuit.value (c : NonceCircuit) (b : Option (Fin c.drawn) → Bit) : ℤ :=
  number (fun i => (c.out i).value () (c.gates.wires () b)) - 31 * (b none).val
def NonceCircuit.Ok (c : NonceCircuit) : Prop := c.gates.Layered ∧ (unif (Option (Fin c.drawn) → Bit)).map c.value = entry

/-- The circuits of a kit. `toss` makes the coin from drawn bits. `add` reads the opened difference, the 41 bits `β_i` and the 41 bits of
the coin, and gives the cell bits. -/
structure KitCircuit where
  drawn : ℕ
  toss : Circuit Unit (Fin drawn)
  coinBit : Fin 41 → Lin Unit (Fin drawn ⊕ toss.Gate)
  add : Circuit (ZMod (2 ^ 41)) (Fin 41 ⊕ Fin 41)
  cell : Fin 64 → Lin (ZMod (2 ^ 41)) ((Fin 41 ⊕ Fin 41) ⊕ add.Gate)
/-- The bits of the coin. -/
def KitCircuit.coinBits (c : KitCircuit) (b : Fin c.drawn → Bit) (i : Fin 41) : Bit := (c.coinBit i).value () (c.toss.wires () b)
/-- For the scale `k`: the coin has its distribution, and the one cell bit that is 1 stands at the top six bits of the sum modulo `2^41`. -/
def KitCircuit.Ok (c : KitCircuit) (k : ℕ) : Prop := c.toss.Layered ∧ c.add.Layered ∧
  (unif (Fin c.drawn → Bit)).map (fun b => number (c.coinBits b)) = coin k ∧
  ∀ e β E i, (c.cell i).value e (c.add.wires e (Sum.elim β E)) = if i.val = (e.val + number β + number E) % 2 ^ 41 / 2 ^ 35 then 1 else 0

/-- **Circuits that meet the premises exist.** The claim bounds no size and no depth. -/
def CircuitsExist : Prop := (∃ c : NonceCircuit, c.Ok) ∧ (∀ k, Scale k → ∃ c : KitCircuit, c.Ok k) ∧
  ∀ (e : Engine) (r r₂ n : ℕ), e.Ok r r₂ → ∃ c : CoreCircuit e, c.holders = n ∧ c.Ok r r₂

end MoulinCores.Run
