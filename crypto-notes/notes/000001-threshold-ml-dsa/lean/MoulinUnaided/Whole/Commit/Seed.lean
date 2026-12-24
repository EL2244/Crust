import Moulin.Proof.Majority.Link.ComCoin
/-! # Keys of the lattice commitment from the oracle G
This module defines the keys, places and faces for the whole protocol in which parties take the keys of the lattice commitment from the random oracle
G. The keys come either under the empty seed or under the CRS seed of a stored share. Key generation uses the keys at
places 0 to 127 under the empty seed, and the new parties of a resharing use places 128 to 255. A set D of places is
fixed. Key generation starts only on a committee whose corrupt parties have places in D and whose first honest party has none. A
resharing starts only to a committee whose corrupt parties have places in D, counted from 128. Other starts are refused. The old parties of
a batch or a resharing use the keys under the CRS seed of their stored share. That seed is the total of toss 2 of the
run that wrote that share. G under the label crs is an ideal random oracle, and its value on each seed gives
the keys of all 256 places. Beyond the protocol, the adversary may call G on the empty seed or on any seed. The game
after the final check receives the keys of the set S of old parties with each final check. `CrsLayer.Committed` states, as a
proposition, a bound for the step through the layer `CrsLayer.plain`. That step leads to a game on one store
of keys, drawn at the start and with trapdoors at the places of D and in the rows of corrupt parties. -/
open Common.Coin Moulin.Engine Moulin.Engine.Maj MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.SeedLayer
open Classical Finset
open _root_.Common (ofCoins Two Near)
open _root_.Common (Layer Game Sends Nothing onBelow)
open scoped ENNReal
variable {G : Setup} {F : Face G} {α β ι κ X : Type}

/-- The cells of one commitment key. The matrix A_j fills rows 0 to 5 and the vector t_j fills row 6, each row with 142
columns of 256 values modulo p. -/
abbrev Cells := Fin 7 → Fin 142 → Fin 256 → ZMod p
abbrev Block := Fin 256 → Cells
instance : Fintype Block := have : Finite Cells := inferInstance; .ofFinite _
/-- Turns 256 values modulo p into an element of O. It takes their integer representatives and passes them to `poly 64`. -/
def lifted (v : Fin 256 → ZMod p) : O := poly 64 (nth fun k => ((v k).val : ℤ))
/-- Reads a commitment key from the cells `c`. The matrix comes from rows 0 to 5 and the vector from row 6, and `lifted`
turns each set of 256 values into one element. -/
def keyOf (c : Cells) : ComKey := (fun i g => lifted (c g.castSucc i), fun i => lifted (c (Fin.last 6) i))
/-- Writes the commitment key `K` as cells. Rows 0 to 5 come from the matrix and row 6 from the vector, and cell k of an
element is its coefficient at index 64 k. -/
def cellsOf (K : ComKey) : Cells := fun g i k => (co (Fin.snoc (α := fun _ => O) (K.1 i) (K.2 i) g) (64 * k) : ℤ)
/-- The place of party `j` in a block of keys, counted from 0: its point minus one. When `new` holds, for a new party of a
resharing, the place lies 128 further on. -/
def place (new : Bool) (j : Party G) : Fin 256 := .ofNat 256 (G.point j - 1 + if new then 128 else 0)
def Block.keys (b : Block) (new : Bool) : ComKeys G := fun j => keyOf (b (place new j))

/-- Runs the program `q` and answers each of its queries `x` with the program `f x`, which asks queries of another kind.
It keeps only the result of `q`. -/
def relabel {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (f : (x : Q) → Prog Q' R' (R x)) (q : Prog Q R β) : Prog Q' R' β :=
  Prod.fst <$> q.serve (fun x u => (·, u) <$> f x) ()
abbrev upper (F : Face G) : Face G := ⟨F.Q ⊕ Option Piece, F.W, F.I, F.T, Two F.R fun _ => Block,
  Sum.elim F.outer fun _ => True, fun v x => relabel (fun y => call (Sum.inl y)) (F.box v x)⟩
/-- The face `F` in which the final check also names a value of `ι` for the keys of the set S of old parties. The
adversary starts from a value of `X` beside its input. -/
abbrev lower (F : Face G) (ι X : Type) : Face G := ⟨F.Q × Option ι, F.W × ι, X × F.I, F.T, fun x => F.R x.1,
  fun x => F.outer x.1, fun v x => relabel (fun y => call (y, v.map (·.2))) (F.box (v.map (·.1)) x)⟩
/-- A game after the final check that receives the keys of the set S of old parties with each call of the final check. Its
adversary starts from its input alone. -/
abbrev Taking (F : Face G) (α : Type) := After (lower F (ComKeys G) Unit) α
/-- The game `K` on a value `x` that `k` draws at the start, and the adversary also starts from `x`. When the final check
or a query of the game names a value `i` of `ι`, the game passes the keys of `ring x i` to `K` and drops the
trapdoors. -/
abbrev pulled (K : Taking F α) (ring : X → ι → ComKeys G × Trap G) (k : M X) : After (lower F ι X) α :=
  ⟨X × K.σ, K.Z, K.V, K.ν, do let x ← draws k; let y ← K.init; pure ((x, y.1.2), x, y.2),
    fun y z => (fun r => (r.1, z.1, r.2)) <$> K.answer (y.1, y.2.map (ring z.1 · |>.1)) z.2,
    fun v e z => (fun r => (r.1, z.1, r.2)) <$> K.enter (v.1, (ring z.1 v.2).1) e z.2, fun a z => K.last a z.2⟩

variable (K : Taking F α)

abbrev marks (o : F.Q → Bool) : Act (upper F) → Bool := Act.isOra (F := upper F) (Sum.elim o fun _ => true)
def Narrow : Prop := ∀ v (k k' : ComKeys G) (e : Outputs G) z, (∀ j ∈ e.t.old, k j = k' j) → K.enter (v, k) e z = K.enter (v, k') e z
end MoulinUnaided.Whole.SeedLayer
