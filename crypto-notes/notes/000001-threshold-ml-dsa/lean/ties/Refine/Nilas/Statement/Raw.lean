import Refine.Nilas.Statement.GameRows
import Refine.Nilas.Statement.Bodies
/-!
# The game on the bytes of cSHAKE256

In `Statement/Game.lean` the table holds a typed value for each point, and the two readings of `G` are separate functions. Here `G` is one random function on a
label and an input, and it gives bytes. The crate reads it as `src/hash.rs` does (`IsReal`): `g` takes a prefix, and `g_mod_q` takes a digest and six polynomials
by rejection from the same stream. The adversary reads the bytes under any label. A win here is a win in the model, so the bounds hold.

A value has 6,112 bytes, the most that a call under the labels of the model's points reads. Under `nilas/share` it is uniform among the values in which no
polynomial runs out of its six blocks. All do but a share under `2^-540` (code/calc/common/loop_bounds.py has the chance for 30 polynomials). `H`, ExpandA and the identity
scheme answer as in the game on tables, the stream under `nilas/rho` is set to give the seed of the matrix, and draws read fresh bytes.
-/
noncomputable section
namespace Refine.Nilas.Raw
open Aeneas Aeneas.Std Common Rust nilas Classical Function MeasureTheory
open Refine.Nilas.Code hiding Move Adversary host game chance relay Counted Moves

abbrev Block := Fin 6112 → Fin 256
/-- A value as a stream, with zeros after its end. -/
def stream (f : Block) (i : ℕ) : Fin 256 := if h : i < 6112 then f ⟨i, h⟩ else 0
/-- Each of the six polynomials finds 256 values. -/
def Full (f : ℕ → Fin 256) : Prop := ∀ j < 6, 256 ≤ (gathered f (starts f j) (blocks f (starts f j))).length
/-- A label and an input. -/
abbrev Spot := Bytes × Bytes
def Fits (x : Spot) (f : Block) : Prop := x.1 = label "nilas/share" → Full (stream f)
theorem zero_fits (x : Spot) : Fits x 0 := fun _ j _ => by
  have z : stream 0 = fun _ => 0 := funext fun i => by unfold stream; split <;> rfl
  have g (i k) : (gathered (fun _ => 0) i k).length = 56 * k := by
    simp [gathered, show Fips204.coeffFromThreeBytes 0 0 0 = some 0 by decide +kernel]
  have b (i) : blocks (fun _ => 0) i = 5 := by simp only [blocks, g]; decide
  rw [z, g, b]; decide
instance (x : Spot) : Nonempty {f // Fits x f} := ⟨⟨0, zero_fits x⟩⟩
def Spot.law (x : Spot) : PMF Block := Subtype.val <$> unif {f // Fits x f}
/-- The oracles `O` with both readings of `G` taken from the bytes `r`. -/
def onBytes (O : Oracles) (r : Spot → Block) : Oracles :=
  { O with g := fun l x => if l = label "nilas/rho" then O.g l x else stream (r (l, x)), gq := fun l x => padOfStream (stream (r (l, x))) }
variable {Y : Setting}
/-- The points that the crate reads from `G`. -/
def Coded (Y : Setting) (z : Nilas.Point Bytes Y.row.b) : Prop := Encodable Y.set z ∧ ∀ x, z ≠ .h x
/-- The table of the game: what the crate reads from the bytes, and `t` at the other points. -/
def read (t : Y.Table) (r : Spot → Block) : Y.Table := fun z =>
  if Coded Y z then ans (onBytes ⟨0, 0, 0, 0, fun _ _ => none, fun _ _ _ _ => none, fun _ _ _ _ => false, 0⟩ r) Y.set Y.row.b z else t z
/-- The outside calls also run on such oracles. -/
def Open (C : Outside Y) : Prop := ∀ g a r, let O := onBytes (C.O g a) r
  Runs (C.X O) O ∧ ∀ seed D, Runs (C.X (drawing O seed D)) (drawing O seed D)

/-! ## The game -/
abbrev Move (Y : Setting) := Code.Move Y ⊕ Spot
abbrev Reply : Move Y → Type := Two Code.Move.Reply fun _ => Block
abbrev Adversary (Y : Setting) := (Rho × Mat) × List Bytes → Prog (Move Y) Reply Output
def host (X : Oracles → nilas.Ext) (O : Oracles) (r : Spot → Block) : (x : Move Y) → State → Nilas.Code Bytes Y.row.b (Reply x × State)
  | .inl x, s => Code.host X O x s
  | .inr x, s => pure (r x, s)
def game (C : Outside Y) (g : Y.Table) (r : Spot → Block) (n : ℕ) (A : Adversary Y) : Nilas.Code Bytes Y.row.b Prop := do
  let a ← sample (unif (Rho × Mat)); let O := onBytes (C.O g a) r
  let coins ← each n fun _ => do let seed ← sample (unif Coins); let lasting ← sample (unif Dig); pure (seed, lasting)
  match (List.ofFn coins).mapM (@enrol (C.X O) Y.ids) with
  | none => pure True
  | some ps => do
    let e ← (A (a, ps.map Party.key)).serve (host C.X O r) ⟨ps, [], fun _ => none, 0, [], false, []⟩
    pure (@wins Y (C.X O) e.1 e.2)
abbrev Cell (Y : Setting) : Nilas.Point Bytes Y.row.b ⊕ Spot → Type := Two Nilas.Point.Ans fun _ => Block
def chance (C : Outside Y) (n : ℕ) (A : Adversary Y) : ENNReal :=
  letI : ∀ c, MeasurableSpace (Cell Y c) := fun _ => ⊤
  ∫⁻ u : (c : _) → Cell Y c, let r x := u (.inr x); let g := read (fun z => u (.inl z)) r
    Common.fixed g (game C g r n A) True ∂Measure.infinitePi fun c => (laws Nilas.Point.law Spot.law c).toMeasure

/-! ## The adversary on tables -/
/-- The label and the input under which the crate reads a point. -/
def spot (set : ℕ) {b : ℕ} : Nilas.Point Bytes b → Spot
  | .h x => ([], x)
  | .list L => (label "nilas/list", encodeList set L)
  | .share h i op => (label "nilas/share", List.ofFn h ++ Nilas.le 1 i ++ List.ofFn op)
  | .key h S ds salt τ => (label "nilas/key",
      List.ofFn h ++ Nilas.le 1 S.length ++ byteList S ++ joined ds ++ List.ofFn salt ++ τ.bytes)
  | .turn kid => (label "nilas/turn", List.ofFn kid)
  | .nonce kid i op => (label "nilas/nonce", List.ofFn kid ++ Nilas.le 1 i ++ List.ofFn op)
  | .spin kid mu salt ds => (label "nilas/spin", List.ofFn kid ++ mu ++ List.ofFn salt ++ joined ds)
/-- The value of triple `t` after the digest, if rejection keeps it. -/
def triple (f : ℕ → Fin 256) (t : ℕ) : Option Fq := Fips204.coeffFromThreeBytes (f (64 + 3 * t)) (f (64 + 3 * t + 1)) (f (64 + 3 * t + 2))
/-- The coefficient that triple `t` gives, if any: its polynomial `j`, and the number of triples of `j` kept before it. -/
def slot (f : ℕ → Fin 256) (t : ℕ) : Option (Fin (6 * 256)) :=
  ((List.range 6).find? fun j => 64 + 3 * t < starts f (j + 1)).bind fun j =>
    let a := (starts f j - 64) / 3; let k := ((List.range (t - a)).filterMap fun i => triple f (a + i)).length
    if h : (triple f t).isSome ∧ k < 256 ∧ j < 6 then some ⟨256 * j + k, by omega⟩ else none
/-- The values `v` in their triples. The top bit of each triple and all other bytes stay. -/
def put (v : Vec 6 Fq) (f : ℕ → Fin 256) (p : ℕ) : Fin 256 := let t := (p - 64) / 3
  (slot f t).elim (f p) fun c => .ofNat 256 (((v c).val + 2 ^ 23 * ((f (64 + 3 * t + 2)).val / 128)) / 256 ^ ((p - 64) % 3))
/-- The bytes `y` in front. -/
def front (y : Bytes) (f : Block) : Block := fun p => y.getD p (f p)
/-- Nine bits of each of the first 128 pairs of bytes. -/
def turning (v : Fin 128 → ZMod 512) (f : Block) : Block := fun p => if h : p.val < 256 then let w := (v ⟨p / 2, by omega⟩).val
  .ofNat 256 (if p.val % 2 = 0 then w else w / 256 + 2 * ((f p).val / 2)) else f p
/-- The value of a point inside a block. -/
def mend {b : ℕ} : (z : Nilas.Point Bytes b) → z.Ans → Block → Block
  | .h _, _, f => f
  | .list _, v, f | .key .., v, f => front (List.ofFn v) f
  | .share .., v, f => front (List.ofFn v.1) fun p => put v.2 (stream f) p
  | .turn _, v, f | .spin .., v, f => turning v f
  | .nonce .., v, f => front (List.ofFn v.1 ++ padBytes v.2) f
/-- A call for bytes reads a private block, and at the spot of a point one value of the table. -/
def relay : (x : Move Y) → Prog (Move Y) Reply (Reply x)
  | .inl m => call (R := Reply) (.inl m)
  | .inr x => do
    let f : Block ← call (R := Reply) (.inr x)
    if h : ∃ z, Coded Y z ∧ spot Y.set z = x then
      (fun v => if Fits x f then mend h.choose v f else f) <$> call (R := Reply) (.inl (.point h.choose))
    else pure f
def plain (A : Adversary Y) : Code.Adversary Y := fun i => aside Spot.law ((A i).via relay)

/-! ## The claims -/
def isOracle : Move Y → Bool | .inl x => x.isOracle | .inr _ => true
def isOffer : Move Y → Bool | .inl x => x.isOffer | .inr _ => false
def Moves (A : Adversary Y) (qS U w : ℕ) : Prop := ∀ i,
  (A i).Calls (fun x => !isOracle x) qS ∧ (A i).Calls isOffer U ∧ Leaves (fun o => o.sigs.length ≤ w) (A i)
/-- **A win on bytes is a win in the model.** A call for bytes costs one call of the table and no move. Under the rules on oracles it weighs one private call more. -/
def Carried : Prop := ∀ (Y : Setting) (A : Adversary Y),
  (∀ (C : Calls Y) n, Y.Ok → Open C.toOutside →
    chance C.toOutside n A ≤ ENNReal.ofReal (Nilas.chance Y.P Y.I n (toModel C.mat (plain A))) + n / 2 ^ 256) ∧
  (∀ qS U w, Moves A qS U w → Code.Moves (plain A) qS U w ∧
    ∀ q, (∀ i, (A i).Calls isOracle q) → Code.Counted (plain A) q qS U w) ∧
  ∀ v : Rules, v.Bounds isOracle A → (v.under (· + 1) 0).Bounds Code.Move.isOracle (plain A)
/-- **The bounds**: the classical one of `SecureAtRows`, and that of `SecureRules`, which the shadow of a quantum adversary meets. -/
def Secure : Prop := ∀ (Y : Setting) (C : Calls Y) (n qS U w qI : ℕ) (A : Adversary Y), Y.Ok → Nilas.Bounded Y.I qI → Open C.toOutside →
  Moves A qS U w → let B := toModel C.mat (plain A)
  (∀ q, (∀ i, (A i).Calls isOracle q) → Nilas.calls Y.P n q qS w qI ≤ 2 ^ 128 → U ≤ 2 ^ 40 →
    chance C.toOutside n A ≤ ENNReal.ofReal (Nilas.outside Y.P Y.I n w B + 1.004 * stockTerms n U B + 1 / 2 ^ 203) + n / 2 ^ 256) ∧
  ∀ v : Rules, v.Bounds isOracle A → chance C.toOutside n A ≤ ENNReal.ofReal
    (Nilas.rulesSide Y.P Y.I Y.row.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) n qS U w qI B (v.under (· + 1) 0)) + n / 2 ^ 256
/-- **No move is lost.** An adversary that reads no bytes plays the game on tables, under calls that obey its laws. So the runs and wins that hold
under all such calls hold here. -/
def Plays : Prop := ∀ (Y : Setting) (C : Calls Y), Y.Ok → Open C.toOutside → ∀ r, (∀ x, Fits x (r x)) → ∃ C' : Calls Y,
  ∀ t n (A : Code.Adversary Y), game C.toOutside (read t r) r n (fun i => (A i).via fun x => call (R := Reply) (.inl x)) =
    Code.game C'.toOutside (read t r) n A
/-- **These are the crate's readings.** On the first bytes of cSHAKE256, the table at each point that the crate reads from `G` is that of the crate's own hashes. -/
def Real : Prop := ∀ (Y : Setting) (O : Oracles) t r, Y.Ok → IsReal O →
  (∀ x (i : Fin 6112), r x i = Fips204.Keccak.cshake256 x.1 x.2 i) → ∀ z, Coded Y z → read t r z = ans O Y.set Y.row.b z
end Refine.Nilas.Raw
