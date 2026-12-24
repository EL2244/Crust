import RimeCapped.Statement.Laws
/-! # The box of vectors: points, refinements, responses and slots

The simulator keeps all vectors in a box. An attempt is *armed* with a challenge c and a shift t', and may then show a response whose image is
its refined point plus t'. The response lies around a centre that a *source* gives. The *late* box draws points uniformly, refinements
ideally, and a response on its coset at the release (Game 9). No program can draw on a coset without a trapdoor, so the *early* box draws the
response first, by the rounding process, and stops after 2^12 draws (Games 10 and 11).

The source own knows the piece. The source copy knows only its fraction φ and one noisy copy V, normal with mean Π x and covariance Π. It splits
a part off the pool for each slot that opens, draws the centre of each armed attempt from that part, and gives the part back when the slot
closes, less what one response has used. Its real normal draws are read from a tape of standard normal vectors that is drawn first. -/
noncomputable section
namespace RimeCapped
open Classical Finset Function MeasureTheory Matrix Common Row
open scoped MatrixOrder
variable {ρ : Row} {α σ Q : Type} {R : Q → Type}

/-- A program that calls H and a host. -/
abbrev Beside (R : Q → Type) := Prog (Bytes ⊕ Q) (Two (fun _ => Out) R)
/-- Runs it against a host that draws from distributions and keeps a state. -/
def beside (h : (x : Q) → σ → PMF (R x × σ)) (p : Beside R α) (s : σ) : P α :=
  Prod.fst <$> p.serve (fun | .inl y, s => (·, s) <$> call y | .inr x, s => sample (h x s)) s

/-- Where centres come from. e is the share of the variances that the rounding process leaves to the centre, and N bounds its normaliser.
opened reads the books before the slot opens. -/
structure Source (ρ : Row) where
  (τ : Type) (start : τ) (e N : ℝ) (centre : τ → (ℓ j : ℕ) → Challenge → Centre) (opened : Books ρ → τ → τ)
  (answered : (ℓ : ℕ) → Places ρ.m → Challenge → Pair → τ → τ) (closed : (ℓ : ℕ) → τ → τ)
/-- The centre υ c x - c φ, from the piece x and its fraction φ. -/
def own (ρ : Row) (x φ : Centre) : Source ρ :=
  ⟨Unit, (), 0, ρ.NA, fun _ _ _ c => turn ρ.υ1 ρ.υ2 c x - turn 1 1 c φ, fun _ => id, fun _ _ _ _ => id, fun _ => id⟩

namespace Box
inductive Call (ρ : Row)
  | books | slot | draw (ℓ : ℕ) (arm : Option (Challenge × Vec 6 Fq)) | refine (j : ℕ) (I : Places ρ.m) | release (j : ℕ) | close (ℓ : ℕ)
/-- A draw that is refused gives none, and one that stops gives some none. -/
abbrev Call.Reply : Call ρ → Type
  | books => Books ρ | slot | close _ => Unit | draw .. => Option (Option ρ.Index) | refine .. => Option (Vec 6 ℤ) | release _ => Option Pair
abbrev Player (ρ : Row) := Beside (Call.Reply (ρ := ρ))
/-- An attempt: its slot, what it is armed with, its index, the vector z that the early box drew, and the outcome of its refinement. -/
structure Entry (ρ : Row) where
  (slot : ℕ) (arm : Option (Challenge × Vec 6 Fq)) (k : ρ.Index) (z : Pair) (refined : Option (Option (Places ρ.m × Vec 6 ℤ)))
structure State (S : Source ρ) where (books : Books ρ) (entries : ℕ → Option (Entry ρ)) (src : S.τ)
variable (early : Bool) (S : Source ρ) (A : Mat)
def answer : (c : Call ρ) → State S → PMF (c.Reply × State S)
  | .books, s => pure (s.books, s)
  | .slot, s => pure ((), if s.books.MayOpen then { s with books := s.books.opened 1, src := S.opened s.books s.src } else s)
  | .close ℓ, s => pure ((), if ℓ ∈ s.books.slots then { s with books := s.books.closed {ℓ}, src := S.closed ℓ s.src } else s)
  | .draw ℓ arm, s => if s.books.MayDraw ℓ ∧ ∀ x ∈ arm, Peak ρ.P x.1 then
      let j := s.books.att
      (fun r : Option (ρ.Index × Pair) => (some (r.map (·.1)),
        { s with books := s.books.drawn 1, entries := update s.entries j (r.map fun r => ⟨ℓ, arm, r.1, r.2, none⟩) })) <$>
      (arm.filter fun _ => early).elim ((fun k => some (k, 0)) <$> unif ρ.Index) fun (c, t) =>
        Option.map (fun z : Pair => (index (Common.image A z - t), z)) <$> tries (ρ.coarse S.e S.N A t (S.centre s.src ℓ j c)) 4096
    else pure (none, s)
  | .refine j I, s => match s.entries j with
    | some u@⟨ℓ, arm, k, z, none⟩ =>
      (fun r => (r, { s with entries := update s.entries j (some { u with refined := some (r.map (I, ·)) }) })) <$>
      (arm.filter fun _ => early).elim (idealFiner k I) fun (c, t) => finer S.e A t (S.centre s.src ℓ j c) z I
    | _ => pure (none, s)
  | .release j, s => match s.entries j with
    | some ⟨ℓ, some (c, t), k, z, some (some (I, r))⟩ => if s.books.MayAnswer ℓ then
        (fun z => (some z, { s with books := s.books.answered ℓ I c, src := S.answered ℓ I c z s.src })) <$>
        if early then pure (z.1, z.2 + r) else onCoset S.e A (S.centre s.src ℓ j c) I (point k + modq r + t)
      else pure (none, s)
    | _ => pure (none, s)
/-- The run of a player against the box. -/
def run (p : Player ρ α) : P α := beside (answer early S A) p ⟨.empty, fun _ => none, S.start⟩
end Box

/-! ## One noisy copy -/
/-- The matrix C of the product by c on n polynomials. -/
def times (n : ℕ) (c : Challenge) : Matrix (Fin (n * 256)) (Fin (n * 256)) ℝ := .of fun i k => scale c (Pi.single k 1) i
/-- One part of the vector: its share υ, the reserve p of a slot, the variance D = η V that the centre takes, the budget Π, and the diagonal of Σ(I). -/
structure Part (ρ : Row) (n : ℕ) where (υ p D pool : ℝ) (var : Places ρ.m → Vec n ℝ)
def part1 (ρ : Row) : Part ρ 5 := ⟨ρ.υ1, Books.reserve1 ρ, ρ.η * ρ.V1, ρ.pool1, fun _ _ => ρ.V1⟩
def part2 (ρ : Row) : Part ρ 6 := ⟨ρ.υ2, Books.reserve2 ρ, ρ.η * ρ.VB, ρ.pool2, var⟩
namespace Part
variable {n : ℕ} (X : Part ρ n)
/-- The precision Π' of the pool: the budget less the charges and the open slots. -/
def left (b : Books ρ) : Matrix (Fin (n * 256)) (Fin (n * 256)) ℝ := (X.pool - #b.slots * X.p) • 1 -
  (b.charged.map fun x => X.υ ^ 2 • ((times n x.2)ᵀ * diagonal (X.var x.1)⁻¹ * times n x.2)).sum
/-- The vector of a new slot, normal with mean p Π'⁻¹ V and covariance p - p Π'⁻¹ p, from the standard normal vector ω. -/
def split (b : Books ρ) (V ω : Vec n ℝ) : Vec n ℝ :=
  X.p • (X.left b)⁻¹ *ᵥ V + CFC.sqrt (X.p • 1 - X.p ^ 2 • (X.left b)⁻¹) *ᵥ ω
/-- The centre of an armed attempt, normal with mean υ C W / p - c φ and covariance D - υ² C Cᵀ / p. -/
def centre (c : Challenge) (φ W ω : Vec n ℝ) : Vec n ℝ :=
  (X.υ / X.p) • scale c W - scale c φ + CFC.sqrt (X.D • 1 - (X.υ ^ 2 / X.p) • (times n c * (times n c)ᵀ)) *ᵥ ω
/-- What a response z takes out of its slot: υ Cᵀ Σ(I)⁻¹ (z + c φ). -/
def used (I : Places ρ.m) (c : Challenge) (φ : Vec n ℝ) (z : Vec n ℤ) : Vec n ℝ :=
  X.υ • (times n c)ᵀ *ᵥ fun i => (z i + scale c φ i) / X.var I i
end Part
/-- One standard normal vector for each slot (false) and for each attempt (true). -/
abbrev Tape (ρ : Row) := Bool × Fin ρ.Qa → Centre
def standard : Measure Centre := (normal 5 1).prod (normal 6 1)
def tapes (ρ : Row) : Measure (Tape ρ) := .pi fun _ => standard
def Tape.at (ω : Tape ρ) (b : Bool) (i : ℕ) : Centre := if h : i < ρ.Qa then ω (b, ⟨i, h⟩) else 0
/-- The source that holds the pool and the vector of each slot. -/
def copy (ρ : Row) (V φ : Centre) (ω : Tape ρ) : Source ρ where
  τ := Centre × (ℕ → Centre)
  start := (V, 0)
  e := ρ.η
  N := ρ.NA'
  centre s ℓ j c := ((part1 ρ).centre c φ.1 (s.2 ℓ).1 (ω.at true j).1, (part2 ρ).centre c φ.2 (s.2 ℓ).2 (ω.at true j).2)
  opened b s := let W := ((part1 ρ).split b s.1.1 (ω.at false b.next).1, (part2 ρ).split b s.1.2 (ω.at false b.next).2)
    (s.1 - W, update s.2 b.next W)
  answered ℓ I c z s := (s.1 + s.2 ℓ - ((part1 ρ).used I c φ.1 z.1, (part2 ρ).used I c φ.2 z.2), s.2)
  closed ℓ s := (s.1 + s.2 ℓ, s.2)
/-- The copy V = Π x + √Π ω of the piece x, for a standard normal vector ω. -/
def noisy (ρ : Row) (x ω : Centre) : Centre := (ρ.pool1 • x.1 + √ρ.pool1 • ω.1, ρ.pool2 • x.2 + √ρ.pool2 • ω.2)
end RimeCapped
