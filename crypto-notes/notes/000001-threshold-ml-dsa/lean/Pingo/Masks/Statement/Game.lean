import Pingo.Masks.Statement.Piece

/-! # Pingo, Game 5: masks alone

In Game 4 an honest signer sends each entry as a known value plus `D` plus the pieces of its mask that the adversary
lacks, where `D` is the entry less its centre. Game 5 drops `D` and draws these *kept* pieces from the majorant. The step
costs a factor and a power, by the composition of Rényi moments whose logarithms have a sure total.

**Model.** A program stands for the adversary with all of the game but the kept pieces. It calls a host `h` with a state,
which is the same in both games (oracles, for example), and it asks for masked entries. Each such call names a size `m`,
a shift `D` and whether one or two pieces are kept. All choices may depend on the whole past, honest secrets included.
The program adds the known values itself, and tests itself whether a masked value fits its length.
`Game5` and `Printed` answer each call with fresh pieces. `Ahead` and `FromStreams` read pieces from uniform streams that are
drawn before the run. A layout names the pieces that the adversary may lack, and the program gets all other bits. At its
first use of a named piece the program chooses whether it is kept or handed out. No named piece leaks in another way,
which is static corruption. No signer, coalition or seed appears in this file.

**Premises.** `Keeps`: on each path, each shift has `|D| ≤ 2^(m + 4)`, at most `N` pieces are kept, and the values `D²/W²`
sum to at most a sure total. The file proofs/pingo.md gets these from the key check, the table of entries and the abort of Game 4 at
honest entries that miss a bound. The program holds this abort in both games, and to drop it afterwards is a further
free step. `Once`: no named piece is used twice, so the program stores what it has read in the clear. All attempts of a
block mask their leaves under one mask, so this holds only once Game 4 draws the digests of honest leaves without
inputs (its second change), and since a block opens one leaf and makes one proof (Lemma 6 (a)), a pool sends each `κ`
once, and no honest point is computed. That each honest signer has at least one set whose seed the coalition lacks, or two, is
`Seeds.HiddenCount`, that a corrupt point reads no such set is `Seeds.CorruptPoint`, and that their streams are uniform
strings is the content of Games 1 and 2. In `Printed` and `FromStreams` the numbers `Qs`, `Qp`, `block` and `pool` only write
the total in the form of the theorem, and the file `Joined` ties them to counts and to the table. -/
noncomputable section
namespace Pingo.Masks
open Common Finset Function Classical
open scoped ENNReal
variable {Q X G α σ : Type} {R : Q → Type} {L : ℕ}

/-! ## Composition with a sure total -/

/-- On each path that can occur against `h` from the state `s`, each call has a bound `e^c` on its moment of order `a`
between the two hosts, where `c` may read the whole past, and these `c` sum to at most `Λ`. -/
def Moments (a : ℝ) (h h' : (x : Q) → σ → PMF (R x × σ)) : Prog Q R α → σ → ℝ → Prop
  | .ret _, _, Λ => 0 ≤ Λ
  | .draw p k, s, Λ => ∀ b ∈ p.support, Moments a h h' (k b) s Λ
  | .ask x k, s, Λ => ∃ c : ℝ, renyi a (h x s) (h' x s) ≤ .ofReal (Real.exp c) ∧
      ∀ r ∈ (h x s).support, Moments a h h' (k r.1) r.2 (Λ - c)

/-- **Composition with a sure total.** The whole runs have a moment of at most `e^Λ`, and each event of the result and the
last state has a chance of at most `e^(Λ/a)` times its chance against the second host to the power `1 - 1/a`. -/
def SureTotal : Prop := ∀ (Q : Type) (R : Q → Type) (σ α : Type) (h h' : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α)
  (s : σ) (a Λ : ℝ), 1 < a → Moments a h h' p s Λ →
  renyi a (lawWith h p s) (lawWith h' p s) ≤ .ofReal (Real.exp Λ) ∧
  ∀ E, (lawWith h p s).toOuterMeasure E ≤ .ofReal (Real.exp (Λ / a)) * (lawWith h' p s).toOuterMeasure E ^ (1 - 1 / a)

/-! ## Masked entries with fresh pieces -/

/-- A masked entry: its size, the entry less its centre, and whether two pieces of its mask are kept. -/
structure Entry where
  m : ℕ
  D : ℤ
  two : Bool

namespace Entry
variable (e : Entry)
/-- Game 4: the shift plus the kept pieces. -/
def real : PMF ℤ := shift e.D (if e.two then conv (piece (e.m + 43)) (piece (e.m + 43)) else piece (e.m + 43))
/-- Game 5: draws from the majorant, with no shift. -/
def ideal : PMF ℤ := if e.two then conv (bar (e.m + 43)) (bar (e.m + 43)) else bar (e.m + 43)
/-- The number of kept pieces. -/
def pieces : ℕ := if e.two then 2 else 1
/-- `D²/W²`, or the halved form `(D² + 1)/(2 W²)` on two pieces. -/
def square : ℝ := (if e.two then ((e.D : ℝ) ^ 2 + 1) / 2 else (e.D : ℝ) ^ 2) / 4 ^ (e.m + 43)
end Entry

/-- A program that calls a host through `Q` and asks for masked entries through `X`. -/
abbrev Masking (Q : Type) (R : Q → Type) (X α : Type) := Prog (Q ⊕ X) (Two R fun _ : X => ℤ) α

/-- The host `h`, with calls for masked entries answered by draws from `law`. -/
def host (h : (x : Q) → σ → PMF (R x × σ)) (law : X → PMF ℤ) :
    (x : Q ⊕ X) → σ → PMF (Two R (fun _ : X => ℤ) x × σ)
  | .inl x, s => h x s
  | .inr c, s => (·, s) <$> law c

/-- The same for an environment. -/
def masked (E : Env Q R) (law : X → PMF ℤ) : Env (Q ⊕ X) (Two R fun _ : X => ℤ) := ⟨E.σ, E.start, host E.answer law⟩

/-- On each path from the state `s`, whatever the masked values are, each shift is at most `2^(m + 4)` in size, at most `N`
pieces are kept, and the squares sum to at most `total`. The map `entry` reads the entry off a call. -/
def Keeps (entry : X → Entry) (h : (x : Q) → σ → PMF (R x × σ)) : Masking Q R X α → σ → ℕ → ℝ → Prop
  | .ret _, _, _, total => 0 ≤ total
  | .draw p k, s, N, total => ∀ b ∈ p.support, Keeps entry h (k b) s N total
  | .ask (.inl x) k, s, N, total => ∀ r ∈ (h x s).support, Keeps entry h (k r.1) r.2 N total
  | .ask (.inr c) k, s, N, total => |(entry c).D| ≤ 2 ^ ((entry c).m + 4) ∧ (entry c).pieces ≤ N ∧
      ∀ v, Keeps entry h (k v) s (N - (entry c).pieces) (total - (entry c).square)

/-- **Game 5.** The logarithms of the moments sum to at most `a (0.51 a J total + N 2^-86.9)` on each path, and so each event
of the result and the last state has the bound below. -/
def Game5 : Prop := ∀ (Q : Type) (R : Q → Type) (X σ α : Type) (entry : X → Entry) (h : (x : Q) → σ → PMF (R x × σ))
  (p : Masking Q R X α) (s : σ) (N : ℕ) (total a : ℝ), 2 ≤ a → a ≤ 2 ^ 12 → Keeps entry h p s N total →
  renyi a (lawWith (host h fun c => (entry c).real) p s) (lawWith (host h fun c => (entry c).ideal) p s) ≤
    .ofReal (Real.exp (a * (a * (0.51 * J * total) + N * 2 ^ (-86.9 : ℝ)))) ∧
  ∀ E, (lawWith (host h fun c => (entry c).real) p s).toOuterMeasure E ≤
    .ofReal (Real.exp (a * (0.51 * J * total) + N * 2 ^ (-86.9 : ℝ))) *
      (lawWith (host h fun c => (entry c).ideal) p s).toOuterMeasure E ^ (1 - 1 / a)

/-- `c₀` of the theorem, for `Qs` blocks and `Qp` pools whose squares sum to at most `block` and `pool` each. -/
def c₀ (Qs Qp block pool : ℝ) : ℝ := 0.51 * J * (Qs * block + Qp * pool)

/-- **Game 5 in the form that the theorem prints.** With at most `2^77.6` kept pieces the factor is `e^(a c₀ + 2^-9)`. -/
def Printed : Prop := ∀ (Q : Type) (R : Q → Type) (X : Type) (entry : X → Entry) (E : Env Q R) (p : Masking Q R X Prop)
  (N : ℕ) (Qs Qp block pool a : ℝ), 2 ≤ a → a ≤ 2 ^ 12 → (N : ℝ) ≤ 2 ^ (77.6 : ℝ) →
  (∀ s ∈ E.start.support, Keeps entry E.answer p s N (Qs * block + Qp * pool)) →
  (masked E fun c => (entry c).real).Pr p ≤
    Real.exp (a * c₀ Qs Qp block pool + 2 ^ (-9 : ℝ)) * (masked E fun c => (entry c).ideal).Pr p ^ (1 - 1 / a)

/-! ## Pieces in streams -/

/-- Independent streams, one for each name in `G`, each with `L` fair bits. -/
def streams (G : Type) [Fintype G] (L : ℕ) : PMF (G → Stream) := (fun b g => fill (b g)) <$> unif (G → Fin L → Bool)

/-- Where the pieces named by `X` lie: in which stream, from which position on and of which size. Distinct pieces of one
stream read distinct bits. -/
structure Layout (G X : Type) (L : ℕ) where
  stream : X → G
  pos : X → ℕ
  size : X → ℕ
  inside : ∀ x, pos x + width (size x + 43) ≤ L
  apart : ∀ x y, x ≠ y → stream x = stream y →
    pos x + width (size x + 43) ≤ pos y ∨ pos y + width (size y + 43) ≤ pos x

/-- A call for a masked entry names one or two kept pieces and the shift. -/
structure Ask (X : Type) where
  first : X
  second : Option X
  D : ℤ

/-- A program that calls a host through `Q`, reads named pieces in the clear and asks for masked entries. -/
abbrev Reading (Q : Type) (R : Q → Type) (X α : Type) := Masking (Q ⊕ X) (Two R fun _ : X => ℤ) (Ask X) α

namespace Layout
variable (P : Layout G X L)
/-- The piece `x`, read from its stream. -/
def piece (st : G → Stream) (x : X) : ℤ := read (P.size x + 43) (st (P.stream x)) (P.pos x)
/-- The shift plus the named pieces. -/
def answer (st : G → Stream) (c : Ask X) : ℤ := c.D + (P.piece st c.first + c.second.elim 0 (P.piece st))
/-- The entry of a call. -/
def entry (c : Ask X) : Entry := ⟨P.size c.first, c.D, c.second.isSome⟩
/-- The streams with the bits of all named pieces set to zero: what the rest of the game may read. -/
def blank (st : G → Stream) : G → Stream := fun g i =>
  if ∃ x, P.stream x = g ∧ P.pos x ≤ i ∧ i < P.pos x + width (P.size x + 43) then false else st g i
/-- On each path no piece is named twice, none in `used` is named, and two pieces of one entry have one size. -/
def Once (h : (x : Q) → σ → PMF (R x × σ)) : Reading Q R X α → σ → Set X → Prop
  | .ret _, _, _ => True
  | .draw p k, s, used => ∀ b ∈ p.support, Once h (k b) s used
  | .ask (.inl (.inl x)) k, s, used => ∀ r ∈ (h x s).support, Once h (k r.1) r.2 used
  | .ask (.inl (.inr x)) k, s, used => x ∉ used ∧ ∀ v, Once h (k v) s (insert x used)
  | .ask (.inr c) k, s, used => c.first ∉ used ∧ (∀ y ∈ c.second, y ∉ used ∧ y ≠ c.first ∧ P.size y = P.size c.first) ∧
      ∀ v, Once h (k v) s (used ∪ {y | y = c.first ∨ y ∈ c.second})
/-- The environment `E`, where a piece that is read in the clear is a fresh draw. -/
def plain (E : Env Q R) : Env (Q ⊕ X) (Two R fun _ : X => ℤ) := masked E fun x => Masks.piece (P.size x + 43)
variable [Fintype G] (E : Env Q R)
/-- Game 4: the streams are drawn first, the program gets the bits outside the named pieces, and each named piece is read
from its stream. -/
def real (p : (G → Stream) → Reading Q R X α) : PMF α := (streams G L).bind fun st =>
  (masked (masked E fun x => pure (P.piece st x)) fun c => pure (P.answer st c)).law (p (P.blank st))
/-- The same with fresh draws, where `law` answers the calls for masked entries. Game 5 has `law = Entry.ideal`. -/
def fresh (law : Entry → PMF ℤ) (p : (G → Stream) → Reading Q R X α) : PMF α := (streams G L).bind fun st =>
  (masked (P.plain E) fun c => law (P.entry c)).law (p (P.blank st))
end Layout

/-- **A piece that is used once is fresh.** Pieces read from streams that were drawn ahead can give way to fresh draws. -/
def Ahead : Prop := ∀ (Q : Type) (R : Q → Type) (G X α : Type) [Fintype G] (L : ℕ) (P : Layout G X L) (E : Env Q R)
  (p : (G → Stream) → Reading Q R X α), (∀ st, ∀ s ∈ E.start.support, P.Once E.answer (p st) s ∅) →
  P.real E p = P.fresh E Entry.real p

/-- **Game 5 from streams**, in the form that the theorem prints. -/
def FromStreams : Prop := ∀ (Q : Type) (R : Q → Type) (G X : Type) [Fintype G] (L : ℕ) (P : Layout G X L) (E : Env Q R)
  (p : (G → Stream) → Reading Q R X Prop) (N : ℕ) (Qs Qp block pool a : ℝ),
  2 ≤ a → a ≤ 2 ^ 12 → (N : ℝ) ≤ 2 ^ (77.6 : ℝ) →
  (∀ st, ∀ s ∈ E.start.support,
    P.Once E.answer (p st) s ∅ ∧ Keeps P.entry (P.plain E).answer (p st) s N (Qs * block + Qp * pool)) →
  (P.real E p True).toReal ≤
    Real.exp (a * c₀ Qs Qp block pool + 2 ^ (-9 : ℝ)) * (P.fresh E Entry.ideal p True).toReal ^ (1 - 1 / a)

/-- The position of piece `j` in a stream that holds pieces of the sizes `m 0, m 1, ..` in turn, with no gap. -/
def start (m : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ range j, width (m i + 43)

/-- **Pieces in turn read distinct bits**, so this order meets the premise of a layout. -/
def InTurn : Prop := ∀ (m : ℕ → ℕ) (i j : ℕ), i < j → start m i + width (m i + 43) ≤ start m j

end Pingo.Masks
