import RimeCapped.Statement.Row
/-! # Rows with levers: grids, offsets, candidates, the pick, the shift and the ledger

The values of a row are those of RimeCapped/Statement/Row, and those of the levers. A *centred row* gives row 0 of places a grid and a variance of
its own, and offsets come from a file. Sign hashes a list of *candidates*, and a hash picks one of the best *fit* ones. A challenge c is answered with
c' = c - c°. Definitions with no comment are those of RimeCapped/Statement with these values in place of theirs. -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Function MeasureTheory Real Common
open scoped ENNReal

/-- All rows of places are scored but a centred row 0. -/
def Scored (centred : Bool) (r : Fin 6) : Prop := ¬ (centred ∧ r = 0)
/-- A set of m places in each scored row. -/
abbrev Sets (centred : Bool) (m : ℕ) := {I : Finset Place // ∀ r : Fin 6, #{p ∈ I | p.divNat = r} = if Scored centred r then m else 0}
/-- What public programs read of the key: the seed with its matrix, and the vector t. -/
abbrev Public := (Rho × Mat) × Vec 6 Fq
abbrev Top := Vec 6 (ZMod 16)

/-- The first three lines of fields are as without levers, less the offsets, and score and gain read a value as a number. V0 is V₁°, and NW and NW' bound the
normaliser of the grid of row 0 for a signer and for the simulator.
off is the program Off, on the key, a file, an index and 256 values modulo L₀. moves gives what candidate n adds to w₁, fixed is c°, and rate is the score of
a candidate, on the key, the set, the vector a and all challenges. passes, admits, the samples of check and the ledger read c'. -/
structure Row where
  (T m J K ns Qa Q nc Z : ℕ) (L L' L'' nK : ℕ+)
  (V1 VA VB NA NA' NB : ℝ) (score gain : ℕ → ℕ) (S0 : ℕ)
  (stock : Bool) (σ1 σ2 υ1 υ2 M η P pool1 pool2 χ ϑ1 ϑ2 B Ω0 : ℝ) (level : ℕ → ℝ) (count : ℕ → ℕ)
  (centred : Bool) (L0 : ℕ+) (V0 VW NW NW' : ℝ) (off : Public → Bytes → Fin J → (Fin 256 → ZMod L0) → Vec 5 ℤ)
  (G : ℕ) (g k : ℕ+) (moves : Sets centred m → Vec 6 ℤ → Fin G → Top) (fixed : Challenge)
  (rate : Public → Sets centred m → Vec 6 ℤ → (Fin G → Challenge) → Fin G → ℕ)
  (passes : Challenge → Prop) (admits : Sets centred m → Challenge → Prop)
  (check : Pair → (Fin nc → Option (Sets centred m × Challenge)) → Prop)

namespace Row
variable (ρ : Row)
/-! ## Grids, indices and offsets -/
abbrev Places := Sets ρ.centred ρ.m
/-- The value a at a place of a scored row, and b on a centred row. -/
def byRow {α : Type} (a b : α) (p : Place) : α := if Scored ρ.centred p.divNat then a else b
/-- The steps to a cell at a place, the step of its coarse grid, the step of the fine grid, and the number of refined places. -/
def Ls (p : Place) : ℕ+ := ρ.byRow ρ.L ρ.L0 p
def dA (p : Place) : ℕ := 523776 / ρ.Ls p
def dB : ℕ := 523776 / ρ.L / ρ.L'
def nR : ℕ := (if ρ.centred then 5 else 6) * ρ.m
abbrev Index := (p : Place) → ZMod (16 * ρ.Ls p)
abbrev Low := (p : Place) → ZMod (ρ.Ls p)
abbrev Fine := Fin ρ.nR → ZMod ρ.L''
abbrev Keys := Vec 6 (Fin ρ.nK)
abbrev Samples := Fin ρ.nc → Option (ρ.Places × Challenge)
/-- The images o of all offsets of one file, by the index e and the values β. -/
abbrev Offsets := Fin ρ.J → (Fin 256 → ZMod ρ.L0) → Vec 6 Fq
/-- A score for each candidate. -/
abbrev Rate := ρ.Places → Vec 6 ℤ → (Fin ρ.G → Challenge) → Fin ρ.G → ℕ
variable {ρ}
def index (g : Vec 6 Fq) : ρ.Index := fun p => ((g p).val / ρ.dA p : ℕ)
def point (k : ρ.Index) : Vec 6 Fq := fun p => (ρ.dA p * (k p).val : ℕ)
def low (k : ρ.Index) : ρ.Low := fun p => ((k p).val : ℕ)
def pad (x : ρ.Low) (x' : Top) : ρ.Index := fun p => ((x p).val + ρ.Ls p * (x' p).val : ℕ)
/-- β is polynomial 0 of x, the sum less all pads, on a centred row, and 0 else. -/
def beta (x : ρ.Low) (i : Fin 256) : ZMod ρ.L0 := if ρ.centred then ((x (finProdFinEquiv (0, i))).val : ℕ) else 0
/-- o = A u - c° 2^d t₁, for u = Off(F, e, β). -/
def offsets (ρ : Row) (k : Public) (F : Bytes) : ρ.Offsets := fun e β => k.1.2.app (modq (ρ.off k F e β)) - scale ρ.fixed (scaleUp (high k.2))
/-- Places, with (C4), on the scored rows alone, for the image o of the offset. -/
def places (o : Vec 6 Fq) (x : ρ.Low) (keys : ρ.Keys) : Option ρ.Places :=
  let b (p : Place) : ℕ := (x p + (((o p).val + ρ.dA p / 2) / ρ.dA p : ℕ)).val
  let rank (p : Place) : ℤ := ρ.nK * ρ.gain (b p) - (keys p).val
  let I : Finset Place := {p | Scored ρ.centred p.divNat ∧ #{p' : Place | p'.divNat = p.divNat ∧ rank p < rank p'} < ρ.m}
  if h : ∑ p : Place with Scored ρ.centred p.divNat, ρ.score (b p) ≤ ρ.S0 ∧ ∀ r : Fin 6, #{p ∈ I | p.divNat = r} = if Scored ρ.centred r then ρ.m else 0
  then some ⟨I, h.2⟩ else none
/-- The image and the set that the index e gives. -/
def offer (os : ρ.Offsets) (x : ρ.Low) (keys : ρ.Keys) (e : Fin ρ.J) : Option (Vec 6 Fq × ρ.Places) :=
  (places (os e (beta x)) x keys).map (os e (beta x), ·)
def number (I : ρ.Places) (p : Place) : ℕ := #{p' ∈ I.1 | p' < p}
def steps (I : ρ.Places) (r : Vec 6 ℤ) : ρ.Fine := fun i =>
  ∑ p ∈ I.1 with number I p = i, (((r p + ρ.dB / 2) / ρ.dB : ℤ) : ZMod ρ.L'')
/-- The vector a of step 5, from the sum k of indices and the sum r of refinements. -/
def position (o : Vec 6 Fq) (I : ρ.Places) (k : ρ.Index) (r : ρ.Fine) : Vec 6 ℤ := fun p =>
  let x : ℤ := ∑ i with p ∈ I.1 ∧ number I p = i.val, (((r i + (ρ.L'' / 2 : ℕ)).val : ℤ) - (ρ.L'' / 2 : ℕ))
  (ρ.dA p * (k p).val + ρ.dB * x + (o p).val) % (q - 1)

/-! ## Candidates and the pick -/
/-- Candidate n is w₁, the high bits of a, with its moves. -/
def candidate (I : ρ.Places) (a : Vec 6 ℤ) (n : Fin ρ.G) : Top := (fun p => (((a p + 261888 - 1) / 523776 : ℤ) : ZMod 16)) + ρ.moves I a n
/-- The challenge c equals c° wherever c° is not 0, and c' passes the filters. -/
def Fits (ρ : Row) (c : Challenge) : Prop := (∀ i, ρ.fixed i ≠ 0 → c i = ρ.fixed i) ∧ ρ.passes (c - ρ.fixed)
/-- The number of fit candidates before n, and the first g fit candidates. -/
def earlier (cs : Fin ρ.G → Challenge) (n : Fin ρ.G) : ℕ := #{n' | n' < n ∧ ρ.Fits (cs n')}
def firsts (cs : Fin ρ.G → Challenge) : Finset (Fin ρ.G) := {n | ρ.Fits (cs n) ∧ earlier cs n < ρ.g}
/-- The candidate with the value u of f among the first g fit ones, or none if fewer are fit. -/
def among (cs : Fin ρ.G → Challenge) (f : Fin ρ.G → ℕ) (u : ℕ) : Option (Fin ρ.G) :=
  if #(firsts cs) = ρ.g then (List.finRange ρ.G).find? fun n => n ∈ firsts cs ∧ f n = u else none
/-- The pick: the candidate of rank u, by the scores s with ties by number. -/
def pick (cs : Fin ρ.G → Challenge) (s : Fin ρ.G → ℕ) (u : Fin ρ.k) : Option (Fin ρ.G) :=
  among cs (fun n => #{n' ∈ firsts cs | toLex (s n', n') < toLex (s n, n)}) u
/-- The challenges of all candidates. A party may stop at g fit ones if the score reads no later challenge, which changes no reply. -/
def challenges {M : Type → Type 1} [Monad M] (hash : Bytes → M Out) (mu : Bytes) (I : ρ.Places) (a : Vec 6 ℤ) : M (Fin ρ.G → Challenge) :=
  each _ fun n => Prod.snd <$> challengeOf hash mu (candidate I a n)
/-- The challenge input and the vector c' of the pick. -/
def picked (rate : ρ.Rate) (mu : Bytes) (I : ρ.Places) (a : Vec 6 ℤ) (cs : Fin ρ.G → Challenge) (u : Fin ρ.k) : Option (Bytes × Challenge) :=
  (pick cs (rate I a cs) u).map fun n => (mu ++ w1Encode (candidate I a n), cs n - ρ.fixed)

/-! ## The shift and the test, on c' -/
/-- The diagonal of Σ(I): V₁° on polynomial 0 of the first part and V₁ on the others; V_B on I, V_W on a centred row and V_A at the other places. -/
def var1 (ρ : Row) (i : Fin (5 * 256)) : ℝ := if i.divNat = 0 then ρ.V0 else ρ.V1
def var (I : ρ.Places) (p : Place) : ℝ := if p ∈ I.1 then ρ.VB else ρ.byRow ρ.VA ρ.VW p
def inner (I : ρ.Places) (u v : Centre) : ℝ := ∑ i, u.1 i * v.1 i / ρ.var1 i + ∑ p, u.2 p * v.2 p / var I p
/-- The tested shift v, its length ν, the logarithm θ of φ(y + v) / (M φ(y)) at Σ(I), the excess in the test of norms, and Ω(I, c') ≤ Ω₀. -/
def shift (c : Challenge) (x : Centre) : Centre := turn (1 - ρ.υ1) (1 - ρ.υ2) c x
def nu (I : ρ.Places) (c : Challenge) (x : Centre) : ℝ := √(inner I (ρ.shift c x) (ρ.shift c x))
def theta (I : ρ.Places) (c : Challenge) (x : Centre) (y : Pair) : ℝ :=
  -inner I (cast y) (ρ.shift c x) - nu I c x ^ 2 / 2 - log ρ.M
def excess (x : Centre) : ℝ := ρ.ϑ1 * energy x.1 + ρ.ϑ2 * energy x.2 - ρ.B
def Admissible (I : ρ.Places) (c : Challenge) : Prop :=
  ∫⁻ x, .ofReal (exp (ρ.χ * nu I c x ^ 2 - ρ.excess x)) ∂(normal 5 ρ.σ1).prod (normal 6 ρ.σ2) ≤ .ofReal (exp ρ.Ω0)
end Row

/-! ## The counts and the ledger

These are the true counts, as without levers. Charges read Σ(I) itself. A party's sums, with V₁° on the whole first part or V_A on row 0, lie above them and
refuse more, on public data alone. -/
structure Books (ρ : Row) where (att res next : ℕ) (slots : Finset ℕ) (charged : List (ρ.Places × Challenge))
namespace Books
variable {ρ : Row} (b : Books ρ)
def empty : Books ρ := ⟨0, 0, 0, ∅, []⟩
def reserve1 (ρ : Row) : ℝ := ρ.υ1 ^ 2 * ρ.P / (ρ.η * ρ.V0)
def reserve2 (ρ : Row) : ℝ := ρ.υ2 ^ 2 * ρ.P / (ρ.η * ρ.VB)
def Holds (n : ℕ) : Prop :=
  (∀ v : Vec 5 ℝ, (b.charged.map fun x => ρ.υ1 ^ 2 * ∑ i, scale x.2 v i ^ 2 / ρ.var1 i).sum + (#b.slots + n) * reserve1 ρ * energy v ≤
    ρ.pool1 * energy v) ∧
  ∀ v : Vec 6 ℝ, (b.charged.map fun x => ρ.υ2 ^ 2 * ∑ p, scale x.2 v p ^ 2 / Row.var x.1 p).sum +
    (#b.slots + n) * reserve2 ρ * energy v ≤ ρ.pool2 * energy v
def opened (n : ℕ) : Books ρ := { b with next := b.next + n, slots := b.slots ∪ Ico b.next (b.next + n) }
def drawn (n : ℕ) : Books ρ := { b with att := b.att + n }
def closed (s : Finset ℕ) : Books ρ := { b with slots := b.slots \ s }
def answered (ℓ : ℕ) (I : ρ.Places) (c : Challenge) : Books ρ :=
  { b with res := b.res + 1, slots := b.slots.erase ℓ, charged := (I, c) :: b.charged }
def MayOpen : Prop := b.next < ρ.Qa ∧ b.Holds 1
def MayDraw (ℓ : ℕ) : Prop := b.att < ρ.Qa ∧ ℓ ∈ b.slots
def MayAnswer (ℓ : ℕ) : Prop := b.res < ρ.Q ∧ ℓ ∈ b.slots
end Books
end RimeCapped.Levers
