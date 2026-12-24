import Ml87.Glaze.Centred.Game.Proof.Sessions.Right
-- A copy of `Glaze.Centred.Game.Proof.Sessions.Cells` at the constants of ML-DSA-87.
/-! # Sessions: the low layer over hidden cells -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} (U : PieceSet Γ.ρ) (Z : ℝ)

inductive Name (Γ : Setting) | seed (x : Place Γ) | draw (id : B32) (n : ℕ) (i : Party Γ.ρ) | coin (id : B32) (n : ℕ)
inductive Cell (Γ : Setting)
  | seed (sd : B32) | listed (p : Entry × Measure (Vec 257)) | drawn (y : Latent Γ × Pair)
  | coin (E : ℤ × Bool) (u : Party Γ.ρ → Score) | shares (u : Party Γ.ρ → Score) | share (x : Score)
abbrev OnCells (Γ : Setting) := Prog (Store.Op (Name Γ) (Cell Γ) (Cell Γ)) Store.Op.Ans
def cellOp (x : Store.Op (Name Γ) (Cell Γ) (Cell Γ)) : OnCells Γ x.Ans := call x
/-- The coin with its shares among `S`, given the shares that were read. -/
def shareLaw (S : Finset (Party Γ.ρ)) (B : Order Γ) (known : Party Γ.ρ → Option Score) : PMF (Cell Γ) := (Γ.row B.row).coin.bind fun E =>
  (given (Common.unif _) fun u : Party Γ.ρ → Score => ∑ l ∈ S, u l = E.1 ∧ ∀ l v, known l = some v → u l = v).map (.coin E)
/-- What the low layer keeps beside the core: the distribution of each cell that a late store would hold, and the shares read. -/
structure Track (Γ : Setting) where
  law : Name Γ → Option (PMF (Cell Γ)) := fun _ => none
  read : B32 × ℕ → Party Γ.ρ → Option Score := fun _ _ => none
/-- The calls of the core on cells: a whole cell with the distribution that it should have, and the coin. -/
inductive Take (Γ : Setting) | whole (x : Name Γ) (p : PMF (Cell Γ)) | coin (id : B32) (n : ℕ) (S : Finset (Party Γ.ρ)) (B : Order Γ)
/-- Reads a cell if its tracked distribution is the one that is asked for, and draws afresh otherwise. -/
def take : (x : Take Γ) → Track Γ → OnCells Γ (Cell Γ × Track Γ)
  | .whole x p, t => if t.law x = some p then
      (fun r => (r.getD (.share 0), { t with law := update t.law x none })) <$> cellOp (.ask x fun c => pure (c, c))
    else (·, t) <$> sample p
  | .coin id n S B, t => if t.law (.coin id n) = some (shareLaw S B (t.read (id, n))) ∧ ∃ l ∈ S, t.read (id, n) l = none then
      (fun r => (r.getD (.share 0), { t with law := update t.law (.coin id n) none })) <$> cellOp (.ask (.coin id n) fun c => pure (c, c))
    else (fun E => (.coin E 0, t)) <$> sample (Γ.row B.row).coin
def Cell.toSeed : Cell Γ → B32 | seed sd => sd | _ => 0
def Cell.toCoin : Cell Γ → ℤ × Bool | coin E _ => E | _ => (0, false)
def Cell.vector : Cell Γ → Party Γ.ρ → Score | coin _ u | shares u => u | _ => 0
def Cell.toShare : Cell Γ → Score | share x => x | _ => 0
variable (g : Bytes → Out) (N : Test.Counts) (d : Deal Γ.ρ) (a : Rho × Mat)
/-- The distributions of a cell of draws, before and after Commit. -/
def listLaw (S : Finset (Party Γ.ρ)) (B : Order Γ) (i : Party Γ.ρ) : PMF (Cell Γ) := (listed (Γ.Δ.shape B.row (Γ.Δ.rest d S i))).map .listed
def growth (S : Finset (Party Γ.ρ)) (B : Order Γ) (i : Party Γ.ρ) (w : Twist Γ.R) : Cell Γ → PMF (Cell Γ)
  | .listed p => (committed (Γ.row B.row) a.2 (Γ.Δ.rest d S i) p w).map fun r => .drawn ((p.1, w, r.1), r.2)
  | c => pure c
def drawLaw (S : Finset (Party Γ.ρ)) (B : Order Γ) (i : Party Γ.ρ) (w : Twist Γ.R) : PMF (Cell Γ) :=
  (listLaw d S B i).bind (growth d a S B i w)
/-- A nonce from its cell. -/
def nonceFrom (id : B32) (n : ℕ) (A : Team Γ) (i : Party Γ.ρ) (w : Twist Γ.R) :
    Prog (Take Γ) (fun _ => Cell Γ) (Latent Γ × Pair) := do
  match ← call (Take.whole (.draw id n i) (drawLaw d a A.set A.order i w)) with
  | .drawn y => pure y
  | _ => sample ((Γ.test U Z).draw d (keyOf d a) A i w)
/-- The low layer on cells. -/
def celled : (x : Low U Z) → Core U Z × Track Γ → OnCells Γ (x.Ans × Core U Z × Track Γ)
  | .hash x, c => pure (g x, c)
  | .core id n p x, c => (fun r => (r.1.1, r.1.2, r.2)) <$> (coreBy U Z g N d a (nonceFrom U Z d a id n)
      (fun A => Cell.toCoin <$> call (R := fun _ => Cell Γ) (Take.coin id n A.set A.order)) p x c.1).serve take c.2
  | .list id n S B i, c => (fun _ => ((), c.1, { c.2 with law := update c.2.law (.draw id n i) (some (listLaw d S B i)) })) <$>
      cellOp (.put (.draw id n i) (listLaw d S B i))
  | .grow id n S B i w, c => (fun _ => ((), c.1, { c.2 with
      law := update c.2.law (.draw id n i) ((c.2.law (.draw id n i)).map (·.bind (growth d a S B i w))) })) <$>
      cellOp (.step (.draw id n i) (growth d a S B i w))
  | .arm x, c => (fun _ => ((), c.1, { c.2 with law := update c.2.law (.seed x) (some ((Common.unif B32).map .seed)) })) <$>
      cellOp (.put (.seed x) ((Common.unif B32).map .seed))
  | .seed x, c => (fun r => (r.1.toSeed, c.1, r.2)) <$> take (.whole (.seed x) ((Common.unif B32).map .seed)) c.2
  | .deal id n S B, c => if (S \ U.1).Nonempty then do
      cellOp (.put (.coin id n) (shareLaw S B fun _ => none))
      let r ← cellOp (.ask (.coin id n) fun x => (Common.unif (Party Γ.ρ → Score)).map fun junk =>
        (.shares fun l => if l ∈ S ∩ U.1 then x.vector l else junk l, x))
      let u := (r.getD (.share 0)).vector; let known l := if l ∈ S ∩ U.1 then some (u l) else none
      pure (u, c.1, ⟨update c.2.law (.coin id n) (some (shareLaw S B known)), update c.2.read (id, n) known⟩)
    else (·, c) <$> sample (Common.unif _)
  | .hide id n p S B i, c => let known := c.2.read (id, n)
    if c.2.law (.coin id n) = some (shareLaw S B known) ∧ i ∈ S ∧ known i = none ∧ ∃ l ∈ S, l ≠ i ∧ known l = none then do
      let y := ((← cellOp (.ask (.coin id n) fun x => pure (.share (x.vector i), x))).getD (.share 0)).toShare
      let known := update known i (some y)
      pure (y + (((c.1.1.1 p).bind (·.scores i)).elim 0 (·.1) : ℤ), c.1,
        ⟨update c.2.law (.coin id n) (some (shareLaw S B known)), update c.2.read (id, n) known⟩)
    else (·, c) <$> sample (Common.unif Score)
abbrev Stock (Γ : Setting) := Name Γ → Option (Cell Γ)
/-- The store that draws at once, and the store that keeps distributions. -/
def now : (x : Store.Op (Name Γ) (Cell Γ) (Cell Γ)) → Stock Γ → PMF (x.Ans × Stock Γ)
  | .put i p, s => p.map fun v => ((), update s i (some v))
  | .step i f, s => (s i).elim (pure ((), s)) fun v => (f v).map fun v => ((), update s i (some v))
  | .ask i f, s => (s i).elim (pure (none, s)) fun v => (f v).map fun r => (some r.1, update s i (some r.2))
def later : (x : Store.Op (Name Γ) (Cell Γ) (Cell Γ)) → (Name Γ → Option (PMF (Cell Γ))) →
    PMF (x.Ans × (Name Γ → Option (PMF (Cell Γ))))
  | .put i p, s => pure ((), update s i (some p))
  | .step i f, s => pure ((), update s i ((s i).map (·.bind f)))
  | .ask i f, s => (s i).elim (pure (none, s)) fun p =>
      ((p.bind f).map (·.1)).map fun y => (some y, update s i (some (Store.after (p.bind f) y)))
/-- No call at all. -/
def void : (x : Empty) → Unit → PMF ((fun e : Empty => (e.elim : Type)) x × Unit) := fun e => e.elim

/-! ## The four hosts of the control layer -/
variable (j : Party Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32)
abbrev LeftSt (Γ : Setting) := Left Γ × Table Γ
def leftHost : (y : Inner Γ) → LeftSt Γ → PMF (y.Ans × LeftSt Γ) := under (tabled g) (reading U (keyOf d a).pub j)
abbrev NowSt := (Sim Γ × Marks) × (Core U Z × Track Γ) × Stock Γ
def nowHost : (y : Inner Γ) → NowSt U Z → PMF (y.Ans × NowSt U Z) :=
  under (under now (celled U Z g N d a)) (mid U Z j ((Γ.test U Z).seen d) K)
abbrev LaterSt := (Sim Γ × Marks) × (Core U Z × Track Γ) × (Name Γ → Option (PMF (Cell Γ)))
def laterHost : (y : Inner Γ) → LaterSt U Z → PMF (y.Ans × LaterSt U Z) :=
  under (under later (celled U Z g N d a)) (mid U Z j ((Γ.test U Z).seen d) K)
abbrev PlainSt := (Sim Γ × Marks) × Core U Z × Unit
def plainHost : (y : Inner Γ) → PlainSt U Z → PMF (y.Ans × PlainSt U Z) :=
  under (under void (plain U Z g N d a)) (mid U Z j ((Γ.test U Z).seen d) K)
def core₀ : Core U Z := ((fun _ => none, 0), [])
def left₀ : LeftSt Γ := (((real₀ (keyOf d a).pub d K, watch₀ U K), ∅), fun _ => none)
def now₀ : NowSt U Z := (({}, {}), (core₀ U Z, {}), fun _ => none)
def later₀ : LaterSt U Z := (({}, {}), (core₀ U Z, {}), fun _ => none)
def plain₀ : PlainSt U Z := (({}, {}), core₀ U Z, ())

end Glaze.Game.Sess
