import Graupel.Flat.Statement.Reductions.Signer
import Graupel.Statement.Reductions.Rows
/-! # Flat Graupel's reductions: the table and the generator

toOpening, toCircular and toBlocks play the ideal signer on rows or blocks that their problems give, and return whether
the caller forged. toCore makes the table uniform, and toInner makes the blocks fresh. To write a value means to fix an
oracle's answer at a point, ahead of the oracle. name is the function that gives the table's hash. -/
noncomputable section
namespace Graupel.Flat.Signer
open Classical Finset Function Common
open Graupel.Proof.Sign (Caps)
variable {Q' β : Type} {R : Q' → Type} (C : Caps) (name : Published → Digest)

/-- The table, as values written at the five points from which it is expanded, and other at all other points. -/
def written (T : Table) (other : (z : Fixed) → Prog Q' R z.Ans) : (z : Fixed) → Prog Q' R z.Ans
  | .expandA ρ => if ρ = T.ρ then pure T.A else other (.expandA ρ)
  | .halvesSk seed => if seed = T.seed then pure T.halvesSk else other (.halvesSk seed)
  | .halvesOk seed => if seed = T.seed then pure T.halvesOk else other (.halvesOk seed)
  | .zMatrix seed => if seed = T.seed then pure T.zMatrix else other (.zMatrix seed)
  | .wMatrix h => if h = name T.toPublished then pure T.wMatrix else other (.wMatrix h)
/-- The rows (a, c0) under sk and under ok. -/
abbrev Rowed := (rowsSk.R × rowsSk.R) × rowsOk.R × rowsOk.R
/-- The table of the public data, a seed and rows. -/
def Given.table (G : Given) (seed : Key) (r : Rowed) : Table :=
  ⟨⟨⟨G.ρ, G.t, seed, r.1.2, r.2.2⟩, G.A, r.1.1, r.2.1⟩, G.wMatrix, G.zMatrix⟩
/-- The dealer's draw for the matrix M: uniform ρ, A and M_w, a key that passes the key test, Γ and the lock secrets. -/
def holder (M : ZMatrix) : PMF Holder := (unif (Key × Mat × WMatrix)).bind fun x => testedKey.bind fun s =>
  (roundedGamma (gammaCentre s)).bind fun Γ => Lock.secrets.map fun g => ⟨⟨x.1, x.2.1, Common.image x.2.1 s, x.2.2, M⟩, s, Γ, g⟩
/-- The same for a uniform M. -/
def holders : PMF Holder := (unif ZMatrix).bind holder

/-! ## The rows -/
/-- The real steps with private oracles, where the table answers first. -/
def planted (k : Table × Holder × GeneratorSeed) : Code (Two R Top.Ans) Top.Ans Named Batch Digest Try Unit :=
  real C k.2.1 (fun z => call (Sum.inr (Top.inner z)))
    (fun z s => (·, s) <$> match z with
      | .inl z => call (Sum.inr (Sum.inl z))
      | .inr z => written name k.1 (fun z => call (Sum.inr (Sum.inr z))) z)
    (batch C (fun z => call (Sum.inr (Top.label z))) k.2.2)
/-- The signing steps on the generator's seed and the rows that rows gives for a holder. -/
def tabled (rows : Holder → Prog Q' R (GeneratorSeed × Rowed)) : Layer Published TopReply Output Unit R Bool where
  σ := (Table × Holder × GeneratorSeed) × Tries Named Try × Unit
  Z := Top
  V := Top.Ans
  ν := Top.dist
  first _ := do
    let k ← sample holders; let seed ← sample (unif Key); let r ← (rows k).via fun x => call (Sum.inl x)
    let T := k.table seed r.2
    pure (T.toPublished, (T, k, r.1), .start, ())
  host := hosting C (planted C name) (·.2.1.pk)
  last o s := (planted C name s.1).forges s.1.2.1.pk o s.2
/-- The solver of ring-LWE under the opening key. It forms the rows as Graupel.toOpening does, from one call. -/
def toOpening := tabled C name (R := fun _ : Unit => openingRows.R × openingRows.R) fun k => do
  let x ← sample rowsSk.secret; let rows ← sample (rowsSk.samples true x (payloadSk x k.s k.Γ)); let y ← call ()
  pure (seedOf x, rows, arrangeOk y.1 + payloadOkMoved k.g, arrangeOk y.2 + (payloadOkKey x k.s.1 + payloadOkLock k.g))
/-- The solver of circular security. It forms the rows as Graupel.toCircular does, from one call. -/
def toCircular := tabled C name (R := fun _ : Unit => circularRows.R × circularRows.R) fun k => do
  let v ← sample seedRest; let y ← call (); let rows ← sample (unif (rowsOk.R × rowsOk.R))
  pure (seedOf (0, v), (y.1, y.2 + payloadSk (0, v) k.s k.Γ), rows)
/-- The table becomes uniform. The layer draws the table's seed and all rows uniformly, answers the oracles Fixed itself,
and passes all other calls below. -/
def toCore : Layer Published TopReply Output Given MidReply Output where
  σ := Table
  Z := Fixed
  V := Fixed.Ans
  ν := Fixed.dist
  first G := (fun x : Key × Rowed => let T := G.table x.1 x.2; (T.toPublished, T)) <$> sample (unif _)
  host
    | .ora (.inl z), T => .ask (.inl (.ora z)) fun v => .ret (v, T)
    | .ora (.inr z), T => (·, T) <$> written name T (fun z => call (Sum.inr z)) z
    | .more x, T => .ask (.inl (.more x)) fun v => .ret (v, T)
    | .use u, T => .ask (.inl (.use u)) fun v => .ret (v, T)
  last o _ := pure o

/-! ## The blocks -/
/-- Values written into the oracles Label. -/
abbrev Marks := Tab Label.Ans
def Marks.read (T : Marks) (other : (z : Label) → Prog Q' R z.Ans) (z : Label) : Prog Q' R z.Ans := (T z).elim (other z) pure
/-- Draws the piece u and the coin, takes streams and a value from make for each block, and writes the coin, the
identifiers ids and the streams at their points. -/
def rewrite (make : Prog Q' R (Streams × β)) (ids : Fin 8 → Seed) (x : Batch) (T : Marks) :
    Prog Q' R (Digest × List (Seed × β) × Marks) := do
  let (u, coin) ← sample (unif (Digest × Digest)); let r ← each (x.extra + 1) fun _ => make
  let no (b : Fin (x.extra + 1)) : Fin 8 := b.castLE x.extra.2
  pure (u, List.ofFn fun b => (ids (no b), (r b).2), (List.finRange _).foldl (fun T b =>
    update (update T (.blockId coin (no b)) (some (ids (no b)))) (.streams (ids (no b))) (some (r b).1))
    (update T (.coin x.tid x.commitments (x.pre ++ u :: x.post)) (some coin)))
/-- The real steps with private oracles, on the blocks that make gives. -/
def marking (make : Prog Q' R (Streams × Clear)) (k : Holder) : Code (Two R Mid.Ans) Mid.Ans Named Batch Digest Try Marks :=
  real C k (fun z => call (Sum.inr (Sum.inl z)))
    (fun z T => (·, T) <$> match z with
      | .inl z => call (Sum.inr (Sum.inl z))
      | .inr z => T.read (fun z => call (Sum.inr (Sum.inr z))) z)
    fun x n T => if n + x.extra < C.blocks then
      sample (unif _) >>= fun ids => some <$> rewrite (make.via fun y => call (Sum.inl y)) ids x T else pure none
/-- The solver of the generator asks its problem once for each block, and plays all steps of the ideal signer. -/
def toBlocks : Layer Given MidReply Output Unit (fun _ : Unit => Streams × Clear) Bool where
  σ := Holder × Tries Named Try × Marks
  Z := Mid
  V := Mid.Ans
  ν := Mid.dist
  first _ := (fun k => (k.toGiven, k, .start, fun _ => none)) <$> sample holders
  host := hosting C (marking C (call ())) (·.pk)
  last o s := (marking C (R := fun _ : Unit => Streams × Clear) (call ()) s.1).forges s.1.pk o s.2
/-- Blocks become fresh. A request for blocks goes below as a number, and the reply gives the identifiers. The layer
draws the piece, the coin and the streams, and writes them with the identifiers. It answers the oracles Label itself. -/
def toInner : Layer Given MidReply Output Given InReply Output where
  σ := Marks
  Z := Label
  V := Label.Ans
  ν := Label.dist
  first G := pure (G, fun _ => none)
  host
    | .ora (.inl z), T => .ask (.inl (.ora z)) fun v => .ret (v, T)
    | .ora (.inr z), T => (·, T) <$> T.read (fun z => call (Sum.inr z)) z
    | .more x, T => .ask (.inl (.more x.extra)) fun
      | some ids => (fun r => (some r.1, r.2.2)) <$> rewrite ((·, ()) <$> sample (unif Streams)) ids x T
      | none => .ret (none, T)
    | .use u, T => .ask (.inl (.use u)) fun v => .ret (v, T)
  last o _ := pure o
end Graupel.Flat.Signer
