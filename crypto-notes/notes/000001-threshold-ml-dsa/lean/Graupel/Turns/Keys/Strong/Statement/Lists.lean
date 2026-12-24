import Graupel.Statement.Strong.Release.Layers
import Graupel.Turns.Keys.Statement.Tokens.Layers
/-! # After key generation, the strong and one-more forms: lists of signatures, and the solvers below the ideal signer

The layers are those of Graupel/Statement/Strong/Release/Layers and Graupel/Statement/OneMore/Pack, for any scheme on
Graupel's table and with the three stages. After the ideal key generation the reduction to MSIS draws once from the sampler
that the adversary names, like the reductions that Keys/Statement/Stages lists, so its term has content only where the
sampler is code. The layers sifting and packing and the reduction to MSIS test all pairs of signatures as they are written,
about 2 ^ 122 tests at 2 ^ 61 signatures, which no claim counts. Sorting does the same in time n log n. The order of reading is this file, Plain, Zero and Tokens. -/
noncomputable section
namespace Graupel.Turns.Keys.Strong
open Classical Finset Function Common Common.Threshold
open Common (Layer)
open Graupel.Proof Graupel.Proof.Two
open Graupel.Tamper (Named Near any late shifted)
open Graupel.IdealKeygen (Choice drawn cutGamma narrowSk)
open Graupel.OneMore (pack)
open Graupel.Release.Marks (Points pointed)
open WithTokens (Signing Moved showing move)

/-! ## Lists -/
/-- The two forms, and the calls of the hash that the first layers make for each listed signature. -/
inductive Form | points | more
def Form.calls : Form → ℕ | points => 11 | more => 7
section
variable {Aux Mark O D : Type} {RO : O → Type} (S : Scheme (terms Aux Mark) O RO) (o : Origin)
/-- The adversary names the key, a message and a list of signatures. -/
abbrev Many (Aux Mark : Type) := Threshold.Holding (terms Aux Mark) × Bytes × List Sig
variable (D) in
/-- A layer that passes each call on and ends with last, which may call the hash. ora names Graupel's oracles among those of S. -/
def ending {α β : Type} (ora : (z : Oracle) → Prog O RO z.Ans)
    (last : ∀ {Q : Type} {R : Q → Type}, (Bytes → Prog Q R Out) → PK → α → Prog Q R β) :
    Layer (View S) (Reply o (Move.Reply (S := S)) D) α (View S) (Reply o (Move.Reply (S := S)) D) β where
  σ := PK
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i, i.1.pk)
  host x pk := (·, pk) <$> call (Sum.inl x)
  last a pk := last (fun x => (ora (.H x)).via fun z => call (Sum.inl (Sum.inl (Sum.inl (Move.oracle z))))) pk a
/-- The first n signatures, each with the verdict of the stock verifier and the commitment that it recomputes. -/
def marked {Q : Type} {R : Q → Type} (n : ℕ) (hash : Bytes → Prog Q R Out) (pk : PK) (a : Many Aux Mark) :
    Prog Q R (List (Prop × OneMore.High × Sig)) :=
  (a.2.2.take n).mapM fun s => do pure (← accepts hash 55 pk a.2.1 s, (← recompute hash pk a.2.1 s).2.1, s)
variable (D) (ora : (z : Oracle) → Prog O RO z.Ans) (n : ℕ)
/-- This layer keeps the valid signatures among the first n, each once. -/
def sifting := ending D S o ora fun hash pk (a : Many Aux Mark) =>
  (fun m => ((a.1, a.2.1, ((m.filter fun e => decide e.1).map (·.2)).dedup) : Many Aux Mark)) <$>
    (a.2.2.take n).mapM fun s => (·, s) <$> accepts hash 55 pk a.2.1 s
/-- This layer packs the signatures if all are valid and their commitments differ. -/
def packing := ending D S o ora fun hash pk (a : Many Aux Mark) => (fun m => (⟨a.1, a.2.1,
    ⟨if (∀ e ∈ m, e.1) ∧ (m.map (·.2.1)).Nodup then pack (m.map (·.2)) else [], 0, fun _ => false⟩⟩ : Forgery (terms Aux Mark))) <$>
  marked n hash pk a
/-- The dealer's keys, for a given seed of the matrix. -/
def keysAt (ρ : Key) : Prog Oracle Oracle.Ans Keys := do
  let seed ← sample (unif Key)
  let A ← call (Oracle.expandA ρ); let a ← call (Oracle.halvesSk seed); let a' ← call (Oracle.halvesOk seed)
  let s ← sample testedKey; let Γ ← sample (roundedGamma (gammaCentre s)); let g ← sample (each 5 fun _ => lockSecret)
  let sk ← sample rowsSk.secret; let ok ← sample rowsOk.secret
  let b ← sample (rowsSk.body a sk (payloadSk sk s Γ)); let b' ← sample (rowsOk.body a' ok (payloadOk sk s.1 g ok))
  pure ⟨⟨⟨ρ, image A s, seed, b, b'⟩, A, a, a'⟩, s, Γ, g, sk, ok⟩
variable {S D} (C : Finset Party) (M : Model S) (K : Key → Dealt S D)
  (planted : Rho × Mat → (z : O) → Prog (Bytes ⊕ O) (Two (fun _ => Out) RO) (RO z))
/-- The reduction to MSIS runs the real game with stages on the given matrix, and subtracts two responses with one
commitment. K ρ is the scheme's dealer for the seed ρ, and planted a answers the oracles with the matrix a.2 at the seed a.1. -/
def toMsis : Layer (View S) (Reply o (Move.Reply (S := S)) D) (Many Aux Mark) (Rho × Mat) (fun _ : Bytes => Out) (Vec 5 Fq × Vec 6 Fq) :=
  let L (a : Rho × Mat) := (K a.1).playing o C (K a.1).dist (planted a) ()
    (fun x g => (fun r => (r.1, r.2, ())) <$> (M.answer x g.1).via (planted a)) (fun _ _ _ _ => ([] : List Unit))
    (fun (y : Many Aux Mark) _ g => (fun m =>
      let x := ((m ×ˢ m).find? fun e => e.1.2.1 = e.2.2.1 ∧ e.1.2.2.z ≠ e.2.2.2.z).elim 0 fun e => e.1.2.2.z - e.2.2.2.z
      (x, -a.2.app x)) <$> marked n (fun x => (ora (.H x)).via (planted a)) g.1.log.pub.pk y) (0, 0)
  { σ := (Rho × Mat) × Option Unit × Option Bool × (Keys × Config S × Unit) × List Unit
    Z := O
    V := RO
    ν := (K 0).dist
    first a := (fun y => (y.1, a, y.2)) <$> (L a).first ()
    host x s := (fun r => (r.1, s.1, r.2)) <$> (L s.1).host x s.2
    last y s := (L s.1).last y s.2 }
end

/-! ## The solvers, which also count the outputs that up names as wins -/
variable (o : Origin) (up : Sign.Output → Prop)
/-- The output is one that up names, or it holds a valid signature at a point that is not spent. -/
def won {Q : Type} {R : Q → Type} (n : Points) (hash : Bytes → Prog Q R Out) (pk : PK) (y : Sign.Output) : Prog Q R Bool :=
  if up y then pure true else n.beaten hash pk y
/-- The ideal signer on the table that rows gives, with the record of points and one change. -/
def dealtTable {Q : Type} {R : Q → Type} (rows : Sign.Holder → Prog Q R (Sign.Rowed engine)) :=
  late (pointed (Reductions.tabled caps engine rows) id (·.2.1.pk) fun y s n =>
      won up n ((Sign.planted caps engine s.1).hash s.2.2) s.1.2.1.pk y) Sign.Call.isOra any false
    fun d s => pure (true, ((s.1.1.1, shifted d s.1.1.2), s.1.2), s.2)
/-- The layer IdealKeygen.tabled, with this record and last step. -/
def drawnTable {Q τ : Type} {R : Q → Type} (start : Sign.Holder → Prog Q R (Halves × τ))
    (finish : Choice → Sign.Holder → τ → PMF (GeneratorSeed × Halves)) :=
  drawn (I'' := Unit) (dealtTable up (R := R) fun _ => pure (0, 0, 0)) (onBelow Sign.Call.isOra) any (fun _ => do
      let (rho, seed, A) ← sample (unif (Key × Key × Mat)); let k ← sample (Two.Sign.holder engine rho A)
      let r ← (start k).via fun x => call (Sum.inl x)
      pure (⟨rho, k.T, seed, 0, 0⟩, r.2, none, ((⟨rho, seed, A, r.1.1, r.1.2⟩, k, 0), .start, ()), Points.start))
    fun (c : Choice) t s => do
      let k := { s.2.1.1.2.1 with γ := ← sample (cutGamma s.2.1.1.2.1.s c.centre) }; let r ← sample (finish c k t)
      pure (r.2, s.1, ((s.2.1.1.1, k, r.1), s.2.1.2), s.2.2)
/-- The reduction to ring-LWE under the opening key. The rows are those of Graupel.toOpening and IdealKeygen.toOpening. -/
def toOpening : (o : Origin) → Layer (Sign.Public engine.toEngine) (Signing o) Sign.Output Unit
    (fun _ : Unit => openingRows.R × openingRows.R) Bool
  | .dealer => showing.comp (dealtTable up fun k => do
      let x ← sample rowsSk.secret; let rows ← sample (rowsSk.samples true x (payloadSk x k.s k.γ)); let y ← call ()
      pure (seedOf x, rows, arrangeOk y.1 + payloadOkMoved k.D, arrangeOk y.2 + (payloadOkKey x k.s.1 + payloadOkLock k.D)))
  | .ideal => drawnTable up
      (fun k => do let S ← sample (partsOf sparseTernary); let a ← sample (unif rowsSk.R); let y ← call ()
                   pure ((a, arrangeOk y.1 + payloadOkMoved k.D), S, a, y.2))
      fun c k t => do
        let x := (t.1, ← c.values); let b ← narrowSk.body t.2.1 x (payloadSk x k.s k.γ)
        pure (seedOf x, b, arrangeOk t.2.2 + (payloadOkKey x k.s.1 + payloadOkLock k.D))
/-- The reduction to circular security. -/
def toCircular : (o : Origin) → Layer (Sign.Public engine.toEngine) (Signing o) Sign.Output Unit
    (fun _ : Unit => circularRows.R × circularRows.R) Bool
  | .dealer => showing.comp (dealtTable up fun k => do
      let v ← sample seedRest; let y ← call (); let rows ← sample (unif (rowsOk.R × rowsOk.R))
      pure (seedOf (0, v), (y.1, y.2 + payloadSk (0, v) k.s k.γ), rows))
  | .ideal => drawnTable up (fun _ => do let y ← call (); let r ← sample (unif (rowsOk.R × rowsOk.R)); pure ((y.1, r.1), y.2, r.2))
      fun c k t => c.seeds.map fun v => (seedOf (0, v), t.1 + payloadSk (0, v) k.s k.γ, t.2)
/-- The solvers of the generator and of the lock. -/
def toBlocks := late (pointed (Reductions.toBlocks caps engine) id (·.1.pk) fun y s n =>
    won up n ((Sign.marking caps engine (fun _ => call ()) s.1).hash s.2.2) s.1.1.pk y) Sign.Call.isOra any false
  fun (d : Moved o) s => (fun k => (true, ((k, s.1.1.2), s.1.2), s.2)) <$> sample (move o d s.1.1.1)
def toLock := late (pointed (Reductions.toLock caps engine) id (·.pk) fun y s n =>
    won up n ((Sign.locking caps engine s.1).hash s.2.2) s.1.pk y) Sign.Call.isOra any false
  fun (d : Moved o) s => (fun k => (true, (k, s.1.2), s.2)) <$> sample (move o d s.1.1)
/-- The move of the vector that stands for the rounding error of Γ. -/
def slide : (o : Origin) → Moved o → Fin 128 → ℝ | .dealer, d, k => d.1 k | .ideal, d, k => d.1.1 k + d.2.1 k
/-- The key-only forger of Strong/Release/Layers, which moves this vector at the change. -/
def toForger := late (Graupel.Release.Marks.toForger caps engine.toEngine) Sign.Call.isOra any ([], ⟨[], 0, fun _ => false⟩)
  fun (d : Moved o) s => pure (true, ({ s.1.1 with r := fun k => s.1.1.r k + slide o d k }, s.1.2), s.2)
end Graupel.Turns.Keys.Strong
