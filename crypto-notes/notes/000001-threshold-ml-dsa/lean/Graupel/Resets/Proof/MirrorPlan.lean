import Graupel.Adaptive.Whole.Proof.MirrorFrame
import Graupel.Resets.Proof.Plan
/-! # Graupel under copies: both sides of the simulation by the layer front, at fixed tables -/
noncomputable section
namespace Graupel.Resets.Mirror
open Classical Finset Function Common Graupel.Proof Graupel.Falls
open Common.Hop (eval val indB)
open Common (Nothing)
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law pair)
open Graupel.Falls.Mirror (go)
open Graupel.Resets.Wide (Setting Memory Dealt Stem Top Place At Live Content Fixed Seeds part plain table)
variable {E : Evaluator}

/-! ## Tables -/
/-- The tables of the games on single attempts, the gate values of honest pairs, the masks, and the values of the random
functions at inputs that name another pair. -/
structure Data where
  (g : (z : Table') → z.Ans) (value : Gate.Edge → Key) (mask : Shifted.Point → Opener) (spare : (c : PrfCall) → c.Ans)
namespace Data
variable (D : Data)
def top (z : Top) : z.Ans engine := D.g (.top z)
def «seal» (st : Stem) (o : Opener) : Digest × Digest × Rounded := D.g (.seal (st, o))
def rd (z : Place) : z.Ans := D.g (.place z)
def oracle : (z : Oracle) → z.Ans
  | .H x => D.top (.inl (.inl (.inl (.h x))))
  | .expandA ρ => D.top (.inr (.a ρ))
  | .halvesSk seed => D.top (.inr (.main seed))
  | .halvesOk seed => D.top (.inr (.sub seed))
  | .coinCommit tid i o => let y := D.seal (.coin tid i) o; (y.1, y.2.1)
  | .coin tid L pieces => D.g (.coin (tid, L, pieces))
  | .blockId coin b => D.top (.inl (.inr (.name coin b)))
  | .streams id => D.top (.inl (.inr (.gen id)))
  | .wCommit rid a i o => let y := D.seal (.w rid a i) o; (y.1, y.2.2)
  | .gate view i κ a => D.mask (view, i, κ, a)
  | .lockMatrix rid a ct tag => D.top (.inl (.inl (.inr ⟨((rid, a), ct), tag⟩)))
  | .zMask rid a i uk => D.top (.inl (.inl (.inl (.hide (rid, a) i uk))))
/-- The random function of the pair that an input names. -/
def own : (x : PrfInput) → x.Ans
  | .pad i j k x => part k (D.g (.pad ((k, x), i, j)))
  | .gate i j d k => D.value ((i, j), d, k)
  | .coins i s u x => D.rd ⟨i, s, u, x⟩
/-- The table that the game on random functions reads. -/
def cell : (z : Cell) → z.Ans
  | .inl z => D.oracle z
  | .inr c => if c.1 = pair c.2 then D.own c.2 else D.spare c
/-- The tables of the games on the gate, and the answers to the calls of the code plain. -/
def box : (z : Gate.Edge ⊕ Shifted.Point) → Shifted.Cell.Ans z | .inl e => D.value e | .inr z => D.mask z
def low : (z : Shifted.Call ⊕ Table') → Two Shifted.Call.Reply Table'.Ans z
  | .inl x => eval D.box (Shifted.answer (fun e => call (R := Shifted.Cell.Ans) (Sum.inl e)) (fun z => call (R := Shifted.Cell.Ans) (Sum.inr z)) x)
  | .inr z => D.g z
def mu (pk : PK) (msg : Bytes) : Bytes := take 64 (D.oracle (.H (take 64 (D.oracle (.H pk.encode)) ++ msg)))
def passes (st : Stem) (c : Digest) (o : Opener) : Option (Digest × Rounded) :=
  if (D.seal st o).1 = c then some (D.seal st o).2 else none
end Data

/-! ## The two sides -/
/-- The primitives, the committee, the corrupt parties, the count, the tables and the dealt secrets. -/
structure Scene (E : Evaluator) where (F : Primitives E) (T N : ℕ) (C : Finset Party) (k : Count) (D : Data) (κ : Dealt)
namespace Scene
variable (G : Scene E)
abbrev P : Setting E := Wide.setting G.F G.T G.N G.C G.κ
/-- The state that the dealer gave party j. -/
def dealt (j : Party) : State E := Resets.dealt G.F G.T G.N G.P.T (G.κ.share j) (fun i => G.κ.K (min j i, max j i)) j
abbrev sec (j : Party) : Secrets := (G.dealt j).secrets
/-- The answers to the calls of party j. -/
def code (j : Party) (x : Call E) : x.Ans := eval G.D.cell (answers G.F G.C (G.sec j) x)
/-- A move of the game on random functions, and its verdict. -/
def left (x : Move) (s : Real E) : x.Reply × Real E := eval G.D.cell (host G.F G.C x s)
def leftEnd (f : Bytes × Sig) (s : Real E) : Bool := eval G.D.cell (last G.F G.C G.k f s)
def leftStart : Real E := ⟨⟨G.P.T, G.dealt, []⟩, ⟨[], [], []⟩, []⟩
/-- The answer to a request, with the memory after it. -/
def ask (x : Wide.Call E) (m : Memory E) : x.Reply × Memory E :=
  let r := eval G.D.low ((plain G.P G.κ).serve G.P x (m, ())); (r.1, r.2.1)
def below : (x : Wide.Call E ⊕ Empty) → Memory E → Two Wide.Call.Reply Nothing x × Memory E
  | .inl x, m => G.ask x m
  | .inr e, _ => e.elim
/-- A move under the layer front, and the verdict below. -/
def right (x : Move) (s : List (Thin E) × Memory E) : x.Reply × List (Thin E) × Memory E :=
  let r := go G.below (fronting G.F G.T G.N G.C G.P.T x s.1) s.2; (r.1.1, r.1.2, r.2)
def rightEnd (f : Bytes × Sig) (m : Memory E) : Bool :=
  eval G.D.low ((Wide.gated G.F G.T G.N G.C G.k.late).last (if weight f.2.h ≤ 55 then some f else none) (G.κ, m, ()))
/-- Fewer than T parties are corrupt. -/
structure Fits : Prop where (few : #G.C < G.T) (room : G.T ≤ G.N) (most : G.N ≤ 128)
/-- The shares lie on one polynomial of degree below T. -/
def Shared : Prop := ∃ a, G.κ.share = Adaptive.shares G.T (ringElement G.κ.keys.x') a

/-! ## Values -/
/-- The opener and the commitment of a start, and the opener of an attempt. -/
def opC (x : Start) : Opener := G.D.rd ⟨x.party, x.string, .coinOpener, ⟨G.P.tid x.task, 0, 0⟩⟩
def commit (x : Start) : Digest := (G.D.seal (.coin (G.P.tid x.task) x.party) (G.opC x)).1
def opW (j : Party) (s : Seed) (rid : Digest) (a : Attempt) : Opener := G.D.rd ⟨j, s, .wOpener, ⟨rid, a, 0⟩⟩
/-- The batch that the openers o give on the list L. -/
def tossed (t : Task) (L : ByParty Digest) (o : ByParty Opener) : Option (Fixed E) :=
  let r (k : Party) := G.D.passes (.coin (G.P.tid t) k) ((L k).getD 0) ((o k).getD 0)
  if ∀ k ∈ t.signers, (r k).isSome then
    let coin := G.D.g (.coin (G.P.tid t, L, t.signers.sort.map fun k => ((r k).getD 0).1))
    some ⟨t, L, coin, List.ofFn fun b => E.eval G.P.T
      (eval G.D.low (Up.streams (fun z => table (.top z)) coin t.extra) b)⟩
  else none
/-- The commitment and the body of an attempt. -/
def fixes (u : At E) : Digest × Rounded := let c := G.D.seal (.w (u.B.rid G.P) u.a u.j) (G.opW u.j u.s (u.B.rid G.P) u.a)
  (c.1, c.2.2 + eval G.D.low (Wide.veiled G.P G.κ u))
/-- The gate value of the pair i, k for the key of i, and this key. -/
def value (d : Digest) (i k : Party) : Key := if i ∈ G.C ∨ k ∈ G.C then G.P.value d i k else G.D.value (Gate.edgeOf d i k)
def kappa (d : Digest) (S : Finset Party) (i : Party) : Key :=
  ((List.finRange 128).filterMap fun k => if k ∈ S.erase i then some (G.value d i k) else none).foldl xor 0
/-- The message of step W1. -/
def message (j : Party) (s : Seed) (W : Content E) : ByAttempt Opener × ByParty Key := let d := W.view G.P
  (fun a => if a ∈ W.I then some (xor (G.opW j s (W.rid G.P) a) (G.D.mask (d, j, G.kappa d W.t.signers j, a))) else none,
    fun k => if k ∈ W.t.signers.erase j then some (G.value d k j) else none)
/-- What step W2 gives for one attempt, where r is the party's own opener. -/
def steered (z : Wide.Spot E) (r : Opener) : Option (Option Pick) :=
  let t (k : Party) := G.D.passes (.w (z.W.rid G.P) z.a k) (((z.W.x z.a).2 k).getD 0) ((z.o z.a k).getD 0)
  if (∀ k ∈ z.W.t.signers, (t k).isSome) ∧ z.o z.a z.j = some r then some (eval G.D.low
    (Up.steer (fun z => table (.top z)) G.P.T.A z.W.μ ((z.W.x z.a).1 - ∑ k ∈ z.W.t.signers, ((t k).getD 0).2))) else none
/-- The messages of steps W2 and W3. -/
def told (y : Live E) : ValueShare := eval G.D.low (Wide.telling G.P G.κ y)
def closed (y : Live E) (v' : ByAttempt (Fin P4)) (l' : Fin P4) : LockShare × ResponseShare :=
  eval G.D.low (Wide.closing G.P G.κ (fun z => table (.top z)) y v' l')
/-- What a party keeps of an attempt. -/
def kept (j : Party) (s : Seed) (rid : Digest) (S : Finset Party) (a : Attempt) (b : E.Block) : Kept E :=
  ⟨s, b, modq fun i => smudge E .wide q (Sums.nonceShare E G.P.T S b a j (G.κ.share j) (i.castAdd _))
    (G.D.rd ⟨j, s, .wideNoise, ⟨rid, a, 0⟩⟩ i), G.opW j s rid a⟩
def held (y : Live E) : Kept E × Pick := (G.kept y.j y.s (y.B.rid G.P) y.B.t.signers y.a y.b, y.pick)
end Scene

/-- The simulation at fixed tables. -/
def Simulated : Prop := ∀ (E : Evaluator) (G : Scene E) (p : Prog Move Move.Reply (Bytes × Sig)), G.Fits → G.Shared →
  val (fun x s => .pure (G.left x s)) (fun f s => indB (G.leftEnd f s)) p G.leftStart ≤
    val (fun x s => .pure (G.right x s)) (fun f s => indB (G.rightEnd f s.2)) p ([], .start)
/-- From fixed tables to the games. -/
def Lifted : Prop := Simulated → Mirrors
end Graupel.Resets.Mirror
