import Refine.SeedEngineFirm.Statement.BuiltRules
import Refine.SeedEngineFirm.Statement.HonestGap
/-! # The search names no honest owner of rows or ties

These claims read no code, and they close the two cases that Excused leaves open. The set A holds all preparers but at most f, and its members
answer truly. The values of wires are read from their points. The last claims lead from the machines to the premises. -/
noncomputable section
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Honest (OneSetup Most Slotted Sited Shared Values IsLast)

/-- The lines of the plan end with the rows of the link. Programs keep this rule, and FirmOk does not hold it. -/
def LinkLast (P : Plan) : Prop := ∃ l, P.lines.val = l ++ (dealers P).flatMap Builder.dealerRows
/-- The numbers of preparer j in lane n of the vector of ties i, times their factors, on the values V. -/
def ownSum (P : Plan) (V : Mem) (j i n : ℕ) : ℕ :=
  ((((dealers P).filter (·.owner.val = j)).flatMap (nats ·.numbers.val)).map fun l => match (numbersAt P l).factors with
    | .Direct t a => if t.val = i then a.val * numberAt P V l n else 0
    | _ => 0).sum

section Ring
variable {R T : Type} [CommRing R] (C : Dead R T) (v : View R) (A : ℕ) (x : ℕ → Mem) (o : ℕ → Own R) (log : ℕ → ℕ → Bytes)
/-- The view of preparer j, whose memory is x j. -/
def View.of (j : ℕ) : View R := { v with x := x j }
/-- The value in slot s of lane i of wire w, on the polynomial of degree f through the points of the first members of A. -/
def worth (w i s : ℕ) : R := C.through v.P.terms.f.val A ((listed A).map fun j => point C (v.of x j).toSeen w i) (C.slot v.P.terms s)
/-- The members of A see the same public vectors and are faithful. The blinds of the rows have one value in all slots. -/
structure Group (setup : Bytes) : Prop where
  most : A &&& preparers v.P = A ∧ Most v.P.terms (preparers v.P) A
  each : ∀ j ∈ members A, (x j).publics = v.x.publics ∧ (o j).me = j ∧ (o j).setup = setup ∧ Faithful C (v.of x j) (o j) log
  blinds : ∃ β, ∀ s a, v.t.rows.val[s]? = some (some a) → worth C v A x a.val 0 s = β
/-- The members of A among the holders U answer truly, in a step that is not on a key. -/
def Truly (board : Board) (W : Walk R) (U : ℕ) (answers : List (Option Bytes)) : Prop := (∀ q a b, W.wait ≠ .key q a b) ∧
  ∀ j ∈ members A ∩ members U, ∃ b, answers[(listed U).idxOf j]? = some (some b) ∧ TrueAnswer C (v.of x j) (o j) W board b
/-- The states of a search in which they do so. -/
inductive Walks (board : Board) (setup : Bytes) : Walk R → Prop
  | begin : Walks board setup (begin C v).2
  | take W U answers : Walks board setup W → W.Ok C v → Truly C v A x o board W U answers →
      Walks board setup (take C v W log board setup U answers).2
/-- Row i of line k holds on the values. Its parts add up to zero, and are zero in the slots in which the line has none. -/
def RowTrue (k i : ℕ) : Prop := let L := line v.P k
  let part (s : ℕ) := partOf v.P L i ((reads v.P L i).map fun a => worth C v A x a.1 a.2 s) s
  ∑ s ∈ Finset.range v.P.terms.slots.val, part s = 0 ∧ ∀ s, ¬ PartIn v.P L s → part s = 0
/-- V lists what dealer d knows. On the wires of its link these are the values of the points, and d has dealt by the rules. -/
structure Deals (V : Mem) (d : Dealer) : Prop where
  same : V.points = V.values ∧ V.publics = v.x.publics
  known : ∀ w ∈ nuWires d ++ listWire v.P d :: leafWires v.P d, let n := node v.P w; Values n.ring n.count.val (V.values w) ∧
    (classOf n.ring = C.cls → ∀ i < n.count.val, worth C v A x w i n.slot.val = C.lane n.ring (V.values w) i)
  truly : ∀ L ∈ v.P.link, ∀ y ∈ v.link, DealsTruly v.P y.1 (v.views (L.after.val + 3)) y.2 V d
/-- The ties that j owns alone hold on the values. -/
def OwnTies (V : Mem) (j : ℕ) : Prop := ∀ i < v.P.ties.val.length, Direct v.P i C.whole → owners v.P i = 2 ^ j →
  ∀ w ∈ (sides v.P i).zipIdx, ∀ n < (node v.P w.1).count.val,
    worth C v A x w.1 n (node v.P w.1).slot.val = ownSum v.P V j i (tiedBefore v.P i w.2 + n)
/-- What j gives in lane n of a sum place before pads: its numbers, less its weighted point of μ. -/
def summand (V : Mem) (j : ℕ) (a : program.firm.Summed) (n : ℕ) : R := ownSum v.P V j a.tie.val n -
  C.weight v.P.terms (step v.P a.place.val).senders.val j 0 * point C (v.of x j).toSeen a.mu.val n
/-- j has dealt truly, its ties hold, and its messages at sum places are its values with its pads. -/
structure Tied (V : Mem) (j : ℕ) : Prop where
  deals : ∀ d ∈ dealers v.P, d.owner.val = j → Deals C v A x V d
  ties : OwnTies C v A x V j
  sums : C.whole = .F → ∀ a ∈ summed v.P, Sends (step v.P a.place.val) j → ∀ n < (step v.P a.place.val).count.val,
    Sent C (v.of x j) (o j) log a.place.val n (summand C v x V j a n)
end Ring

/-- In one ring. -/
def OwnersOn {R T : Type} [CommRing R] (D : ℕ → Dead R T) : Prop := ∀ (v : View R) len A x o log board setup, let C := D (deg v.P)
  Rules v.toSeen len → Shown v.toSeen → Tested C v → LinkLast v.P → Slotted v.P → Group C v A x o log setup →
  ∀ W, Walks C v A x o log board setup W → W.Ok C v → ∀ U answers V, Truly C v A x o board W U answers →
    (take C v W log board setup U answers).1 = .named V → ∀ j ∈ members A, V.testBit j → match W.wait with
      | .term _ => (W.ask.n[0]!, j) ∈ owned v.P ∧ ¬ RowTrue C v A x W.ask.n[0]! W.ask.n[1]!
      | .ties _ => ∀ M, ¬ Tied C v A x o log M j
      | _ => False
/-- **A step names a member of A only if a row that it owns is false on the values, or its dealing, its ties or its messages at sum places are.** KeySpared covers the step on a key. -/
def OwnersSpared : Prop := Words64 → OwnersOn deadK ∧ OwnersOn (fun _ => deadF) ∧ OwnersOn (fun _ => deadP) ∧ OwnersOn deadL
/-- **The rows of the link of a true dealer hold on the values.** -/
def DealerTrue : Prop := Words64 → ∀ (v : View K) len A x o log setup V d, let C := deadK (deg v.P)
  Rules v.toSeen len → Shown v.toSeen → Slotted v.P → Group C v A x o log setup → d ∈ dealers v.P → Deals C v A x V d →
  ∀ k, line v.P k ∈ Builder.dealerRows d → ∀ i < (line v.P k).count.val, RowTrue C v A x k i

/-! ## From the machines -/
/-- The states of Beside in a batch, where the table holds the points, known values and public vectors of the party after each step. Its
caller gives no wire of the link, and hands in H at sum places. -/
inductive Noted (aes : Cipher) (k : keys.Keys) (T : Table) (H : ℕ → Vec) : Member → Desk → Option Bytes → Prop
  | start c s q (held : Slice U8) P (coins : Array U8 64#usize) x out : FirmOk P → Manned P.terms c → q.body.val.length < 2 ^ 32 →
      Member.start aes k c s q (bytes held.val) P (bytes coins.val) = .ok (x, out) → Noted aes k T H x (Honest.blank x.rid 0) (some out)
  | send x D out y : Noted aes k T H x D none → x.send aes k = .ok (.ok out, y) → T.Covers x.me y.mem → Noted aes k T H y D (some out)
  | reply x D out m b replies D' a : Noted aes k T H x D (some out) → m[Honest.rank x]! = out → Honest.answer x.plan D m b = (.ok replies, D') →
      x.take aes k replies[Honest.rank x]! = .ok a → T.Covers x.me a.2.mem → Noted aes k T H a.2 D' none
  | settle x D : Noted aes k T H x D none → T.Covers x.me x.settle.2.mem → Noted aes k T H x.settle.2 D none
  | gift x D y : Noted aes k T H x D none → Gift x.toParty y → T.Covers x.me y.mem → (∀ p ∈ locks x.plan, y.mem.handed p = x.mem.handed p) →
      (∀ d ∈ dealers x.plan, ∀ w ∈ nats [d.left, d.right, d.claims, d.last], y.mem.points w = x.mem.points w) →
      (∀ p, (step x.plan p).kind = .Sum → (y.mem.handed p).There → y.mem.handed p = H p) → Noted aes k T H (x.on y) D none
  | given x D o i u : Noted aes k T H x D o → (shown x.plan i).given → Noted aes k T H x { D with publics := Function.update D.publics i u } o
/-- The members of A, on keys of one set-up, have stood beside the desk E up to a last tally that failed, and have opened the batch b. -/
structure Stand (aes : Cipher) (b : Seen) (A : ℕ) (d : ℕ → Dying) (E : Desk) (T : Table) (H : ℕ → ℕ → Vec) : Prop where
  plan : FirmOk b.P
  rules : OwnWires b.P ∧ OwnLate b.P ∧ LinesAt b.P ∧ LinkLast b.P ∧ Slotted b.P ∧ Sited b.P
  most : A &&& preparers b.P = A ∧ Most b.P.terms (preparers b.P) A
  keys : ∃ setup seed, OneSetup b.P.terms setup seed A fun j => (d j).k
  failed : E.passed = some false ∧ E.views.length = rounds b.P + 1
  outer : ∃ (O : Type) (J : firm.dispute.Outer O) (a : O), IsOuter J a b
  each : ∀ j ∈ members A, (d j).b = { b with x := (d j).x.mem } ∧ (d j).x.mem.publics = b.x.publics ∧ Either (d j).k ∧ Owed (d j) ∧
    (d j).Searched ∧ ∃ y, Noted aes (d j).k T (H j) y E none ∧ (d j).x = { y.openBatch.2 with asked := (d j).x.asked }
/-- The points of the members of A on wire w share V with degree f, in the slot of w or, in a last row, lane by lane. -/
def Fitted (T : Table) (P : Plan) (A w : ℕ) (V : Vec) : Prop :=
  if IsLast P w then ∀ s < P.terms.slots.val,
    Batch.OnCurve (pointE (deg P)) (slotE P.terms s) A P.terms.f.val (fun j => (T.points j w).ks.getD s 0) (V.ks.getD s 0)
  else Shared P (node P w).ring (node P w).count.val (node P w).slot.val A P.terms.f.val (T.points · w) V
/-- The points that callers give share values of their rings with degree f. -/
def GivenFit (T : Table) (P : Plan) (A : ℕ) : Prop := ∀ w ∈ givens P, w < P.own_wires.val → ∃ V, Fitted T P A w V
/-- **All wires are shared** if the given ones are, whatever the others send, and the values that a member knows are those of the points. -/
def WiresFit : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ b A d E T H, Stand aes b A d E T H → GivenFit T b.P A →
  ∀ w < b.P.nodes.val.length, ∃ V, Fitted T b.P A w V ∧ ((node b.P w).op ≠ .Given → ∀ j ∈ members A, Knows b.P w j → T.values w = V)
/-- In one ring. The callers read given wires truly, their own claims and ties hold on the values, and they hand in their summands. -/
def UnnamedOn {R S : Type} [CommRing R] (D : ℕ → Dead R S) (aes : Cipher) (b : Seen) (A : ℕ) (d : ℕ → Dying) (E : Desk) (T : Table)
    (H : ℕ → ℕ → Vec) : Prop := let C := D (deg b.P)
  ∀ i < (ringsOf b.P 0).length, (ringsOf b.P 0)[i]! = C.whole → ∀ carried : ℕ → ℕ → Option R,
    let v := viewIn C b i; let x (j : ℕ) := (d j).x.mem; let o (j : ℕ) := ownIn C aes (d j) (carried j) i
    let log (r j : ℕ) := (E.log.getD r []).getD j []
    (∀ j ∈ members A, ReadsHold C (v.of x j) (o j) ∧ OwnTies C v A x T.mem j ∧
      (∀ k, (k, j) ∈ owned b.P → IsClaim (line b.P k) → ∀ n < (line b.P k).count.val, RowTrue C v A x k n) ∧
      (C.whole = .F → ∀ a ∈ summed b.P, Sends (step b.P a.place.val) j → ∀ n < (step b.P a.place.val).count.val,
        C.lane .Residue (H j a.place.val) n = summand C v x T.mem j a n)) →
    ∀ board setup, (∀ j ∈ members A, (d j).x.setup = setup) → ∀ W, Walks C v A x o log board setup W → W.Ok C v →
      ∀ U answers V, Truly C v A x o board W U answers → (take C v W log board setup U answers).1 = .named V →
        Disjoint (members V) (members A)
/-- **The search names no member of A** in a step that is not on a key. -/
def Unnamed : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ b A d E T H, Stand aes b A d E T H → GivenFit T b.P A →
  UnnamedOn deadK aes b A d E T H ∧ UnnamedOn (fun _ => deadF) aes b A d E T H ∧ UnnamedOn (fun _ => deadP) aes b A d E T H ∧
    UnnamedOn deadL aes b A d E T H

end Refine.SeedEngineFirm.Dispute
