import Refine.SeedEngineFirm.Statement.HonestBatch
import Refine.SeedEngineFirm.Statement.HonestWhole
import Refine.SeedEngine.Statement.LinkRun
/-! # The link of an honest batch, and its tally

These claims read no code. All preparers of a batch follow the machine of a party, beside the coordinator, and their callers give each vector
as the table lists it. -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)

/-- The states of Together in a batch, where the table holds points, known values and public vectors after each step of a party. -/
inductive Course (aes : Cipher) (k : ℕ → keys.Keys) (T : Table) (P : Plan) : (ℕ → Member) → Desk → Option (ℕ → Bytes) → Prop
  | start (c s : ℕ → _) q (held : Slice U8) (coins : ℕ → Array U8 64#usize) x m : FirmOk P → q.body.val.length < 2 ^ 32 →
      (∀ j ∈ members (preparers P), IsCrew (k j) (bytes q.kid.val) (preparers P) (c j) ∧
        Member.start aes (k j) (c j) (s j) q (bytes held.val) P (bytes (coins j).val) = .ok (x j, m j)) →
      Course aes k T P x (blank (firmName q (bytes held.val)) 0) (some m)
  | send x D m y : Course aes k T P x D none →
      (∀ j ∈ members (preparers P), (x j).send aes (k j) = .ok (.ok (m j), y j) ∧ T.Covers j (y j).mem) → Course aes k T P y D (some m)
  | reply x D m b replies D' y : Course aes k T P x D (some m) → answer P D ((listed (preparers P)).map m) b = (.ok replies, D') →
      (∀ j ∈ members (preparers P), (x j).take aes (k j) replies[rank (x j)]! = .ok (.ok (), y j) ∧ T.Covers j (y j).mem) →
      Course aes k T P y D' none
  | alone x D j y : Course aes k T P x D none → j ∈ members (preparers P) → Alone (x j) y → T.Covers j y.mem →
      Course aes k T P (Function.update x j y) D none
  | given x D o i v : Course aes k T P x D o → (shown P i).given → Course aes k T P x { D with publics := Function.update D.publics i v } o

/-- Wire w is the last row of a dealer, whose lane s stands in slot s. -/
def IsLast (P : Plan) (w : ℕ) : Prop := ∃ d ∈ dealers P, w = d.last.val
/-- Rules on the link, on slots and on senders that FirmOk does not list. -/
structure Slotted (P : Plan) : Prop where
  link : RowsApart P ∧ Entered P ∧ ∀ d ∈ dealers P, (∀ u ∈ d.sums.val, u.quotients.val ∉ numberWires P d) ∧
    ∀ w ∈ nuWires d ++ [listWire P d, d.left.val, d.right.val, d.claims.val], (node P w).slot.val = 0
  given : ∀ w ∈ givens P, w < P.own_wires.val ∨ ∃ d ∈ dealers P, w ∈ [d.left.val, d.right.val, d.claims.val, d.last.val]
  sums : ∀ x ∈ P.nodes.val, (∀ a ∈ operands x.op, (node P a).slot = x.slot) ∧ ∀ U, x.op = .OfSet U → (members U.val).card ≤ P.terms.f.val
  masks : ∀ s ∈ P.steps.val, (∀ a ∈ s.mask, ∀ o ∈ s.out, (node P o.val).slot = (node P a.val).slot) ∧
    ∀ a ∈ s.also.val, (node P a.2.val).slot = (node P a.1.val).slot
  places : ∀ s ∈ P.steps.val, ∀ f ∈ s.form, (∀ w ∈ nats s.mask.toList ++ reads f ++ dotWires s, (node P w).slot = s.slot ∧ ¬ IsLast P w) ∧
    (if s.dot.isSome ∨ f.products.val ≠ [] then 2 else 1) * P.terms.f.val ≤ decoded P s
  lines : ∀ L ∈ P.lines.val, match L.slot with
    | some s => ∀ w ∈ rowWires { L with parts := .new _ }, (node P w).slot = s ∧ ¬ IsLast P w
    | none => ∀ a ∈ L.form.linear, IsLast P a.val
  levels : ∀ c ∈ tallies P, ∀ t ∈ c.tests.val, t.blocks.val ≠ [] → P.parties.folds
/-- A batch on keys of one set-up has come to these states. -/
structure Goes (aes : Cipher) (k : ℕ → keys.Keys) (T : Table) (P : Plan) (x : ℕ → Member) (D : Desk) (o : Option (ℕ → Bytes)) : Prop where
  keys : (∃ setup seed, OneSetup P.terms setup seed (preparers P) k) ∧ ∀ j ∈ members (preparers P), Either (k j)
  rules : Slotted P
  course : Course aes k T P x D o

/-! ## Wires -/
/-- The points of wire w share v with degree f, in the slot of w or, in a last row, lane by lane. -/
def Carries (T : Table) (P : Plan) (w : ℕ) (v : Vec) : Prop :=
  if IsLast P w then Values .K P.terms.slots.val v ∧ ∀ s < P.terms.slots.val,
    Batch.OnCurve (pointE (deg P)) (slotE P.terms s) (preparers P) P.terms.f.val (fun j => (T.points j w).ks.getD s 0) (v.ks.getD s 0)
  else Shared P (node P w).ring (node P w).count.val (node P w).slot.val (preparers P) P.terms.f.val (T.points · w) v
/-- The table lists the value of each wire whose points share one. -/
def Valued (T : Table) (P : Plan) : Prop := ∀ w < P.nodes.val.length, ∀ v, Carries T P w v → T.values w = v
/-- The wires that callers give are shared. -/
def GivenOn (T : Table) (P : Plan) : Prop := ∀ w ∈ givens P, w < P.own_wires.val → SharedIn T P (node P w).slot.val w
/-- All wires are shared, but for those drawn from streams other than sources and masks. -/
def Wired (T : Table) (P : Plan) : Prop := ∀ w < P.nodes.val.length,
  (∀ G a, (node P w).op = .Drawn G a → DrawnFrom P w .Source ∨ DrawnFrom P w .Mask) → Carries T P w (T.values w)
/-- **All wires are shared** when the reveal is sent, if those of the callers are. -/
def WiresShared : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ P k T x D m, Goes aes k T P x D (some m) →
  (∀ j ∈ members (preparers P), (x j).done + 1 = rounds P) → Valued T P → GivenOn T P → Wired T P

/-! ## The link -/
/-- Each tie holds on v: the numbers that the bits of its owners give, times their factors, add up to its side. A tie on a sum place may have
several owners. -/
def TiesTrue (P : Plan) (v : Mem) : Prop := ∀ i < P.ties.val.length, ∀ n < tied P i, let m := modOf P i
  (((dealers P).flatMap (nats ·.numbers.val)).map fun l => match (numbersAt P l).factors with
    | .Direct t a => if t.val = i then a.val * numberAt P v l n else 0
    | _ => 0).sum ≡ ((sides P i).flatMap fun w => residues m (v.points w)).getD n 0 [MOD modValue m]
/-- **The rows of the link hold, and the gap is zero if the ties hold,** modulo q and modulo p, after the round of the weights, if all wires are shared. Here u lists
some lines of dealers in the test t. -/
def LinkHolds : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ P k T x D o, Goes aes k T P x D o →
  (∀ j ∈ members (preparers P), P.weighed.val < (x j).done) → Wired T P →
  ∀ c < (tallies P).length, ∀ i < (ringsOf P c).length, let t := testAt P c i
    (∀ u : Test, (∀ n ∈ Slots.order u, n ∈ Slots.order t ∧ ∃ d ∈ dealers P, OfDealer d (line P n)) →
      InRing P t fun C _ _ => RowsHold C P u T.mem) ∧
    (TiesTrue P T.mem → InRing P t fun C pt slot => GapOn C pt slot P t fun j => Member.gap { x j with mem := pointsOf T j } c i)

/-! ## The tally -/
/-- The lines that repeat no place and belong to no dealer hold on the table. These are the own claims of the callers. -/
def ClaimsTrue (T : Table) (P : Plan) : Prop := ∀ c ∈ tallies P, ∀ t ∈ c.tests.val, ∀ u : Test,
  (∀ n ∈ Slots.order u, n ∈ Slots.order t ∧ (∀ s ∈ P.steps.val, ¬ Repeats (line P n) s) ∧ ∀ d ∈ dealers P, ¬ OfDealer d (line P n)) →
  InRing P t fun C _ _ => RowsHold C P u T.mem
/-- **An honest batch passes its tally.** Let all preparers send the reveal, let the given wires be shared, and let own claims and ties hold.
Then the coordinator answers with a pass, and each party reads the pass and takes the reply wherever take does not halt. -/
def BatchPasses : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ P k T x D m, let U := preparers P
  Goes aes k T P x D (some m) → Sited P → (∀ j ∈ members U, (x j).done + 1 = rounds P) → Valued T P → GivenOn T P → ClaimsTrue T P →
  TiesTrue P T.mem → ∃ replies D', coordinateFirm P D ((listed U).map m) = (.ok replies, D') ∧ D'.passed = some true ∧
    ∀ j ∈ members U, ∀ a, (x j).take aes (k j) replies[rank (x j)]! = .ok a → a.1 = .ok () ∧ a.2.passed[0]? = some true

end Refine.SeedEngineFirm.Honest
