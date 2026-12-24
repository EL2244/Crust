import Graupel.Statement.Reductions.Thin
import Graupel.Turns.Whole.Statement.Layers.Outer
import Graupel.Turns.Whole.Statement.Layers.Watch
/-! # Graupel with tokens: the reduction to the game on single attempts

This is Graupel/Statement/Reductions/Thin for the forms with tokens. The layer toWide runs an adversary of the real game
on the game on single attempts. It checks the form of lists, hashes views, masks the openers, gives the approvals, cuts
the bodies, the locks and the shares of z to their moduli, and drops batches. It holds no share of the opening key and no
token of an honest party, and it uses no key of an honest pair. In form 3 it shares 0 in place of s1. -/
noncomputable section
namespace Graupel.Turns.Whole
open Classical Finset Function Common Common.Threshold
open Graupel.Proof Graupel.Proof.Two.Whole.Wide
open Crew (Session)
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)

variable (E) in
/-- Graupel's setting at threshold f + 1. -/
abbrev setup := Graupel.setup E (Z.f + 1) Z.N C
variable (E) in
/-- One committee, and no change to the table. -/
abbrev rosters := Graupel.rosters E (Z.f + 1) Z.N C
/-- A task in the terms of the game below. -/
def taskBelow (handle : Digest) (t : Task) : Tokens.Task := ⟨⟨0, t.signers, 0, handle, .inl t.extra⟩, t.extra, 0, 0, Z.exact⟩
/-- The input of the scheme's hash that an input below stands for. -/
def hashed : Tokens.HashIn (setup E Z C) → Hashed E
  | .task U => .inl (.task U.text.key ⟨U.set, U.nb⟩)
  | .sid tid L coin _ => .inl (.batch tid L coin)
  | .bind sid _ _ _ b => .inl (.blocks sid (((List.finRange 8).filterMap b).map fun v => F.hash (.inl (.block v))))
  | .ready d x => .inl (.bodies d x)
  | .request d I S μ => .inr (.request d I S μ)
  | .seeds d x => .inl (.openers d x)
  | .told d x => .inl (.values d x)
  | .cts l => .inl (.ciphertext (l.headD 0))
  | .half c => .inl (.half c)
  | .halves d h => .inl (.lock d h)
  | .weights w => .inr (.weights w)
/-- The hash of the game below is the scheme's hash on the matching input. -/
def links : Tokens.Links (setup E Z C) := ⟨fun x => F.hash (hashed F Z C x), coinPrefix, fun _ => []⟩
/-- The sum of a party's pads under keys with corrupt members. -/
def toward (p : Secrets) (A : Finset Party) : Up.Tokens.PadName → Up.Tokens.Pads := fun (m, view, a, h) =>
  let sum (m : Masked) : m.Pad := ∑ j ∈ A.erase p.id ∩ C,
    let v : m.Pad := F.prf (p.keys j) (.inl (.pad (min p.id j) (max p.id j) m ⟨view, a, h⟩)); if p.id < j then v else -v
  match m with
  | .w => (sum .w, 0) | .l => (0, sum .value, 0) | .lock => (0, 0, sum .lock, 0)
  | .z g => (0, 0, 0, Pi.single g (∑ j ∈ A.erase p.id ∩ C,
      let v : Response g := F.prf (p.keys j) (.inr (.pad (min p.id j) (max p.id j) g ⟨view, a, h⟩)); if p.id < j then v else -v))

/-! ## The parties' public work -/
/-- The requests of the game on single attempts. -/
abbrev Below := Tokens.Call caps (setup E Z C)
/-- Programs that make calls of a party's code and requests below. -/
abbrev Mixed := Prog ((Call E ⊕ Extra) ⊕ Below (E := E) Z C) (Two (Two Call.Ans Extra.Ans) Tokens.Call.Reply)
variable {Z C}
/-- A piece of the party's code. -/
def own {β : Type} (p : Code E β) : Mixed (E := E) Z C β := p.via fun x => call (Sum.inl x)
/-- One request below. -/
def wide (x : Below (E := E) Z C) : Mixed (E := E) Z C x.Reply := call (Sum.inr x)
/-- Runs f on each attempt that has an entry. -/
def along {β γ : Type} (L : ByAttempt β) (f : Attempt → β → Mixed (E := E) Z C (Option γ)) : Mixed (E := E) Z C (ByAttempt γ) :=
  each 56 fun a => (L a).elim (pure none) (f a)
/-- The step of Protocol for a party whose state holds 0 in place of the batch's string, the shares of nonces, the tokens
and the openers that are not yet sent. In form 3 its s1 is a share of 0. Each step on a share or on coins is a request
below, and so are the tests of openers, the coin, the pick of the challenge and the test of a token. -/
def thin (s : State E) (g : Numbers) (r : ℕ) (x : Input) : Mixed (E := E) Z C (Output × State E × Numbers) :=
  let p := s.secrets
  let refuse := pure (.refused, s, g)
  let stop := pure (.dropped, s.put r .idle, g)
  let abort (rid : Digest) := pure (.dropped, (s.put r .idle).store rid .dropped, g)
  match s.run r, x with
  | .idle, .start t =>
    if p.id ∈ t.signers ∧ p.T ≤ #t.signers ∧ (Z.approvers ∨ Z.T ≤ #t.signers) ∧ ∀ j ∈ t.signers, j.val < p.N then do
      let tid ← own (old (hash (.task p.handle t)))
      (·.elim (.refused, s, g) fun y => (.coinCommitment y.2, s.put r (.coinCommitted t 0 tid 0 y.2),
        { g with run := update g.run r y.1 })) <$> wide (.b1 p.id (taskBelow Z p.handle t) (toward F C p t.signers))
    else refuse
  | .coinCommitted t _ tid _ c, .coinCommitments L => if On (· ∈ t.signers) L ∧ L p.id = some c then
      (fun o => (.coinOpener (o.getD 0), s.put r (.coinOpened t 0 tid (o.getD 0) L), g)) <$> wide (.b2 (g.run r) L) else stop
  | .coinOpened t _ tid mine L, .coinOpeners o => if ¬ (On (· ∈ t.signers) o ∧ o p.id = some mine) then stop else
      wide (.b3 (g.run r) o) >>= fun
      | none => stop
      | some coin => do
        let α ← own (old (each (t.extra + 1) fun b =>
          oracle (.blockId coin (b.castLE t.extra.2)) >>= fun id => oracle (.streams id)))
        let blocks := List.ofFn fun b => E.eval p.table (α b)
        let rid ← own (old do hash (.blocks (← hash (.batch tid L coin)) (← blocks.mapM fun b => hash (.block b))))
        if (∀ b ∈ blocks, E.passes b) ∧ s.batch rid = none then do
          let _ ← wide (.bind (g.run r) 0 {a | t.Has a})
          let y ← along (fun a => blocks[a.val / 7]?) fun a b => Option.map (b, ·) <$> wide (.b4 (g.run r) a)
          pure (.commitments rid fun a => (y a).map fun v => (v.2.1, lowBits (drop #t.signers) v.2.2),
            (s.put r (.bound rid)).store rid (.committed t fun a => (y a).map fun v => (⟨0, v.1, 0, 0⟩, v.2.1)),
            { g with batch := update g.batch rid (g.run r) })
        else stop
  | .bound rid, .bodies x => match s.batch rid with
    | some (.committed t kept) =>
      if ∀ a, On (fun j => j ∈ t.signers ∧ t.Has a) (x a).2 ∧ lowBits (drop #t.signers) (x a).1 = (x a).1 ∧
          (kept a).elim ((x a).1 = 0) fun v => (x a).2 p.id = some v.2 then do
        let _ ← wide (.ready (g.batch rid) x); let view ← own (old (hash (.bodies rid x)))
        pure (.done, (s.put r .idle).store rid (.ready t view x fun a => (kept a).map (·.1)), g)
      else abort rid
    | _ => refuse
  | _, .approval S rid members msg => if Z.Approves p.id S members then own do
      let μ ← old (digest shake p.table.pk msg)
      (fun v => (.approvals v, s, g)) <$> among members fun j => approvalValue p rid S μ j j
    else refuse
  | .idle, .opening S rid I msg => match s.batch rid with
    | some (.ready t view x kept) => if Z.Opens S t.signers I kept then do
        let A := t.signers
        let μ ← own (old (digest shake p.table.pk msg)); let view' ← own (new (.hash (.request view I S μ)))
        let taken a := if a ∈ I then kept a else none
        let _ ← wide (.w1 (g.batch rid) I S msg)
        let o ← along taken fun a _ => wide (.opens (g.batch rid) a)
        let session : Session := ⟨view', p.id, rid, A, S, μ⟩
        let keys ← own (maskKeys p session); let others ← own (among (A.erase p.id) fun j => gateValue p view' j j)
        let masked ← own (each 56 fun a => (o a).elim (pure none) fun y =>
          (fun m => some (xor y m)) <$> new (.mask ⟨session, a, keys⟩))
        pure (.openers view' A masked others, (s.put r (.opened t rid view' μ x fun a => (taken a).map fun v =>
          { v with opener := (o a).getD 0 })).store rid (.ready t view x fun a => if a ∈ I then none else kept a), g)
      else refuse
    | _ => refuse
  | .opened t rid view _ _ kept, .openers o =>
      if ¬ s.Alive rid then refuse else if ¬ ∀ a, On (fun j => j ∈ t.signers ∧ (kept a).isSome) (o a) ∧
          ∀ v ∈ kept a, o a p.id = some v.opener then abort rid else do
        let c ← along kept fun a _ => some <$> wide (.steer (g.batch rid) a o)
        if ∃ a, c a = some none then abort rid else do
          let live a := do pure (← kept a, ← (c a).join.join)
          let view' ← own (old (hash (.openers view o)))
          (fun y => (.valueShares y, s.put r (.told t rid view' live), g)) <$> along live fun a _ => wide (.tell (g.batch rid) a)
  | .told t rid view live, .values v' =>
      if ¬ s.Alive rid then refuse else if ¬ On (fun a => (live a).isSome) v' then abort rid else do
        let view' ← own (old (hash (.values view v')))
        let y ← along live fun a _ => wide (.close (g.batch rid) a v')
        pure (.locks fun a => (y a).map fun v π => if π.val < lockLength #t.signers then topBits (v π) else 0,
          s.put r (.locked t rid view' fun a => (live a).map (·, 0)), g)
  | .locked t rid view live, .reply a x => if ¬ s.Alive rid then refuse else match live a with
      | none => refuse
      | some (k, _) => if x.length = places #t.signers then
          let s' := s.put r (.locked t rid view (update live a none)); let d := guard Z.exact #t.signers
          (fun z => (z.join.elim .failed fun z => .response d fun i => z d i +
            if Z.exact then ((scale k.2.2 (weight t.signers p.id • s.s1) i).val : ℕ) else 0, s', g)) <$>
            wide (.respond (g.batch rid) a fun i => x.getD i 0)
        else abort rid
  | _, _ => refuse

/-! ## The layer -/
variable (Z C)
/-- Programs that make requests below and call the layer's private oracles and random functions. -/
abbrev Lower := Prog (Below (E := E) Z C ⊕ Cell) (Two Tokens.Call.Reply Cell.Ans)
/-- Each oracle is an oracle of the game below, apart from that for masks and two that no party of this scheme calls. -/
def relay : (z : Oracle) → Lower (E := E) Z C z.Ans :=
  let top (z : Sign.Top) : Lower (E := E) Z C (z.Ans engine) := call (Sum.inl (Tokens.Call.ora (.inl z)))
  let lot (st : Up.Stem) (o : Opener) : Lower (E := E) Z C (Digest × Digest × Rounded) :=
    call (Sum.inl (Tokens.Call.ora (.inr (st, o))))
  fun
  | .inl (.H x) => top (.inl (.inl (.inl (.h x))))
  | .inl (.expandA ρ) => top (.inr (.a ρ))
  | .inl (.halvesSk seed) => top (.inr (.main seed))
  | .inl (.halvesOk seed) => top (.inr (.sub seed))
  | .inl (.coinCommit tid i o) => (fun y => (y.1, y.2.1)) <$> lot (.coin tid i) o
  | .inl (.coin tid L pieces) => top (.inl (.inr (.tau (coinPrefix tid L ++ pieces.flatMap List.ofFn))))
  | .inl (.blockId coin b) => top (.inl (.inr (.name coin b)))
  | .inl (.streams id) => top (.inl (.inr (.gen id)))
  | .inl (.wCommit rid a i o) => (fun y => (y.1, y.2.2)) <$> lot (.w rid a i) o
  | .inl (.lockMatrix rid a c tag) => top (.inl (.inl (.inr ⟨((rid, a), c), tag⟩)))
  | z => call (Sum.inr (Sum.inl z))
/-- The log of the real game, the states on which thin runs, and each party's numbers of runs and batches below. -/
structure Holding where (log : Log (scheme F Z)) (state : Party → State E) (numbers : Party → Numbers)
/-- The answers to the adversary's moves. A step meets the same tests on the log as in the real game and then runs thin. -/
def thinning : (x : Move (scheme F Z)) → Holding F Z → Lower (E := E) Z C (x.Reply × Holding F Z)
  | .oracle z, g => (·, g) <$> relay Z C z
  | .step i run x, g =>
    if ¬ g.log.Corrupt i ∧ (model F Z).allows g.log i run x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t) then
      let s := g.state i
      let hidden (c : PairCall) : Lower (E := E) Z C c.Ans := call (Sum.inr (Sum.inr c))
      (fun y => (some (y.1, []), ⟨g.log.add (.step i run x y.1 []), update g.state i y.2.1,
        update g.numbers i y.2.2⟩)) <$> (input Z s.secrets x).elim (pure (.refused, s, g.numbers i)) fun x =>
        (thin F s (g.numbers i) run x).via fun
          | .inl x => routed F C (relay Z C) hidden (approving F hidden) s.secrets x
          | .inr y => call (Sum.inl y)
    else pure (none, g)
  | .corrupt _, g => pure (none, g)
  | .ideal _ x, _ => x.elim
/-- **From the real game to single attempts.** The layer reads A and the uniform halves of the table by three oracle
calls, draws a key for each pair of parties and a sharing of 0 modulo q, and names the added errors 0. It gives the
adversary the table and the states of the corrupt parties, whose shares of the opening key come from below. It answers
each move by thinning. At the end it passes the message and the signature below if the signature has at most 55 hints. -/
def toWide : Layer (Given E) (Moves F Z) (Forgery types) (Two.Up.Given (setup E Z C))
    (Tokens.Call.Reply (C := caps) (S := setup E Z C)) Sign.Output where
  σ := Holding F Z
  Z := Cell
  V := Cell.Ans
  ν := Cell.dist
  first y := do
    let A ← relay Z C (.inl (.expandA y.1.rho)); let a ← relay Z C (.inl (.halvesSk y.1.seed))
    let a' ← relay Z C (.inl (.halvesOk y.1.seed))
    let table := Table.above ⟨y.1, A, a, a'⟩; let K ← sample (unif (Party × Party → Key))
    let b ← sample (unif (Fin Z.f → Vec 5 Fq))
    let _ ← call (Sum.inl (Tokens.Call.pass (.add 0)))
    let state (i : Party) : State E := ⟨⟨i, Z.f + 1, Z.N, table, F.hash (.inr (.key table.toPublished Z)), y.2 i,
      fun j => K (min i j, max i j)⟩, if Z.exact then ∑ k, ((i.val + 1 : ℕ) : Fq) ^ (k.val + 1) • b k else 0,
      fun _ => .idle, fun _ => none⟩
    pure ((table, fun i => if i ∈ C then some (state i) else none), ⟨⟨table, C.toList.map .corrupt⟩, state, fun _ => ⟨0, 0⟩⟩)
  host := thinning F Z C
  last f _ := pure (if Common.weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none)
end Graupel.Turns.Whole
