import Graupel.Statement.Reductions.Imitate
import Graupel.Statement.Reductions.Instance
import Graupel.Statement.Reductions.Outer
open Graupel.Proof
/-! # Graupel: the reduction to the game on single attempts

The lattice reductions and the key-only forger start from a game in which an honest party answers one request for each
step of each attempt, pads between honest parties come from random functions, and coins are fresh. The layer toWide
runs an adversary of the real game on that game. It checks the form of lists, hashes views, masks the openers of step
W1 and drops batches, with one run of the evaluator for each party and block. It leaves the tests of openers, the coin
and the pick of the challenge to the layer control. It holds no share of an honest party and uses no key of an honest
pair. -/
noncomputable section
namespace Graupel
open Classical Finset Function Common Common.Threshold
open Common (Layer)
open Graupel.Proof.Two.Whole
variable {E : Evaluator}

/-! ## The scheme's data in the terms of the game below -/
/-- The scheme's computation in the clear, its rows and the distributions of the simulator of the rejection test, at the
real parameters. -/
abbrev engine := Two.Actual.engine Rejection.lowBand Rejection.bandDamping
/-- At most 2 ^ 64 blocks and 2 ^ 60 attempts, and the grid 2 ^ (-400) for the fine draws of the lower layers. The caps
are constants, so the fixed terms of the bounds are those at the caps, also for an adversary that asks for less. -/
def caps : Sign.Caps := ⟨2 ^ 64, 2 ^ 60, 400⟩
/-- The table in the type of the games below. -/
def Table.below (T : Table) : Up.Table engine :=
  ⟨⟨T.ρ, T.t, T.seed, T.bodiesSk, T.bodiesOk⟩, T.A, T.halvesSk, T.halvesOk⟩
/-- A table of the games below in the type of Setup. -/
def Table.above (T : Up.Table engine) : Table := ⟨⟨T.rho, T.T, T.seed, T.main, T.sub⟩, T.A, T.a, T.a'⟩
/-- The centre that `Evaluator.host` gives the sampler, divided by m, is x / Q modulo 1. -/
theorem aims (_k m : ℕ) (hm : m ≠ 0) (x : ZQ) (j : ℤ) : EqModOne x ((m * (x.val / Q + j) : ℝ) / m) := by
  unfold EqModOne
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast hm : (m : ℝ) ≠ 0), ZMod.toAddCircle_apply, AddCircle.coe_add]
  have : ((j : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff _).2 ⟨j, by simp⟩
  rw [this, add_zero]
variable (E) in
/-- The evaluator in the form that the games below take. `cut` gives a real centre c and the integer `scaled`, which lies
within 2 of 2 ^ k c for a sampler on the grid 2 ^ (-k). The choice picks the integer j of `scaled_near`, which
rounding finds when 2 ^ k m exceeds 4. No layer evaluates `cut`, and only the games of the proof do. -/
def Evaluator.host : Two.Actual.Host engine where
  Block := E.Block
  eval T := E.eval (.above T)
  passes := E.passes
  xs := E.ctNonce
  ctL T := E.ctValue (.above T)
  ctB T := E.ctReject (.above T)
  cut d m x := let h := E.scaled_near (NoiseDraw.bits d) m x
    ⟨(m * (x.val / Q + h.choose), E.scaled (NoiseDraw.bits d) m x), h.choose_spec⟩
  aims d k x := aims (NoiseDraw.bits d) _ (by cases k <;> decide) x _
  ownL j T := E.valueAt j (.above T)
  ownB j T := E.rejectAt j (.above T)
  mul j T := E.switch j (.above T)
variable (F : Primitives E) (T N : ℕ) (C : Finset Party)
variable (E) in
/-- The setting of the games below: the evaluator, the threshold T, the N parties and the corrupt set C. -/
abbrev setup := Two.Actual.setup E.host T N C
variable (E) in
/-- One committee, and no change to the table. -/
def rosters : Two.Up.Held.Rosters (setup E T N C) :=
  ⟨fun _ => T, fun _ => N, fun _ => C, N, Two.Actual.zeroRow, (· = 0)⟩
/-- A task in the terms of the game below: committee 0 and record 0, with the handle of the sharing as the key. -/
def Task.below (handle : Digest) (t : Task) : Wide.Task := ⟨⟨0, t.signers, 0, handle, .inl t.extra⟩, t.extra, 0, 0⟩
/-- A prefix of fixed length that determines the task's digest and the list of commitments. -/
def coinPrefix (tid : Digest) (L : ByParty Digest) : Bytes :=
  List.ofFn tid ++ (List.finRange 128).flatMap fun j => (L j).elim (0 :: List.ofFn (0 : Digest)) fun c => 1 :: List.ofFn c
/-- The hash of the game below is the scheme's hash on the matching input, so each digest below equals the one that the
party computes. -/
def links : Wide.Links (setup E T N C) where
  hash
    | .task U => F.hash (.task U.text.key ⟨U.set, U.nb⟩)
    | .sid tid L coin _ => F.hash (.batch tid L coin)
    | .bind sid _ _ _ b => F.hash (.blocks sid (((List.finRange 8).filterMap b).map fun v => F.hash (.block v)))
    | .ready d x => F.hash (.bodies d x)
    | .request d I μ => F.hash (.request d I μ)
    | .seeds d x => F.hash (.openers d x)
    | .told d x => F.hash (.values d x)
    | .cts l => F.hash (.ciphertext (l.headD 0))
    | .half c => F.hash (.half c)
    | .halves d h => F.hash (.lock d h)
  head := coinPrefix
  part _ := []
/-- The sum of a party's pads under keys with corrupt signers. -/
def toward (p : Secrets) (S : Finset Party) : Up.PadName → Up.Pads := fun (m, view, a, h) =>
  let sum (m : Masked) : m.Pad := ∑ j ∈ S.erase p.id ∩ C,
    let v := F.prf (p.keys j) (.pad (min p.id j) (max p.id j) m ⟨view, a, h⟩); if p.id < j then v else -v
  match m with
  | .w => (sum .w, 0) | .l => (0, sum .value, 0) | .lock => (0, 0, sum .lock, 0) | .z => (0, 0, 0, sum .response)

/-! ## The parties' public work -/
/-- The requests of the game on single attempts. -/
abbrev Below := Wide.Call caps (setup E T N C)
/-- Programs that make calls of a party's code and requests below. -/
abbrev Mixed := Prog (Call E ⊕ Below (E := E) T N C) (Two Call.Ans Wide.Call.Reply)
variable {T N C}
/-- A piece of the party's code. -/
def own {β : Type} (p : Code E β) : Mixed (E := E) T N C β := p.via fun x => call (Sum.inl x)
/-- One request below. -/
def wide (x : Below (E := E) T N C) : Mixed (E := E) T N C x.Reply := call (Sum.inr x)
/-- Runs f on each attempt that has an entry. -/
def along {β γ : Type} (L : ByAttempt β) (f : Attempt → β → Mixed (E := E) T N C (Option γ)) : Mixed (E := E) T N C (ByAttempt γ) :=
  each 56 fun a => (L a).elim (pure none) (f a)
/-- The number below of each run that started a batch, and of each batch. -/
structure Numbers where (run : ℕ → ℕ) (batch : Digest → ℕ)
/-- The step of Protocol for a party whose state holds 0 in place of the batch's string, the shares of nonces and the
openers that are not yet sent. Each step on the share or on coins is a request below, and so are the tests of openers,
the coin and the pick of the challenge. The gate of step W1 runs here. If b1 is refused below, as at a collision of two
task digests, the step is refused. -/
def thin (s : State E) (g : Numbers) (r : ℕ) (x : Input) : Mixed (E := E) T N C (Output × State E × Numbers) :=
  let p := s.secrets
  let refuse := pure (.refused, s, g)
  let stop := pure (.dropped, s.put r .idle, g)
  let drop (rid : Digest) := pure (.dropped, (s.put r .idle).store rid .dropped, g)
  match s.run r, x with
  | .idle, .start t => if p.id ∈ t.signers ∧ p.T ≤ #t.signers ∧ ∀ j ∈ t.signers, j.val < p.N then do
      let tid ← own (hash (.task p.handle t))
      (·.elim (.refused, s, g) fun y => (.coinCommitment y.2, s.put r (.coinCommitted t 0 tid 0 y.2),
        { g with run := update g.run r y.1 })) <$> wide (.b1 p.id (t.below p.handle) (toward F C p t.signers))
    else refuse
  | .coinCommitted t _ tid _ c, .coinCommitments L => if On (· ∈ t.signers) L ∧ L p.id = some c then
      (fun o => (.coinOpener (o.getD 0), s.put r (.coinOpened t 0 tid (o.getD 0) L), g)) <$> wide (.b2 (g.run r) L) else stop
  | .coinOpened t _ tid mine L, .coinOpeners o => if ¬ (On (· ∈ t.signers) o ∧ o p.id = some mine) then stop else
      wide (.b3 (g.run r) o) >>= fun
      | none => stop
      | some coin => do
        let α ← own (each (t.extra + 1) fun b => oracle (.blockId coin (b.castLE t.extra.2)) >>= fun id => oracle (.streams id))
        let blocks := List.ofFn fun b => E.eval p.table (α b)
        let rid ← own do hash (.blocks (← hash (.batch tid L coin)) (← blocks.mapM fun b => hash (.block b)))
        if (∀ b ∈ blocks, E.passes b) ∧ s.batch rid = none then do
          let _ ← wide (.bind (g.run r) 0 {a | t.Has a})
          let y ← along (fun a => blocks[a.val / 7]?) fun a b => Option.map (b, ·) <$> wide (.b4 (g.run r) a)
          pure (.commitments rid fun a => (y a).map (·.2), (s.put r (.bound rid)).store rid
            (.committed t fun a => (y a).map fun v => (⟨0, v.1, 0, 0⟩, v.2.1)), { g with batch := update g.batch rid (g.run r) })
        else stop
  | .bound rid, .bodies x => match s.batch rid with
    | some (.committed t kept) =>
      if ∀ a, On (fun j => j ∈ t.signers ∧ t.Has a) (x a).2 ∧ (kept a).elim ((x a).1 = 0) fun v => (x a).2 p.id = some v.2 then do
        let _ ← wide (.ready (g.batch rid) x); let view ← own (hash (.bodies rid x))
        pure (.done, (s.put r .idle).store rid (.ready t view x fun a => (kept a).map (·.1)), g)
      else drop rid
    | _ => refuse
  | .idle, .sign signers rid I msg => match s.batch rid with
    | some (.ready t view x kept) => if signers = t.signers ∧ I.Nonempty ∧ ∀ a ∈ I, (kept a).isSome then do
        let μ ← own (digest shake p.table.pk msg); let view' ← own (hash (.request view I μ))
        let taken a := if a ∈ I then kept a else none
        let _ ← wide (.w1 (g.batch rid) I msg)
        let o ← along taken fun a _ => wide (.opens (g.batch rid) a)
        let y ← own (gated p t.signers view' o)
        pure (.openers view' y.1 y.2, (s.put r (.opened t rid view' μ x fun a => (taken a).map fun v =>
          { v with opener := (o a).getD 0 })).store rid
          (.ready t view x fun a => if a ∈ I then none else kept a), g)
      else refuse
    | _ => refuse
  | .opened t rid view _ _ kept, .openers o =>
      if ¬ s.Alive rid then refuse else if ¬ ∀ a, On (fun j => j ∈ t.signers ∧ (kept a).isSome) (o a) ∧
          ∀ v ∈ kept a, o a p.id = some v.opener then drop rid else do
        let c ← along kept fun a _ => some <$> wide (.steer (g.batch rid) a o)
        if ∃ a, c a = some none then drop rid else do
          let live a := do pure (← kept a, ← (c a).join.join)
          let view' ← own (hash (.openers view o))
          (fun y => (.valueShares y, s.put r (.told t rid view' live), g)) <$> along live fun a _ => wide (.tell (g.batch rid) a)
  | .told t rid _ live, .values v' =>
      if ¬ s.Alive rid then refuse else if ¬ On (fun a => (live a).isSome) v' then drop rid else
        (fun y => (.responseShares fun a => (y a).map fun v =>
          (fun π => if π.val < lockPlaces #t.signers then v.1 π else 0, v.2), s.put r .idle, g)) <$>
          along live fun a _ => wide (.close (g.batch rid) a v')
  | _, _ => refuse

/-! ## The layer -/
variable (T N C)
/-- Programs that make requests below and call the layer's private oracles and random functions. -/
abbrev Lower := Prog (Below (E := E) T N C ⊕ Cell) (Two Wide.Call.Reply Cell.Ans)
/-- Each oracle is an oracle of the game below, apart from the gate's, which the layer keeps as its own. -/
def relay : (z : Oracle) → Lower (E := E) T N C z.Ans :=
  let top (z : Sign.Top) : Lower (E := E) T N C (z.Ans engine) := call (Sum.inl (Wide.Call.ora (.inl z)))
  let lot (st : Up.Stem) (o : Opener) : Lower (E := E) T N C (Digest × Digest × Rounded) :=
    call (Sum.inl (Wide.Call.ora (.inr (st, o))))
  fun
  | .H x => top (.inl (.inl (.inl (.h x))))
  | .expandA ρ => top (.inr (.a ρ))
  | .halvesSk seed => top (.inr (.main seed))
  | .halvesOk seed => top (.inr (.sub seed))
  | .coinCommit tid i o => (fun y => (y.1, y.2.1)) <$> lot (.coin tid i) o
  | .coin tid L pieces => top (.inl (.inr (.tau (coinPrefix tid L ++ pieces.flatMap List.ofFn))))
  | .blockId coin b => top (.inl (.inr (.name coin b)))
  | .streams id => top (.inl (.inr (.gen id)))
  | .wCommit rid a i o => (fun y => (y.1, y.2.2)) <$> lot (.w rid a i) o
  | .gate view i κ a => call (Sum.inr (Sum.inl (Oracle.gate view i κ a)))
  | .lockMatrix rid a c tag => top (.inl (.inl (.inr ⟨((rid, a), c), tag⟩)))
  | .zMask rid a i uk => top (.inl (.inl (.inl (.hide (rid, a) i uk))))
/-- The log of the real game, the states on which thin runs, and each party's numbers of runs and batches below. -/
structure Holding where (log : Log (scheme F T N)) (state : Party → State E) (numbers : Party → Numbers)
/-- The answers to the adversary's moves. A step meets the same tests on the log as in the real game and then runs `thin`.
Its oracle calls go through `relay`, and a PRF value comes from the key if the other party is corrupt, and else from a
private random function. -/
def thinning : (x : Move (scheme F T N)) → Holding F T N → Lower (E := E) T N C (x.Reply × Holding F T N)
  | .oracle z, g => (·, g) <$> relay T N C z
  | .step i run x, g =>
    if ¬ g.log.Corrupt i ∧ (model F T N).allows g.log i run x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t) then
      let s := g.state i
      (fun y => (some (y.1, notes y.1), ⟨g.log.add (.step i run x y.1 (notes y.1)), update g.state i y.2.1,
        update g.numbers i y.2.2⟩)) <$> (input s.secrets x).elim (pure (.refused, s, g.numbers i)) fun x =>
        (thin F s (g.numbers i) run x).via fun
          | .inl (.oracle z) => relay T N C z
          | .inl (.hash x) => pure (F.hash x)
          | .inl (.prf j x) => keyed F C (fun c => call (Sum.inr (Sum.inr c))) s.secrets j x
          | .inr y => call (Sum.inl y)
    else pure (none, g)
  | .corrupt _, g => pure (none, g)
  | .ideal _ x, _ => x.elim
/-- **From the real game to single attempts.** The layer reads A and the uniform halves of the table by three oracle
calls, draws a key for each pair of parties, and names the added errors 0. It gives the adversary the table and the
states of the corrupt parties, whose shares come from below. It then answers each move by `thinning`, and so runs the
evaluator once for each party and block. `control` evaluates the same blocks, and an implementation shares the result.
The layer's private oracles serve the gate of step W1 alone. At the end it passes the message and the signature below
if the signature has at most 55 hints. -/
def toWide : Layer (Given E) (Moves F T N) (Forgery types) (Two.Up.Given (setup E T N C))
    (Wide.Call.Reply (C := caps) (S := setup E T N C)) Sign.Output where
  σ := Holding F T N
  Z := Cell
  V := Cell.Ans
  ν := Cell.dist
  first y := do
    let A ← relay T N C (.expandA y.1.rho); let a ← relay T N C (.halvesSk y.1.seed); let a' ← relay T N C (.halvesOk y.1.seed)
    let table := Table.above ⟨y.1, A, a, a'⟩; let K ← sample (unif (Party × Party → Key))
    let _ ← call (Sum.inl (Wide.Call.pass (.add 0)))
    let state (i : Party) : State E := ⟨⟨i, T, N, table, F.hash (.sharing table.toPublished T N), y.2 i,
      fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩
    pure ((table, fun i => if i ∈ C then some (state i) else none), ⟨⟨table, C.toList.map .corrupt⟩, state, fun _ => ⟨0, 0⟩⟩)
  host := thinning F T N C
  last f _ := pure (if weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none)
/-- The game on single attempts, with no list of resharing. Used in the proof alone. -/
abbrev wideGame := Wide.game (rosters E T N C) (links F T N C) caps 0 (fun a _ _ => a) Up.Held.forging
end Graupel
