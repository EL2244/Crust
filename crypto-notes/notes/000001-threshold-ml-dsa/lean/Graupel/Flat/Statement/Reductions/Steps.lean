import Graupel.Flat.Statement.Reductions.Outer
import Graupel.Flat.Statement.Reductions.Sums
import Graupel.Statement.Reductions.Commitments
/-! # Flat Graupel's reductions: the parties' steps with no secret

toSteps runs the state machine of the protocol for each honest party, and sends each act below as one request (Op).
toSums answers these requests with no share, from sums over the honest signers. -/
noncomputable section
namespace Graupel.Flat
open Classical Finset Function Common Common.Threshold
open Graupel.Proof
variable {E : Evaluator}

/-- The acts of party j as requests. n numbers the party's commitment to the coin. -/
inductive Op (E : Evaluator)
  | ora (z : Oracle) | hash (x : HashInput E)
  | coin (n : ℕ) (j : Party) (t : Task) (tid : Digest)
  | reveal (n : ℕ) (j : Party) (t : Task) (tid : Digest) (L : ByParty Digest)
  | test (tid : Digest) (j : Party) (c : Digest) (o : Opener)
  | fix (n : ℕ) (j : Party) (t : Task) (L : ByParty Digest) (x : Place E)
  | opens (j : Party) (x : Place E) (c : Context) (msg : Bytes) (W : Rounded)
  | tell (j : Party) (x : Place E) (c : Context) (r : Report) (o : Pick)
  | close (j : Party) (x : Place E) (m : Mark)
/-- A padded value comes before the pads toward corrupt signers, and the share of w before its rounding. -/
abbrev Op.Reply : Op E → Type
  | ora z => z.Ans | hash _ => Digest | coin .. | test .. => Option Digest | reveal .. => Option Opener
  | fix .. => Vec 6 Fq | opens .. => KeyShare | tell .. => ValueShare | close .. => LockShare × ResponseShare
def Op.isOra : Op E → Bool | ora _ => true | _ => false
variable (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-! ## From the game to requests -/
/-- The sum of a party's pads under keys with corrupt signers. -/
def toward (p : Secrets) (S : Finset Party) (m : Masked) (x : Context) : m.Pad := ∑ j ∈ S.erase p.id ∩ C,
  let v := F.prf (p.keys j) (.pad (min p.id j) (max p.id j) m x); if p.id < j then v else -v
/-- One request below. -/
def op (x : Op E) : Prog (Op E ⊕ Empty) (Two Op.Reply Nothing) x.Reply := call (Sum.inl x)
/-- The acts of the party p in a run with the number n. The state keeps 0 for an opener that is not yet sent and for the
share of the nonce. -/
def Acts.asked (p : Secrets) (n : ℕ) : Acts (Two (Op.Reply (E := E)) Nothing) E where
  oracle z := op (.ora (.inl z))
  hash x := op (.hash x)
  commit t _ tid := (0, ·.getD 0) <$> op (.coin n p.id t tid)
  reveal t tid L _ := (·.getD 0) <$> op (.reveal n p.id t tid L)
  test tid j c o := op (.test tid j c o)
  body t L x := (fun u => (0, round14 (u + toward F C p x.signers .w x.first))) <$> op (.fix n p.id t L x)
  key x c msg W := (· + toward F C p x.signers .key c) <$> op (.opens p.id x c msg W)
  value x c r o := (· + toward F C p x.signers .value c) <$> op (.tell p.id x c r o)
  response x _ m := (fun u => (fun π => if π.val < lockLength #x.signers then (u.1 + toward F C p x.signers .lock m.lock) π
    else 0, u.2 + toward F C p x.signers .response m.response)) <$> op (.close p.id x m)
/-- The layer gets the table and z from below, draws the keys of all pairs, and gives each party z as its share, which is
the true share of a corrupt party. A run that starts a batch takes the count of blocks started so far as its number.
The layer runs the evaluator once for each party and block. At the end it passes the message and the signature below if
the signature has at most 55 hints. -/
def toSteps : Layer (Given E) (Moves F T N) (Forgery types) (Table × (Party → RQ)) (Op.Reply (E := E)) Signer.Output where
  σ := Board F T N × (Party → ℕ → ℕ)
  Z := Empty
  V := Nothing
  ν e := e.elim
  first y := (fun K => let b := begin F T N C y.1 (dealt F T N y.1 y.2 K); (b.1, b.2, 0)) <$> sample (unif _)
  host := hosting F T N (fun z => op (.ora z)) fun w run s x g =>
    let i := s.secrets.id; let n := if x matches .start _ then blocks F T N .own w else g i run
    (·, update g i (update (g i) run n)) <$> step (.asked F C s.secrets n) s run x
  last f _ := pure (if weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none)

/-! ## From requests to sums -/
/-- The setting of the commitments to the coin: a context is a task's digest with a party, and a stream is a piece. -/
abbrev seals : Commit.Setup :=
  { Stem := Digest × Party, Kind := Unit, O := Top, Stream := Digest, VO := Top.Ans, νO := Top.dist, kind _ := (), runs := 2 ^ 64 }
def handle (n : ℕ) : Option (Commit.Handle seals) := if h : n < 2 ^ 64 then some ((), ⟨n, h⟩) else none
/-- The commitments, the openings of pieces, the number below of each batch's first block, the count of blocks, and the
string and the value of each party on each input of a pad. -/
structure Late where
  (lots : Commit.State seals) (shown : List (Task × ByParty Digest × Party)) (base : Task → ByParty Digest → ℕ) (made : ℕ)
  (sent : (m : Masked) → Context → Party → Option (Seed × m.Pad))
/-- Programs that ask for sums and call the two private oracles for commitments. -/
abbrev Lower := Prog (Sums.Call ⊕ Commit.Own seals) (Two Sums.Call.Reply (Commit.Own.Ans seals))
def summed (x : Sums.Call) : Lower x.Reply := call (Sum.inl x)
def cell (c : Commit.Cell seals) : Lower (Commit.Value seals) := (Commit.factored _ c).via fun z => call (Sum.inr z)
namespace Late
variable (s : Late)
/-- The piece under the commitment c, read with no opener: the programmed piece if an honest party opened c, and else the
private oracle at the context and c. -/
def look (st : Digest × Party) (c : Digest) : Lower Digest :=
  if h : ∃ y h, s.lots.stage h = .opened st (c, y) then pure h.choose else call (Sum.inr (Sum.inr (st, c)))
/-- The piece to which party j opens. It is uniform unless j is the last honest signer to open on this task and list. The
last one reads the other pieces from the listed commitments, and takes its own from a request for a new batch. -/
def piece (j : Party) (t : Task) (tid : Digest) (L : ByParty Digest) : Lower (Digest × Late) :=
  let s' := { s with shown := (t, L, j) :: s.shown }
  if ∀ k ∈ (t.signers \ C).erase j, (t, L, k) ∈ s.shown then do
    let y ← each 128 fun k => if k ∈ t.signers.erase j then s.look (tid, k) ((L k).getD 0) else pure 0
    let u ← summed (.more ⟨tid, L, (t.signers.sort.filter (· < j)).map y, (t.signers.sort.filter (j < ·)).map y, t.extra⟩)
    pure (u.getD 0, { s' with base := update s.base t (update (s.base t) L s.made), made := s.made + t.extra + 1 })
  else (·, s') <$> sample (unif _)
variable (j : Party) (x : Place E) (m : Masked) (c : Context)
/-- Each other honest signer has sent on the input. -/
def Last : Prop := ∀ k ∈ (x.signers \ C).erase j, (s.sent m c k).isSome
/-- The value of party j on the input: uniform, or for the last honest signer the sum less the values of the others. -/
def send (sum : Lower m.Pad) : Lower (m.Pad × Late) :=
  (fun u => (u, { s with sent := update s.sent m (update (s.sent m) c (update (s.sent m c) j (some (x.string, u)))) })) <$>
    if s.Last C j x m c then (· - ∑ k ∈ (x.signers \ C).erase j, ((s.sent m c k).getD 0).2) <$> sum else sample (unif _)
end Late
/-- The answer to one request. A sum or a piece that is refused below counts as 0. The last message on z asks for both
last sums, and the sum of the locks is used only if all honest signers sent the lock on one input. -/
def imitating : (x : Op E) → Late → Lower (x.Reply × Late)
  | .ora (.inl z), s => (·, s) <$> summed (.ora z)
  | .ora (.inr c), s => (·, s) <$> s.lots.read cell c.1 c.2
  | .hash x, s => pure (F.hash x, s)
  | .coin n j _ tid, s => (handle n).elim (pure (none, s)) fun h =>
      (fun y => (y.1.map (·.1), { s with lots := y.2 })) <$> s.lots.lot (unif Dig) h (tid, j) false
  | .reveal n j t tid L, s => (handle n).elim (pure (none, s)) fun h => s.piece C j t tid L >>= fun y =>
      (fun r => (r.1, { y.2 with lots := r.2 })) <$> y.2.lots.opens h y.1
  | .test tid j c o, s => (fun y => (y.1, { s with lots := y.2 })) <$> s.lots.test cell true (tid, j) c o
  | .fix _ j t L x, s => s.send C j x .w x.first ((·.getD 0) <$> summed (.fix ⟨x.name, s.base t L + x.name.2 / 7, x.signers,
      fun k => if k = j then x.string else ((s.sent .w x.first k).getD 0).1⟩))
  | .opens j x c msg W, s => s.send C j x .key c ((·.getD 0) <$> summed (.opens x.name c msg W))
  | .tell j x c r _, s => s.send C j x .value c ((·.getD 0) <$> summed (.tell x.name c r))
  | .close j x m, s => do
      let y ← if s.Last C j x .response m.response then (·.getD 0) <$> summed (.close x.name m (s.Last C j x .lock m.lock))
        else pure 0
      let u ← s.send C j x .lock m.lock (pure y.1); let u' ← u.2.send C j x .response m.response (pure y.2)
      pure ((u.1, u'.1), u'.2)
/-- The honest parties' acts, with no share. Commitments to the coin are uniform digests, opened late as in the base form. -/
def toSums : Layer (Table × (Party → RQ)) (Op.Reply (E := E)) Signer.Output (Table × (Party → RQ)) Sums.Call.Reply
    Signer.Output where
  σ := Late
  Z := Commit.Own seals
  V := Commit.Own.Ans seals
  ν := Commit.Own.dist seals
  first y := pure (y, ⟨.start _, [], 0, 0, fun _ _ _ => none⟩)
  host := imitating F C
  last o _ := pure o
end Graupel.Flat
