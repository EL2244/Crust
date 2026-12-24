import Graupel.Adaptive.Whole.Statement.Requests
/-! # Graupel under adaptive corruption: from single attempts to sums over the honest signers

The layer imitate answers the requests on single attempts by requests for sums. It holds no share and no key of an
honest party. A padded message is uniform, unless it is the last honest one on its input, which is set so that the
honest messages add up to the sum from below. A corruption can close an input too. Then, and for each message that the
corrupted party sent, the layer solves for one pad with a signer that is still honest. Openers are drawn when they are
shown (Reductions.Commitments), the gate's keys when their last value is read (Statement.Masks), and the keys of the
PRF when a member of the pair is corrupted. A batch's coin comes from below once all honest pieces of its list are shown.
The searches over all handles are lookups in the finite table of commitments made so far. -/
noncomputable section
namespace Graupel.Falls.Wide
open Classical Finset Function Common Graupel.Adaptive Graupel.Proof
open Common (Layer)
variable {Z : Type} {R : Z → Type} {E : Evaluator} (P : Setting E)

/-! ## What a party sends, before pads -/
section
variable (read : (z : Place) → Prog Z R z.Ans) (up : (z : Top) → Prog Z R (z.Ans engine)) (v : RQ)
/-- The noisy share of the nonce, for the share v of the opening key. -/
def At.nonce (u : At E) : Prog Z R Pair := do
  let x := Sums.nonceShare E P.T u.B.t.signers u.b u.a u.j v; let at' : Context := ⟨u.B.rid P, u.a, 0⟩
  let c ← read ⟨u.j, u.s, .wideNoise, at'⟩; let c' ← read ⟨u.j, u.s, .narrowNoise, at'⟩
  pure (fun i => smudge E .wide q (x (i.castAdd _)) (c i), fun i => smudge E .narrow q (x (i.natAdd _)) (c' i))
variable (y : Live E)
/-- The noisy share of v. -/
def Live.value : Prog Z R ValueShare :=
  (fun (c : Fin 1 → NoiseBytes) => (smudge E .flood (2 ^ 8 * P4) (coefficients (phaseShare (Sums.holding P.T y.j v) y.B.t.signers
    (E.valueAt y.j P.T y.b y.a.position y.pick.2)) 0) (c 0) : ValueShare)) <$> read ⟨y.j, y.s, .valueNoise, (y.onValue P).context P⟩
/-- The noisy share of the lock with the encoding of the unlock string. -/
def Live.lock (v' : ByAttempt (Fin P4)) (l' : Fin P4) : Prog Z R LockShare := do
  let S := y.B.t.signers; let x := (y.onLock P v' l').context P
  let B ← Up.multipliers up (y.B.rid P, y.a) y.pick.1 l'
  let uk ← read ⟨y.j, y.s, .unlock, x⟩; let c ← read ⟨y.j, y.s, .lockNoise, x⟩
  pure fun π => if π.val < lockPlaces #S then
    smudge E .lock (2 ^ 11) (lockValues (Sums.holding P.T y.j v) S B (y.products P l') π) (c π) + encodeString S y.j uk π else 0
/-- The noisy share of z under the mask of the unlock string. -/
def Live.response (v' : ByAttempt (Fin P4)) (l' : Fin P4) : Prog Z R ResponseShare := do
  let n ← y.toAt.nonce P read v
  let uk ← read ⟨y.j, y.s, .unlock, (y.onLock P v' l').context P⟩; let c ← read ⟨y.j, y.s, .responseNoise, (y.onResponse P v').context P⟩
  let mask ← Up.masking up (y.B.rid P, y.a) y.j uk
  pure (raised (modq n.1) + (fun i => (smudge E .flood (2 ^ 8 * q) (coefficients
    (phaseShare (Sums.holding P.T y.j v) y.B.t.signers (P.T.ctResponse y.pick.2)) (i.castLE (by decide))) (c i) : ZMod _)) + mask)
/-- The value that party i sent on the input x, in its part of a quadruple. -/
def Memory.worth (m : Memory E) (x : Input E) (i : Party) : Prog Z R Pads := let y := m.live i x.batch x.attempt
  match x with
  | .w B a => (m.at' i B a).elim (pure 0) fun u => (fun n => (Common.image P.T.A n, 0)) <$> u.1.nonce P read v
  | .value .. => y.elim (pure 0) fun y => (0, ·, 0) <$> y.value P read v
  | .lock _ _ v' a .. => y.elim (pure 0) fun y => (0, 0, ·, 0) <$> y.lock P read up v v' ((v' a).getD 0)
  | .response _ _ v' a _ => y.elim (pure 0) fun y => (0, 0, 0, ·) <$> y.response P read up v v' ((v' a).getD 0)
end
/-- The part of a quadruple that the masked value k reads. -/
def part : (k : Masked) → Pads → k.Pad | .w, p => p.1 | .value, p => p.2.1 | .lock, p => p.2.2.1 | .response, p => p.2.2.2
instance (z : Place) : Inhabited z.Ans := ⟨by obtain ⟨_, _, u, _⟩ := z; cases u <;> exact 0⟩


/-! ## Streams behind commitments, and coins -/
section
variable (s : Commit.State (seals caps engine)) (stream : Stem × Digest → Prog Z R (Digest × Rounded))
/-- The stream behind the commitment c: the programmed one if an honest party opened c, and else that of the oracle. -/
def behind (st : Stem) (c : Digest) : Prog Z R (Digest × Rounded) :=
  if h : ∃ h y, s.stage h = .opened st (c, y) then pure h.choose_spec.choose else stream (st, c)
/-- How a call of the coin's oracle is answered: by a coin that was kept, by a new coin for a listed batch, or by the plain
oracle (none). A new coin is due once, if an honest party opened its piece on the list, no honest piece of the list
waits, and the pieces are those behind the commitments. -/
def Memory.due (m : Memory E) (kept : Task × ByParty Digest → Option (List Digest × Digest)) (tid : Digest) (L : ByParty Digest)
    (pieces : List Digest) : Prog Z R (Option (Digest ⊕ Task × ByParty Digest)) :=
  match m.listed.find? fun y => P.tid y.1 = tid ∧ y.2 = L with
  | none => pure none
  | some y => match kept y with
    | some r => pure (if pieces = r.1 then some (.inl r.2) else none)
    | none => if ∀ k ∈ y.1.signers, ¬ s.Waits (.coin tid k) ((L k).getD 0) then
        (fun f => if pieces = y.1.signers.sort.map fun k => (f k).1 then some (.inr y) else none) <$>
          each 128 fun k => if k ∈ y.1.signers then behind s stream (.coin tid k) ((L k).getD 0) else pure 0
      else pure none
end

/-! ## The layer -/
/-- The point of a pad: the name and the pair. -/
abbrev Edge := (Masked × Context) × Party × Party
/-- The input of the coin's oracle. -/
abbrev Toss := Digest × ByParty Digest × List Digest
/-- The private oracles: those of the commitments and of the gate, the pads, the coin's oracle, and the PRF under keys
that were not shown for the pair that the input names. -/
inductive Cell | seal (z : Commit.Own (seals caps engine)) | gate (z : Gate.Cell) | pad (z : Edge) | coin (z : Toss) | prf (k : Key) (x : PrfInput)
abbrev Cell.Ans : Cell → Type | .seal z => z.Ans | gate _ => Opener | pad _ => Pads | coin _ => Digest | prf _ x => x.Ans
/-- Each answer is uniform. -/
def Cell.law : (z : Cell) → PMF z.Ans
  | .seal z => z.dist | gate _ => unif _ | pad _ => unif _ | coin _ => unif _ | prf _ x => x.dist
/-- The state of the commitments with the bodies and the streams that are fixed, the state of the gate, the pads that
were solved, each message less its pads with signers that are out, the shares shown, and for each list whose coin came
from below its pieces, the coin and the number of its first block there. -/
structure Store (E : Evaluator) where
  (seals : Commit.State (seals caps engine)) (body : Handle → Digest × Rounded) (stream : Handle → Option (Digest × Rounded))
  (gate : Gate.State) (edge : Edge → Option Pads) (inner : Input E → Party → Pads) (share : Party → RQ)
  (tossed : Task × ByParty Digest → Option (List Digest × Digest × ℕ)) (made : ℕ)
/-- Programs that ask for sums and call the private oracles. -/
abbrev Below := Prog (Sums.Call ⊕ Cell) (Two Sums.Call.Reply Cell.Ans)
/-- One request below, one private call, an oracle below, and the coins of a corrupted party. -/
def below (x : Sums.Call) : Below x.Reply := call (Sum.inl x)
def cell (z : Cell) : Below z.Ans := call (Sum.inr z)
def top (z : Top) : Below (z.Ans engine) := below (.ora z)
def looked (z : Place) : Below z.Ans := (·.getD default) <$> below (.look z)
/-- An answer of the commitment oracle at a point that was not programmed. -/
def sealed (z : Commit.Cell (seals caps engine)) : Below (Digest × Digest × Rounded) := (Commit.factored _ z).via fun z => cell (.seal z)
/-- The least party of a set. -/
def lead (H : Finset Party) : Party := H.min.getD 0
namespace Store
variable (s : Store E) (m : Memory E)
/-- A pad. -/
def pad (z : Edge) : Below Pads := (s.edge z).elim (cell (.pad z)) pure
/-- The signed pads of j with the signers D, at the name of x. -/
def toward (x : Input E) (D : Finset Party) (j : Party) : Below Pads := Up.among s.pad (x.name P) (insert j D) j
/-- The sum of the values of the honest signers H on x, from below. The sum for z holds the nonce of all signers that
were honest when w was fixed, so the parts of those corrupted since are taken off. -/
def total (x : Input E) (H : Finset Party) : Below Pads := let τ : Name := (x.batch.rid P, x.attempt)
  match x with
  | .w .. => pure 0
  | .value .. => (fun r => (0, r.getD 0, 0)) <$> below (.tell τ (lead H) (x.context P))
  | .lock _ _ v' a .. => (fun r => (0, 0, r.getD 0, 0)) <$> below (.lock τ (lead H) ((v' a).getD 0) (x.context P))
  | .response W _ _ a _ => do
    let r ← below (.seal τ (x.context P) fun k => (m.input P k W.toFixed a .lock).elim ⟨0, 0, 0⟩ (·.context P))
    let n ← each 128 fun k => match m.at' k W.toFixed a with
      | some u => if k ∈ (m.settled W.toFixed a).getD ∅ \ H then (fun n => raised (modq n.1)) <$> u.1.nonce P looked (s.share k) else pure 0
      | none => pure 0
    pure (0, 0, 0, r.getD 0 - ∑ k, n k)
/-- The message of j on x. -/
def send (x : Input E) (j : Party) : Below (Pads × Store E) := do
  let b := m.book.touch (Input.name P) Input.set x; let H := b.honest Input.set x
  let y ← if b.Last Input.set x j then (· - ∑ k ∈ H.erase j, s.inner x k) <$> s.total P m x H else sample (unif Pads)
  (fun t => (y + t, { s with inner := update s.inner x (update (s.inner x) j y) })) <$> s.toward P x (b.out x) j
/-- Fixes w for attempt a on the view W. The padded shares of w are uniform at all honest signers but the least, and the
sum comes from below, with what the coordinator's bodies and the other streams add to it. -/
def settle (W : Content E) (a : Attempt) : Below (Store E) := do
  let B := W.toFixed; let x := Input.w B a; let S := B.t.signers; let H := S \ m.book.marked; let j := lead H
  let h (k : Party) := (m.at' k B a).map (·.2.1)
  let u ← sample (unif (Party → Pads))
  let t ← each 128 fun k => if k ∈ H then s.toward P x (S \ H) k else pure 0
  let f ← each 128 fun k => if k ∈ S \ H then behind s.seals (fun z => cell (.seal (.inr z))) (.w (B.rid P) a k) (((W.x a).2 k).getD 0) else pure 0
  let w ← below (.moment ⟨(B.rid P, a), (s.tossed (B.t, B.L)).elim 0 (·.2.2) + a / 7, S, fun k => (m.bound k B).getD 0,
    ((m.tries j B a).asked.map (·.2)).getD [], (t j - ∑ k ∈ H.erase j, u k).1,
    (W.x a).1 - ∑ k, (f k).2 - ∑ k ∈ H, ((h k).elim 0 s.body).2 + ∑ k ∈ H.erase j, round14 (u k + t k).1⟩)
  let y := update u j ((w.getD 0, 0) - ∑ k ∈ H.erase j, u k)
  pure { s with
    inner := update s.inner x y
    stream := fun g => if e : ∃ k ∈ H, h k = some g then some (s.body g - (0, round14 (y e.choose + t e.choose).1)) else s.stream g }
/-- Opens the commitment to w under the handle h. If its stream is not fixed, the party is corrupted, and the stream
comes from its share, coins and pads. -/
def «unseal» (h : Handle) (u : At E) : Below (Opener × Store E) := do
  let x ← (s.stream h).elim (do
    let n ← u.nonce P looked (s.share u.j); let t ← s.toward P (.w u.B u.a) u.B.t.signers u.j
    pure (s.body h - (0, round14 (Common.image P.T.A n + t.1)))) pure
  (fun r => (r.1.getD 0, { s with seals := r.2 })) <$> s.seals.opens h x
/-- The coin's oracle, where a new coin comes from below. -/
def coin (tid : Digest) (L : ByParty Digest) (pieces : List Digest) : Below (Digest × Store E) :=
  m.due P s.seals (fun z => cell (.seal (.inr z))) (fun y => (s.tossed y).map fun r => (r.1, r.2.1)) tid L pieces >>= fun
  | none => (·, s) <$> cell (.coin (tid, L, pieces))
  | some (.inl c) => pure (c, s)
  | some (.inr y) => (fun (r : Option Digest) => (r.getD 0, { s with
      tossed := update s.tossed y (some (pieces, r.getD 0, s.made)), made := s.made + y.1.extra + 1 })) <$>
      below (.more (coinPrefix tid L) y.1.extra)
/-- Fixes the pads of the corrupted signer i with the honest signers on x. They are uniform but for the pad with the least
one, which is solved: from the value of i if it sent, and from the sum below if all others sent. -/
def sync (x : Input E) (i : Party) : Below (Store E) := do
  let H := (m.book.honest Input.set x).erase i; let j := lead H
  let u ← if i ∈ m.book.sent x then (s.inner x i - ·) <$> m.worth P looked top (s.share i) x i
    else if m.book.Last Input.set x i then (· - ∑ k ∈ H, s.inner x k) <$> s.total P m x H else sample (unif Pads)
  (fun e => let e := update e j (Up.signed i j (u - ∑ k ∈ H.erase j, Up.signed i k (e k)))
    { s with
      edge := fun z => if z.1 = x.name P ∧ z.2.1 = i ∧ z.2.2 ∈ H ∧ i < z.2.2 then some (e z.2.2)
        else if z.1 = x.name P ∧ z.2.2 = i ∧ z.2.1 ∈ H ∧ z.2.1 < i then some (e z.2.1) else s.edge z
      inner := update s.inner x fun k => s.inner x k + Up.signed i k (e k) }) <$> sample (unif (Party → Pads))
end Store
/-- The code of imitate. A refusal from below is read as 0. -/
def imitating : Code (Two Sums.Call.Reply Cell.Ans) E (Store E) where
  up := top
  commit st o s := s.seals.read sealed st o
  coin m tid L pieces s := s.coin P m tid L pieces
  gate d i κ a s := s.gate.ask (fun z => cell (.gate z)) d i κ a
  other k x := cell (.prf k x)
  edge k x i j s := (part k ·, s) <$> s.pad ((k, x), i, j)
  value e s := (fun r => (r.1, { s with gate := r.2 })) <$> sample (s.gate.edge e)
  look := looked
  key _ := sample (unif Key)
  lot h j _ tid s := (fun r => ((r.1.map (·.1)).getD 0, { s with seals := r.2 })) <$> s.seals.lot (unif Digest) h (.coin tid j) false
  fix h u s := (fun r => let y := r.1.getD (0, none)
    ((y.1, (y.2.getD 0).2), { s with seals := r.2, body := update s.body h (y.2.getD 0) })) <$>
    s.seals.lot (unif Digest) h (.w (u.B.rid P) u.a u.j) true
  bare h _ _ _ s := sample (unif _) >>= fun x => (fun r => (r.1.getD 0, { s with seals := r.2 })) <$> s.seals.opens h x
  «unseal» h u s := s.unseal P h u
  test st c o s := (fun r => (r.1, { s with seals := r.2 })) <$> s.seals.test sealed true st c o
  settle m W a s := s.settle P m W a
  free d j a o s := pure { s with gate := s.gate.free d j a o }
  emit j _ W s := (fun r => (r.1, { s with gate := r.2 })) <$> s.gate.send (fun z => cell (.gate z)) (W.view P) j W.t.signers W.I
  tell m y s := (fun r => (r.1.2.1, r.2)) <$> s.send P m (y.onValue P) y.j
  close m y v' l' s := do
    let m := m.put y.j y.B y.a { m.tries y.j y.B y.a with closed := some (v', l') }
    let z ← s.send P m (y.onResponse P v') y.j; let f ← z.2.send P m (y.onLock P v' l') y.j
    pure ((fun π => if π.val < lockPlaces #y.B.t.signers then f.1.2.2.1 π else 0, z.1.2.2.2), f.2)
  mark i s := (fun r => (r.getD 0, { s with share := update s.share i (r.getD 0) })) <$> below (.fall i)
  sync m x i s := s.sync P m x i
  frees _ _ := False
/-- **From single attempts to sums.** The layer reads A and the uniform halves of the table by three oracle calls, and
answers by imitating under the rules. An oracle call of the caller costs at most one call below, which is an oracle
call, a look at coins, or, once for each list, the request for a coin. -/
def imitate (F : Primitives E) (n N : ℕ) : Layer (Public engine) (Call.Reply (E := E)) Output (Public engine) Sums.Call.Reply Output where
  σ := Table × Memory E × Store E
  Z := Cell
  V := Cell.Ans
  ν := Cell.law
  first i := do
    let A ← top (.inr (.a i.rho)); let a ← top (.inr (.main i.seed)); let a' ← top (.inr (.sub i.seed))
    pure (i, Table.above ⟨i, A, a, a'⟩, .start, ⟨.start _, 0, fun _ => none, .start, fun _ => none, 0, 0, fun _ => none, 0⟩)
  host x s := (fun r => (r.1, s.1, r.2)) <$> (imitating ⟨F, n, N, s.1⟩).serve ⟨F, n, N, s.1⟩ x s.2
  last o _ := pure o
end Graupel.Falls.Wide
