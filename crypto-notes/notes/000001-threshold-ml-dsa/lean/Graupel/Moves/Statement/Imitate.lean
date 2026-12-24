import Graupel.Moves.Statement.Requests
/-! # Graupel under adaptive corruption across resharing: from single attempts to sums over the honest signers

The layer of Adaptive/Whole/Statement/Imitate for many committees, in the three stages of Adaptive/Keys. It holds no share
of an honest party. A pad or a gate value that the caller gives takes the place of the layer's own. -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide
open Classical Finset Function Common Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Adaptive.After (Staged)
open Common (Layer)
variable {Z : Type} {R : Z → Type} {E : Evaluator} {L : Line} (P : Setting E)

/-! ## What a party sends, before pads -/
section
variable (read : (z : Place L) → Prog Z R z.Ans) (up : (z : Top) → Prog Z R (z.Ans engine)) (v : RQ)
/-- The noisy share of the nonce, for the share v of the opening key. -/
def At.nonce (u : At E L) : Prog Z R Pair := do
  let x := Sums.nonceShare E P.T u.B.t.signers u.b u.a u.j v; let at' : Context := ⟨u.B.rid P, u.a, 0⟩
  let c ← read ⟨u.B.t.c, u.j, u.s, .wideNoise, at'⟩; let c' ← read ⟨u.B.t.c, u.j, u.s, .narrowNoise, at'⟩
  pure (fun i => smudge E .wide q (x (i.castAdd _)) (c i), fun i => smudge E .narrow q (x (i.natAdd _)) (c' i))
variable (y : Live E L)
/-- The noisy share of v. -/
def Live.value : Prog Z R ValueShare :=
  (fun (c : Fin 1 → NoiseBytes) => (smudge E .flood (2 ^ 8 * P4) (coefficients (phaseShare (Sums.holding P.T y.j v) y.B.t.signers
    (E.valueAt y.j P.T y.b y.a.position y.pick.2)) 0) (c 0) : ValueShare)) <$> read ⟨y.B.t.c, y.j, y.s, .valueNoise, (y.onValue P).context P⟩
/-- The noisy share of the lock with the encoding of the unlock string. -/
def Live.lock (v' : ByAttempt (Fin P4)) (l' : Fin P4) : Prog Z R LockShare := do
  let S := y.B.t.signers; let x := (y.onLock P v' l').context P
  let B ← Up.multipliers up (y.B.rid P, y.a) y.pick.1 l'
  let uk ← read ⟨y.B.t.c, y.j, y.s, .unlock, x⟩; let c ← read ⟨y.B.t.c, y.j, y.s, .lockNoise, x⟩
  pure fun π => if π.val < lockPlaces #S then
    smudge E .lock (2 ^ 11) (lockValues (Sums.holding P.T y.j v) S B (y.products P l') π) (c π) + encodeString S y.j uk π else 0
/-- The noisy share of z under the mask of the unlock string. -/
def Live.response (v' : ByAttempt (Fin P4)) (l' : Fin P4) : Prog Z R ResponseShare := do
  let n ← y.toAt.nonce P read v
  let uk ← read ⟨y.B.t.c, y.j, y.s, .unlock, (y.onLock P v' l').context P⟩; let c ← read ⟨y.B.t.c, y.j, y.s, .responseNoise, (y.onResponse P v').context P⟩
  let mask ← Up.masking up (y.B.rid P, y.a) y.j uk
  pure (raised (modq n.1) + (fun i => (smudge E .flood (2 ^ 8 * q) (coefficients
    (phaseShare (Sums.holding P.T y.j v) y.B.t.signers (P.T.ctResponse y.pick.2)) (i.castLE (by decide))) (c i) : ZMod _)) + mask)
/-- The value that party i sent on the input x, in its part of a quadruple. -/
def Memory.worth (m : Memory E L) (x : Input E L) (i : Party) : Prog Z R Pads := let y := m.live i x.batch x.attempt
  match x with
  | .w B a => (m.at' i B a).elim (pure 0) fun u => (fun n => (Common.image P.T.A n, 0)) <$> u.1.nonce P read v
  | .value .. => y.elim (pure 0) fun y => (0, ·, 0) <$> y.value P read v
  | .lock _ _ v' a .. => y.elim (pure 0) fun y => (0, 0, ·, 0) <$> y.lock P read up v v' ((v' a).getD 0)
  | .response _ _ v' a _ => y.elim (pure 0) fun y => (0, 0, 0, ·) <$> y.response P read up v v' ((v' a).getD 0)
end
instance (z : Place L) : Inhabited z.Ans := ⟨by obtain ⟨_, _, _, u, _⟩ := z; cases u <;> exact 0⟩


/-! ## Streams behind commitments, and coins -/
section
variable (s : Commit.State (seals caps engine)) (stream : Stem × Digest → Prog Z R (Digest × Rounded))
/-- How a call of the coin's oracle is answered: by a coin that was kept, by a new coin for a listed batch, or by the plain
oracle (none). A new coin is due once, if an honest party opened its piece on the list, no honest piece of the list
waits, and the pieces are those behind the commitments. -/
def Memory.due (m : Memory E L) (kept : Job L × ByParty Digest → Option (List Digest × Digest)) (tid : Digest) (l : ByParty Digest)
    (pieces : List Digest) : Prog Z R (Option (Digest ⊕ Job L × ByParty Digest)) :=
  match m.listed.find? fun y => P.tid y.1 = tid ∧ y.2 = l with
  | none => pure none
  | some y => match kept y with
    | some r => pure (if pieces = r.1 then some (.inl r.2) else none)
    | none => if ∀ k ∈ y.1.signers, ¬ s.Waits (.coin tid k) ((l k).getD 0) then
        (fun f => if pieces = y.1.signers.sort.map fun k => (f k).1 then some (.inr y) else none) <$>
          each 128 fun k => if k ∈ y.1.signers then behind s stream (.coin tid k) ((l k).getD 0) else pure 0
      else pure none
end

/-! ## The layer -/
/-- The private oracles: those of the commitments and of the gate, the pads of each committee, and the coin's oracle. -/
inductive Cell (L : Line) | seal (z : Commit.Own (seals caps engine)) | gate (z : Gate.Cell) | pad (c : L.Place) (z : Edge) | coin (z : Toss)
abbrev Cell.Ans : Cell L → Type | .seal z => z.Ans | gate _ => Opener | pad .. => Pads | coin _ => Digest
/-- Each answer is uniform. -/
def Cell.law : (z : Cell L) → PMF z.Ans | .seal z => z.dist | gate _ => unif _ | pad .. => unif _ | coin _ => unif _
/-- The state of the commitments with the bodies and the streams that are fixed, the state of the gate, the pads that
were solved or given, each message less its pads with signers that are out, the shares shown, and for each list whose coin came
from below its pieces, the coin and the number of its first block there. -/
structure Store (E : Evaluator) (L : Line) where
  (seals : Commit.State (seals caps engine)) (body : Handle → Digest × Rounded) (stream : Handle → Option (Digest × Rounded))
  (gate : Gate.State) (edge : L.Place × Edge → Option Pads) (inner : Input E L → Party → Pads) (share : Seat L → RQ)
  (tossed : Job L × ByParty Digest → Option (List Digest × Digest × ℕ)) (made : ℕ)
/-- Programs that ask for sums and call the private oracles. -/
abbrev Below (L : Line) := Prog (Sums.Call L ⊕ Cell L) (Two Sums.Call.Reply Cell.Ans)
/-- One request below, one private call, an oracle below, and the coins of a corrupted party. -/
def below (x : Sums.Call L) : Below L x.Reply := call (Sum.inl x)
def cell (z : Cell L) : Below L z.Ans := call (Sum.inr z)
def top (z : Top) : Below L (z.Ans engine) := below (.ora z)
def looked (z : Place L) : Below L z.Ans := (·.getD default) <$> below (.look z)
/-- An answer of the commitment oracle at a point that was not programmed. -/
def sealed (z : Commit.Cell (seals caps engine)) : Below L (Digest × Digest × Rounded) := (Commit.factored _ z).via fun z => cell (.seal z)
namespace Store
variable (s : Store E L) (m : Memory E L)
/-- A pad. -/
def pad (c : L.Place) (z : Edge) : Below L Pads := (s.edge (c, z)).elim (cell (.pad c z)) pure
/-- The signed pads of j with the signers D, at the name of x. -/
def toward (x : Input E L) (D : Finset Party) (j : Party) : Below L Pads := Up.among (s.pad x.batch.t.c) (x.name P) (insert j D) j
/-- The sum of the values of the honest signers H on x, from below. The sum for z holds the nonce of all signers that
were honest when w was fixed, so the parts of those corrupted since are taken off. -/
def total (x : Input E L) (H : Finset Party) : Below L Pads := let τ : Name := (x.batch.rid P, x.attempt)
  match x with
  | .w .. => pure 0
  | .value .. => (fun r => (0, r.getD 0, 0)) <$> below (.tell τ (lead H) (x.context P))
  | .lock _ _ v' a .. => (fun r => (0, 0, r.getD 0, 0)) <$> below (.lock τ (lead H) ((v' a).getD 0) (x.context P))
  | .response W _ _ a _ => do
    let r ← below (.seal τ (x.context P) fun k => (m.input P k W.toFixed a .lock).elim ⟨0, 0, 0⟩ (·.context P))
    let n ← each 128 fun k => match m.at' k W.toFixed a with
      | some u => if k ∈ (m.settled W.toFixed a).getD ∅ \ H then (fun n => raised (modq n.1)) <$> u.1.nonce P looked (s.share (W.t.c, k)) else pure 0
      | none => pure 0
    pure (0, 0, 0, r.getD 0 - ∑ k, n k)
/-- The message of j on x. -/
def send (x : Input E L) (j : Party) : Below L (Pads × Store E L) := do
  let b := (m.book x.batch.t.c).touch (Input.name P) Input.set x; let H := b.honest Input.set x
  let y ← if b.Last Input.set x j then (· - ∑ k ∈ H.erase j, s.inner x k) <$> s.total P m x H else sample (unif Pads)
  (fun t => (y + t, { s with inner := update s.inner x (update (s.inner x) j y) })) <$> s.toward P x (b.out x) j
/-- Fixes w for attempt a on the view W. The padded shares of w are uniform at all honest signers but the least, and the
sum comes from below, with what the coordinator's bodies and the other streams add to it. -/
def settle (W : Content E L) (a : Attempt) : Below L (Store E L) := do
  let B := W.toFixed; let x := Input.w B a; let S := B.t.signers; let H := S \ (m.book B.t.c).marked; let j := lead H
  let h (k : Party) := (m.at' k B a).map (·.2.1)
  let u ← sample (unif (Party → Pads))
  let t ← each 128 fun k => if k ∈ H then s.toward P x (S \ H) k else pure 0
  let f ← each 128 fun k => if k ∈ S \ H then behind s.seals (fun z => cell (.seal (.inr z))) (.w (B.rid P) a k) (((W.x a).2 k).getD 0) else pure 0
  let w ← below (.moment ⟨B.t.c, (B.rid P, a), (s.tossed (B.t, B.l)).elim 0 (·.2.2) + a / 7, S, fun k => (m.bound k B).getD 0,
    ((m.tries j B a).asked.map (·.2)).getD [], (t j - ∑ k ∈ H.erase j, u k).1,
    (W.x a).1 - ∑ k, (f k).2 - ∑ k ∈ H, ((h k).elim 0 s.body).2 + ∑ k ∈ H.erase j, round14 (u k + t k).1⟩)
  let y := update u j ((w.getD 0, 0) - ∑ k ∈ H.erase j, u k)
  pure { s with
    inner := update s.inner x y
    stream := fun g => if e : ∃ k ∈ H, h k = some g then some (s.body g - (0, round14 (y e.choose + t e.choose).1)) else s.stream g }
/-- Opens the commitment to w under the handle h. If its stream is not fixed, the party is corrupted, and the stream
comes from its share, coins and pads. -/
def «unseal» (h : Handle) (u : At E L) : Below L (Opener × Store E L) := do
  let x ← (s.stream h).elim (do
    let n ← u.nonce P looked (s.share (u.B.t.c, u.j)); let t ← s.toward P (.w u.B u.a) u.B.t.signers u.j
    pure (s.body h - (0, round14 (Common.image P.T.A n + t.1)))) pure
  (fun r => (r.1.getD 0, { s with seals := r.2 })) <$> s.seals.opens h x
/-- The coin's oracle, where a new coin comes from below. -/
def coin (tid : Digest) (l : ByParty Digest) (pieces : List Digest) : Below L (Digest × Store E L) :=
  m.due P s.seals (fun z => cell (.seal (.inr z))) (fun y => (s.tossed y).map fun r => (r.1, r.2.1)) tid l pieces >>= fun
  | none => (·, s) <$> cell (.coin (tid, l, pieces))
  | some (.inl c) => pure (c, s)
  | some (.inr y) => (fun (r : Option Digest) => (r.getD 0, { s with
      tossed := update s.tossed y (some (pieces, r.getD 0, s.made)), made := s.made + y.1.extra + 1 })) <$>
      below (.more (coinPrefix tid l) y.1.extra)
/-- Fixes the pads of the corrupted signer i with the honest signers on x. They are uniform but for the pad with the least
one, which is solved: from the value of i if it sent, and from the sum below if all others sent. -/
def sync (x : Input E L) (i : Party) : Below L (Store E L) := do
  let c := x.batch.t.c; let b := m.book c; let H := (b.honest Input.set x).erase i; let j := lead H
  let u ← if i ∈ b.sent x then (s.inner x i - ·) <$> m.worth P looked top (s.share (c, i)) x i
    else if b.Last Input.set x i then (· - ∑ k ∈ H, s.inner x k) <$> s.total P m x H else sample (unif Pads)
  (fun e => let e := update e j (Up.signed i j (u - ∑ k ∈ H.erase j, Up.signed i k (e k)))
    { s with
      edge := fun (r, z) => if r = c ∧ z.1 = x.name P ∧ z.2.1 = i ∧ z.2.2 ∈ H ∧ i < z.2.2 then some (e z.2.2)
        else if r = c ∧ z.1 = x.name P ∧ z.2.2 = i ∧ z.2.1 ∈ H ∧ z.2.1 < i then some (e z.2.1) else s.edge (r, z)
      inner := update s.inner x fun k => s.inner x k + Up.signed i k (e k) }) <$> sample (unif (Party → Pads))
end Store
/-- A gate value is given at a point that was not read. -/
def entered (s : Gate.State) (e : Gate.Edge) (v : Key) : Gate.State := { s with value := update s.value e (some ((s.value e).getD v)) }
/-- The code of imitate. A refusal from below is read as 0. -/
def imitating : Code (Two (Sums.Call.Reply (L := L)) (Cell.Ans (L := L))) E L (Store E L) where
  up := top
  commit st o s := s.seals.read sealed st o
  coin m tid l pieces s := s.coin P m tid l pieces
  gate d i κ a s := s.gate.ask (fun z => cell (.gate z)) d i κ a
  edge c k x i j s := (part k ·, s) <$> s.pad c ((k, x), i, j)
  value e s := (fun r => (r.1, { s with gate := r.2 })) <$> sample (s.gate.edge e)
  look := looked
  give c z v s := pure { s with edge := update s.edge (c, z) (some v) }
  enter e v s := pure { s with gate := entered s.gate e v }
  lot h j _ tid s := (fun r => ((r.1.map (·.1)).getD 0, { s with seals := r.2 })) <$> s.seals.lot (unif Digest) h (.coin tid j.2) false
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
instance (x : Call E L) : Nonempty x.Reply := by
  cases x <;> first | infer_instance | exact ⟨(Oracle.dist _).support_nonempty.some⟩ | exact ⟨(PrfInput.dist _).support_nonempty.some⟩
instance (x : Both E L) : Nonempty x.Reply := by cases x <;> infer_instance
/-- Marks the requests that are answered before the change. -/
def Both.isEarly : Both E L → Bool | .inl (.ora _) | .inl (.mark _) | .inl .finish => true | _ => false
/-- The replies in three stages. The change comes with the name of the first sharing. -/
abbrev Asked (E : Evaluator) (L : Line) (S : Source) := Staged (Both.Reply (E := E) (L := L)) (Change × Digest) S.Choice
variable (L) in
/-- **From single attempts to sums.** The layer reads A and the uniform halves of the table by three oracle calls, answers
by imitating under the rules, and passes each request on a run of resharing below. -/
def imitate (S : Source) (F : Primitives E) :
    Layer (Public engine) (Asked E L S) Output (Public engine) (Staged (Sums.Call.Reply (L := L)) Change S.Choice) Output :=
  let host : (x : Both E L) → Table × Memory E L × Store E L → Below L (x.Reply × Table × Memory E L × Store E L)
    | .inl x, s => (fun r => (r.1, s.1, r.2)) <$> (imitating ⟨F, s.1⟩).serve ⟨F, s.1⟩ x s.2
    | .inr y, s => (fun r => (r, s.1, s.2.1.stored y r, s.2.2)) <$> below (.deal y)
  After.through Cell.law host id none (fun i => do
      let A ← top (.inr (.a i.rho)); let a ← top (.inr (.main i.seed)); let a' ← top (.inr (.sub i.seed))
      pure (i, Table.above ⟨i, A, a, a'⟩, .start, ⟨.start _, 0, fun _ => none, .start, fun _ => none, 0, 0, fun _ => none, 0⟩))
    (fun x s => if x.isEarly then host x s else pure (Tamper.any x, s)) (fun b s => (fill b s.1, s.2)) (·.1)
    fun d s => (d.1.table s.1, s.2.1.dealt d.2, s.2.2)
end Graupel.Reshare.Moves.Wide
