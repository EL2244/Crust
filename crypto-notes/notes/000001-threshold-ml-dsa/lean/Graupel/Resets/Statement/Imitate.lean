import Graupel.Resets.Statement.Requests
/-! # Graupel under copies: from single attempts to sums over the honest signers

The layer imitate answers the requests on single attempts by requests for sums (Adaptive.Whole.Statement.Sums). It holds
no share and no key of an honest party or pair. A padded message is uniform, unless it is the last honest one on its
input, which is set so that the honest messages add up to the sum from below. So nothing is asked below for an input
that some honest signer never takes. Openers are drawn when they are shown (Reductions.Commitments), and the gate's keys
when their last value is shown (Adaptive.Whole.Statement.Masks). The coin of a list comes from below once all its honest
pieces are shown, if a party kept the list before its own opening. The searches over all handles are lookups in the
finite table of commitments made so far. -/
noncomputable section
namespace Graupel.Resets.Wide
open Classical Finset Function Common Graupel.Proof Graupel.Falls
open Common (Layer)
variable {Z : Type} {R : Z → Type} {E : Evaluator} (P : Setting E)

/-- How a call of the coin's oracle is answered: by a coin that was kept, by a new coin for a listed batch, or by the plain
oracle (none). A new coin is due once, if the list is listed, no honest piece of it waits, and the pieces are those behind
the commitments. -/
def Memory.due (m : Memory E) (s : Commit.State (seals caps engine)) (stream : Stem × Digest → Prog Z R (Digest × Rounded))
    (kept : Task × ByParty Digest → Option (List Digest × Digest)) (tid : Digest) (L : ByParty Digest)
    (pieces : List Digest) : Prog Z R (Option (Digest ⊕ Task × ByParty Digest)) :=
  match m.listed.find? fun y => P.tid y.1 = tid ∧ y.2 = L with
  | none => pure none
  | some y => match kept y with
    | some r => pure (if pieces = r.1 then some (.inl r.2) else none)
    | none => if ∀ k ∈ y.1.signers, ¬ s.Waits (.coin tid k) ((L k).getD 0) then
        (fun f => if pieces = y.1.signers.sort.map fun k => (f k).1 then some (.inr y) else none) <$>
          each 128 fun k => if k ∈ y.1.signers then behind s stream (.coin tid k) ((L k).getD 0) else pure 0
      else pure none
/-- The gate values that j shows to the honest signers H. The key of k is the xor of honest values and of δ k, the part
of the corrupt signers. The value of the least other honest signer is drawn with this part added, and shown without it. -/
def shifted (H : Finset Party) (δ : Party → Key) (j : Party) (v : ByParty Key) : ByParty Key :=
  fun k => (v k).map fun u => if j = lead (H.erase k) then xor u (δ k) else u

/-- The private oracles: those of the commitments and of the gate, and the coin's oracle. -/
inductive Cell | seal (z : Commit.Own (seals caps engine)) | gate (z : Gate.Cell) | coin (z : Toss)
abbrev Cell.Ans : Cell → Type | .seal z => z.Ans | gate _ => Opener | coin _ => Digest
/-- Each answer is uniform. -/
def Cell.law : (z : Cell) → PMF z.Ans | .seal z => z.dist | gate _ => unif _ | coin _ => unif _
/-- The state of the commitments with the bodies and the streams that are fixed, the state of the gate, each message less
its pads with corrupt signers, and for each list whose coin came from below its pieces, the coin and the number of its
first block there. -/
structure Store (E : Evaluator) where
  (seals : Commit.State (seals caps engine)) (body : Handle → Digest × Rounded) (stream : Handle → Option (Digest × Rounded))
  (gate : Gate.State) (inner : Input E → Party → Pads) (tossed : Task × ByParty Digest → Option (List Digest × Digest × ℕ))
  (made : ℕ)
/-- Programs that ask for sums and call the private oracles. -/
abbrev Below := Prog (Sums.Call ⊕ Cell) (Two Sums.Call.Reply Cell.Ans)
/-- One request below, one private call, and an oracle below. -/
def below (x : Sums.Call) : Below x.Reply := call (Sum.inl x)
def cell (z : Cell) : Below z.Ans := call (Sum.inr z)
def top (z : Top) : Below (z.Ans engine) := below (.ora z)
/-- An answer of the commitment oracle at a point that was not programmed. -/
def sealed (z : Commit.Cell (seals caps engine)) : Below (Digest × Digest × Rounded) := (Commit.factored _ z).via fun z => cell (.seal z)
/-- The sum of the values of the honest signers on x, from below. -/
def total (m : Memory E) (x : Input E) : Below Pads := let τ : Name := (x.batch.rid P, x.attempt); let j := lead (P.among x)
  match x with
  | .w .. => pure 0
  | .value .. => (fun r => (0, r.getD 0, 0)) <$> below (.tell τ j (x.context P))
  | .lock _ _ v' a .. => (fun r => (0, 0, r.getD 0, 0)) <$> below (.lock τ j ((v' a).getD 0) (x.context P))
  | .response W o v' a _ => (fun r => (0, 0, 0, r.getD 0)) <$> below (.seal τ (x.context P) fun k =>
      (m.live ⟨k, W, o, a⟩).elim ⟨0, 0, 0⟩ fun y => (y.onLock P v' ((v' a).getD 0)).context P)
namespace Store
variable (s : Store E) (m : Memory E)
/-- The message of j on x. -/
def send (x : Input E) (j : Party) : Below (Pads × Store E) :=
  (fun y => (y + P.toward x j, { s with inner := update s.inner x (update (s.inner x) j y) })) <$>
    if m.Last P x j then (· - ∑ k ∈ (P.among x).erase j, s.inner x k) <$> total P m x else sample (unif Pads)
/-- Fixes w for attempt a on the view W. The padded shares of w are uniform at all honest signers but the least, and the
sum comes from below, with what the coordinator's bodies and the other streams add to it. -/
def settle (W : Content E) (a : Attempt) : Below (Store E) := do
  let B := W.toFixed; let S := B.t.signers; let H := P.honest S; let j := lead H
  let h (k : Party) := (m.at' k B a).map (·.2.1); let t := P.toward (.w B a)
  let u ← sample (unif (Party → Pads))
  let f ← each 128 fun k => if k ∈ S \ H then behind s.seals (fun z => cell (.seal (.inr z))) (.w (B.rid P) a k) (((W.x a).2 k).getD 0) else pure 0
  let w ← below (.moment ⟨(B.rid P, a), (s.tossed (B.t, B.L)).elim 0 (·.2.2) + a / 7, S, fun k => (m.bound (k, B)).elim 0 (·.1),
    (m.asked (j, W)).getD [], (t j - ∑ k ∈ H.erase j, u k).1,
    (W.x a).1 - ∑ k, (f k).2 - ∑ k ∈ H, ((h k).elim 0 s.body).2 + ∑ k ∈ H.erase j, round14 (u k + t k).1⟩)
  let y := update u j ((w.getD 0, 0) - ∑ k ∈ H.erase j, u k)
  pure { s with
    stream := fun g => if e : ∃ k ∈ H, h k = some g then some (s.body g - (0, round14 (y e.choose + t e.choose).1)) else s.stream g }
/-- The coin's oracle, where a new coin comes from below. -/
def coin (tid : Digest) (L : ByParty Digest) (pieces : List Digest) : Below (Digest × Store E) :=
  m.due P s.seals (fun z => cell (.seal (.inr z))) (fun y => (s.tossed y).map fun r => (r.1, r.2.1)) tid L pieces >>= fun
  | none => (·, s) <$> cell (.coin (tid, L, pieces))
  | some (.inl c) => pure (c, s)
  | some (.inr y) => (fun (r : Option Digest) => (r.getD 0, { s with
      tossed := update s.tossed y (some (pieces, r.getD 0, s.made)), made := s.made + y.1.extra + 1 })) <$>
      below (.more (coinPrefix tid L) y.1.extra)
end Store
/-- The code of imitate. A refusal from below is read as 0. -/
def imitating : Code (Two Sums.Call.Reply Cell.Ans) E (Store E) where
  up := top
  commit st o s := s.seals.read sealed st o
  coin m tid L pieces s := s.coin P m tid L pieces
  gate d i κ a s := s.gate.ask (fun z => cell (.gate z)) d i κ a
  lot h x tid s := (fun r => ((r.1.map (·.1)).getD 0, { s with seals := r.2 })) <$> s.seals.lot (unif Digest) h (.coin tid x.party) false
  fix h u s := (fun r => let y := r.1.getD (0, none)
    ((y.1, (y.2.getD 0).2), { s with seals := r.2, body := update s.body h (y.2.getD 0) })) <$>
    s.seals.lot (unif Digest) h (.w (u.B.rid P) u.a u.j) true
  bare h _ _ s := sample (unif _) >>= fun x => (fun r => (r.1.getD 0, { s with seals := r.2 })) <$> s.seals.opens h x
  «unseal» h _ s := (fun r => (r.1.getD 0, { s with seals := r.2 })) <$> s.seals.opens h ((s.stream h).getD 0)
  test st c o s := (fun r => (r.1, { s with seals := r.2 })) <$> s.seals.test sealed true st c o
  settle m W a s := s.settle P m W a
  free d j a o s := pure { s with gate := s.gate.free d j a o }
  emit j _ W s := let d := W.view P; let H := P.honest W.t.signers
    (fun r => ((r.1.1, shifted H (P.shift d W.t.signers) j r.1.2), { s with gate := r.2 })) <$>
      s.gate.send (fun z => cell (.gate z)) d j H W.I
  tell m y s := (fun r => (r.1.2.1, r.2)) <$> s.send P m (y.onValue P) y.j
  close m y v' l' s := do
    let z ← s.send P m (y.onResponse P v') y.j; let f ← z.2.send P m (y.onLock P v' l') y.j
    pure ((fun π => if π.val < lockPlaces #y.B.t.signers then f.1.2.2.1 π else 0, z.1.2.2.2), f.2)
  frees _ _ := False
/-- **From single attempts to sums.** The layer reads A and the uniform halves of the table by three oracle calls, asks for
the shares of the corrupt parties, draws the keys of pairs, and answers by imitating under the rules. An oracle call of
the caller costs at most one call below, which is an oracle call or, once for each list, the request for a coin. -/
def imitate (F : Primitives E) (n N : ℕ) (C : Finset Party) :
    Layer Handed (Call.Reply (E := E)) Output (Public engine) Sums.Call.Reply Output where
  σ := (Table × (Party × Party → Key)) × Memory E × Store E
  Z := Cell
  V := Cell.Ans
  ν := Cell.law
  first i := do
    let A ← top (.inr (.a i.rho)); let a ← top (.inr (.main i.seed)); let a' ← top (.inr (.sub i.seed))
    let v ← each 128 fun k => if k ∈ C then below (.fall k) else pure none
    let K ← sample (unif (Party × Party → Key))
    pure ((i, v, K), (Table.above ⟨i, A, a, a'⟩, K), .start, ⟨.start _, 0, fun _ => none, .start, 0, fun _ => none, 0⟩)
  host x s := let P : Setting E := ⟨⟨F, n, N, s.1.1⟩, C, s.1.2⟩
    (fun r => (r.1, s.1, r.2)) <$> (imitating P).serve P x s.2
  last o _ := pure o
end Graupel.Resets.Wide
