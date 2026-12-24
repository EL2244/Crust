import MoulinCores.Statement.Engine.Programs

/-! # Serac on the engine: the honest signers around the engine, and two games

A dealer makes the key. Batches run on the engine, and the steps after the message are the messages of `Wire/Game`, now on the points that a
signer got at its own passes. The same code of the honest signers stands around the real engine (`onMessages`) and around its functionality
(`onRuns`). The signers keep the memory and the tests of `Book.step`. The real engine is the model of `SeedEngine`, with ideal streams, salts and
coins. `Engine/Specified` takes the engine of specs/seed-engine.md, and `Engine/Translator` lists all limits.

* The book numbers requests in the order in which a first signer joins them, and reads a last digest as the batch that a signer first passed
  with it. Two batches with one digest need a collision of the engine's hash.
* A signer draws the noise of a batch as it joins, and hands `W_j` to the engine as a private value. In proofs/serac.md `W_j` is an entry (J4). The
  programs are sealed, so a private value shows through the terms alone.
* The adversary says when a signer takes the result of a pass, or counts a batch as failed. A signer does not close a void attempt by
  itself, and it may go on in a batch after a failure or a restart. Helpers keep the engine's memory alone: they test addresses, and not `S`,
  preparers and openers (J3), and a restart drops no salt and no wire. All of this gives the adversary more. But `collect` answers `False` on each run of a
  helper, so its pass shows only at a later start that carries a block of the batch. This gives the adversary less than the specification, where the coordinator
  hears from all preparers how a batch has ended. `Engine/First/Game` reports this pass.
* The adversary names the slots of `s₁`, `s₂` and `Γ` modulo `q` and `P`, which proofs/serac.md puts in the first slot. This gives it more. No request names a
  slot, since slots follow from indices. A party of that file keeps them, and refuses a request that reads a wire in another slot.
* The weights of an attempt are refused until a signer has taken the pass of its batch. This gives the adversary less than proofs/serac.md, where it
  may call them once it knows the last digest, before Verdict. The step belongs to the digests, which are not priced. Pads, keys and blinds
  after the message are those of `Wire/Game`.
* The cap `tries` counts the attempts of each batch that a signer joins, also of one that never goes on. The theorem of proofs/serac.md counts those that a signer
  enters, which are fewer. -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire

/-! ## Messages on own points -/
section Own
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party)
/-- `Wire.term`, on the points `x` that `j` holds. -/
def ownTerm (σ : Wire.Setting R) (x : R.Values) (y : Vec 5 Fq) (sχ : R.Secrets × R.Weights) (j : p.Party) :
    (l : Label) → Finset p.Party → l.Msg R := fun l O =>
  let L (t : Tested) (a : R.Slot) (O : Finset p.Party) := (R.pts t).weight (R.slot t a) O j
  let mine := σ.holds.zip x fun t h x => L t h.1 O * x
  match l with
  | .top .. => fun e => R.prTop (mine.top e)
  | .stage _ _ v => (fun i => R.prLow (mine.low v.chal i), R.prMask (mine.masked v.chal))
  | .release _ v => (fun t n =>
      let S := p.signers σ.crew; let m := σ.marks t n
      let blind (u : Tested) (a : R.Slot) := L u a S * R.pointOf C' j u (a, (σ.marks u n).2.2 a) (sχ.1 u n).2
      L t m.2.1.1 S * R.pointOf C' j t m.2.1 (R.keys C' σ.crew sχ.1 σ.marks n t) +
        R.wires sχ.2 σ.lead v (σ.holds.zip x fun u h x => blind u h.1 * x) (σ.holds.zip 1 fun u h _ => blind u h.1) t,
      y + mine.shift v.chal)
/-- `Wire.send`, on own points. -/
def ownSend (σ : Wire.Setting R) (x : R.Values) (y : Vec 5 Fq) (j : p.Party) (l : Label) : With (R := R) Bytes (fun _ => Out) (l.Msg R) := do
  let sχ ← secretsOf l; let pads ← look (.pads l)
  cover C' σ sχ.1 j l (l.gather σ.crew j fun O => ownTerm C' σ x y sχ j l O + ∑ i ∈ (O \ C).erase j, signed j i (pads s(j, i)))
end Own

namespace Frame
variable {p : Profile} (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f)
/-- The moves of the adversary beside `H`. With the key it names the slots and the points of `C⁺` for the parts modulo `q` and `P`, and the
points of `s₁` modulo `2^17` in each slot. A party draws a salt, starts on a request, collects the result
of a pass or fails a batch, where a run is named by the number of the party's salt. `late` holds the steps after the message, which name a
batch by its number in the order of first joins, and `Z` the adversary's calls of the engine. -/
inductive Turn (Z : Type)
  | hash (z : Wire.Hash F.rings) | key (named : F.rings.Holds) (short : F.Position × Entry → p.Party → F.short.R)
  | draw (j : p.Party) | start (j : p.Party) (x : F.Order ⊕ Bytes) | collect (j : p.Party) (n : ℕ) | fail (j : p.Party) (n : ℕ)
  | late (x : MoulinCores.Call p) (marks : F.rings.Marks) | engine (z : Z)
variable {F} in
/-- A start shows what the engine shows, a value of `β`. -/
abbrev Turn.Reply {Z : Type} (β : Type) (A : Z → Type) : F.Turn Z → Type
  | hash z => Option z.Val | key .. => Option Public | draw _ => Option F.Dg | start .. => Option β | collect .. => Prop | fail .. => Unit
  | late x _ => x.Reply × Option (Message F.rings) | engine z => A z
abbrev Player (Z β : Type) (A : Z → Type) (α : Type) := Prog (Bytes ⊕ F.Turn Z) (Two (fun _ => Out) (Turn.Reply β A)) α
/-- The steps after the message, drops and restarts. -/
def Late : MoulinCores.Call p → Prop
  | .act _ (.top ..) | .act _ (.hear ..) | .act _ (.open ..) | .act _ (.tell ..) | .act _ (.release ..) | .act _ (.close ..) | .drop ..
  | .restart _ => True
  | _ => False

/-- The public memory: the desk of `Wire/Game`, the requests by number, the number of salts of a party, the batch of a run and of a digest,
and the named points of the key. -/
structure Front where
  desk : Desk F.rings := {}
  orders : List F.Order := []
  salts : p.Party → ℕ := 0
  runs : p.Party → ℕ → Option ℕ := fun _ _ => none
  batch : F.Dg → Option ℕ := fun _ => none
  named : F.rings.Holds := default
/-- All memory: also the results of passes, by batch, and the first part `y_j` of the noise. -/
structure Home extends F.Front where
  results : p.Party → ℕ → Option (F.setting C C').Result := fun _ _ => none
  noise : Name → p.Party → Vec 5 Fq := 0

variable {F C C'} (N : Counts)
namespace Front
variable (s : F.Front)
/-- The number of a request. -/
def number (o : F.Order) : ℕ := s.orders.idxOf o
/-- The request in the book's names. A digest that no signer has passed names nothing that is held. -/
def request (o : F.Order) : MoulinCores.Request p :=
  let name (g : F.Dg) (a : F.Index) : Name := ((s.batch g).getD (s.number o), a)
  ⟨o.program, o.crew, o.size, fun a => if h : a < F.most then name (o.nonce ⟨a, h⟩).1 (o.nonce ⟨a, h⟩).2 else 0,
    fun a b => if h : a < F.most then (o.carried ⟨a, h⟩ b).map fun y => name y.1 y.2.2 else none⟩
def book (B : Book p) : F.Front := { s with desk := { s.desk with book := B } }
/-- The memory with the request listed, and its attempts counted. -/
def list (o : F.Order) : F.Front := if o ∈ s.orders then s else
  { s.book { s.desk.book with
      requests := s.desk.book.requests ++ [s.request o], tries := s.desk.book.tries + if o.program = .attempts then o.size else 0 } with
    orders := s.orders ++ [o] }
/-- A step of the book that calls neither the hash nor a vault. -/
def local' (C : Finset p.Party) (x : MoulinCores.Call p) : x.Reply × Book p :=
  match Book.step C N x s.desk.book with | .ret r => r | _ => (Call.refuse x, s.desk.book)
/-- The memory after signer `j` has joined, if its tests hold. -/
def join (C : Finset p.Party) (j : p.Party) (o : F.Order) : Option F.Front :=
  let s' := s.list o; let r := s'.local' N C (.act (s.number o) (.join j))
  if r.1.isSome ∧ s'.desk.book.tries ≤ N.tries then
    some { s'.book r.2 with runs := update s.runs j (update (s.runs j) (s.salts j) (some (s.number o))) } else none
/-- The memory after `j` has taken the pass of batch `n`, with the digest `g`. -/
def pass (j : p.Party) (n : ℕ) (r : MoulinCores.Request p) (g : F.Dg) : F.Front :=
  let B := s.desk.book.pass n r j
  { s.book { B with rounded := B.rounded ∪ {a | a.1 = n ∧ r.program = .attempts ∧ a.2 < r.size} } with
    batch := update s.batch g (some ((s.batch g).getD n)) }
end Front

namespace Home
variable (s : F.Home C C')
/-- The point of `j` on an output of batch `a.1`, at the index `a.2`. -/
def point (j : p.Party) (a : Name) (k : Sort') (o : F.Index → F.Made k) : (F.kind k).P :=
  if h : a.2 < F.most then (((s.results j a.1).bind (·.held k (o ⟨a.2, h⟩))).map (·.point)).getD 0 else 0
/-- The share `a_j = pr(L_j k x(j))` of a nonce, among the signers `S`, with the weight at the slot of the nonce. -/
def share (j : p.Party) (S : Finset p.Party) (n : Name) : Vec 5 Short := fun i =>
  F.short.pr (F.short.pts.weight (F.short.slot (F.nonceSlot n.2)) S j * p.k * s.point j n (.short ⟨16, by omega⟩) (·, i))
/-- The points of `j` for an attempt on the nonce `n`, with the kit `κ`. -/
def points (key : Key) (j : p.Party) (a n κ : Name) : F.rings.Values where
  top e := F.embE (s.point j a .bit fun a => .inr (.inl (a, e)))
  point i := F.embQ (s.point j a .residue (true, ·, i))
  s₁ i := F.rings.pointOf C'.1 j .low (s.named.s₁ i) (F.embQ (key.2.1 i))
  s₂ i := F.rings.pointOf C'.1 j .low (s.named.s₂ i) (F.embQ (key.2.2 i))
  product c := F.embP (s.point j n .wide (·, some c))
  gamma c := F.rings.pointOf C'.1 j .mask (s.named.gamma c) (F.embP (cross key.2.1 key.2.1 c))
  mask := F.embP (s.point j κ .wide (·, none))
  cells c := F.embE (s.point j κ .bit fun a => .inr (.inr (a, c)))
/-- The slots of these points, for the request `r`. The parts of the key keep the slots that were named with them. Only slots are read. -/
def slots (r : MoulinCores.Request p) (a κ : Name) : F.rings.Holds := { s.named with
  top e := (F.groupSlot (r.blockAt a.1 a.2 (p.slot e.1)).1.2 (F.e.seat e.1).1, 0), cells _ := (F.kitSlot κ.2, 0)
  point _ := ((default : F.Position), 0), product _ := ((default : F.Position), 0), mask := ((default : F.Position), 0) }
/-- `⌊J/2^(r - 4)⌋`, from the result of `j`. -/
def lead (j : p.Party) (a : Name) : High := fun i =>
  if h : a.2 < F.most then ((s.results j a.1).elim 0 fun o => Order.sumOfCells ⟨a.2, h⟩ o.shown i / 2 ^ (p.r - 4) : ℕ) else 0
end Home

/-- How honest code reaches the engine, and how the adversary's own calls do. -/
structure Ports (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (Q : Type) (A : Q → Type) (Z β : Type) (B : Z → Type) where
  store : F.Position × Entry → F.short.R → (p.Party → F.short.R) → Prog Q A Unit
  draw : p.Party → Prog Q A (Option F.Dg)
  start : p.Party → F.Order ⊕ Bytes → (F.Index → Vec 6 Fq) → Prog Q A (Option β)
  result : p.Party → ℕ → Prog Q A (Option (F.setting C C').Result)
  pass : (z : Z) → Prog Q A (B z)
variable {Q Z β : Type} {A : Q → Type} {B : Z → Type} (E : Ports F C C' Q A Z β B)
/-- Code that calls the engine, `H` and the oracles of `Wire/Game`. -/
abbrev Code (F : Frame p) (Q : Type) (A : Q → Type) := With (R := F.rings) (Q ⊕ Bytes) (Two A fun _ => Out)
def port {α : Type} (x : Prog Q A α) : Code F Q A α := x.via fun z => call (R := Two (Two A fun _ => Out) Table.Val) (.inl (.inl z))
def hashed (z : Bytes) : Code F Q A Out := call (R := Two (Two A fun _ => Out) Table.Val) (.inl (.inr z))

/-- One move under a key. -/
def turn (key : Key) : (x : F.Turn Z) → F.Home C C' → Code F Q A (x.Reply β B × F.Home C C')
  | .hash z, s => if s.desk.Answers z then (fun y => (some y, s)) <$> look (.hash z) else pure (none, s)
  | .key named short, s => if s.desk.book.keyed then pure (s.desk.book.key, s) else do
      let k := if KeyTest key.2.1 then some key.pub else none
      let v (i : F.Position × Entry) := F.short.alg (key.2.1 i.2)
      if k.isSome then univ.toList.forM fun i => port (E.store i (v i) (F.short.pts.fill (F.short.slot i.1) C'.1 (v i) (short i)))
      pure (k, { s with toFront := { s.book { s.desk.book with key := k, keyed := True } with named } })
  | .draw j, s => if s.desk.book.key = none then pure (none, s) else
      (fun g => (g, if g.isSome then { s with salts := update s.salts j (s.salts j + 1) } else s)) <$> port (E.draw j)
  | .start j (.inl o), s => if j ∈ p.signers o.crew then
      match s.join N C j o with
      | none => pure (none, s)
      | some s' => do
        let n := s.number o; let r := s'.desk.book.requests[n]?.getD (s.request o)
        let y ← sample (each F.most fun a => if o.Has .attempts a then p.noise (s.share j (p.signers o.crew) (r.nonce a)) 0 else pure 0)
        match ← port (E.start j (.inl o) fun a => image key.1.2 (y a)) with
        | none => pure (none, s)
        | some b => pure (some b, { s with
            toFront := s', noise := fun a => if h : a.1 = n ∧ a.2 < F.most then update (s.noise a) j (modq (y ⟨a.2, h.2⟩).1) else s.noise a })
    else (·, s) <$> port (E.start j (.inl o) 0)
  | .start j (.inr x), s => (·, s) <$> port (E.start j (.inr x) 0)
  | .collect j m, s => match (s.runs j m).bind fun n => (s.desk.book.requests[n]?).map (n, ·) with
    | some (n, r) => if s.desk.book.status j n = .joined then do
        match ← port (E.result j m) with
        | some o => pure (True, { s with toFront := s.pass j n r o.digest, results := update s.results j (update (s.results j) n (some o)) })
        | none => pure (False, s)
      else pure (False, s)
    | none => pure (False, s)
  | .fail j m, s => pure ((), (s.runs j m).elim s fun n => { s with toFront := s.book (s.local' N C (.act n (.fail j))).2 })
  | .late x marks, s => if Late x ∧ s.desk.Admits N x then do
      let (r, B) ← (Book.step C N x s.desk.book).via fun | .inl z => hashed z | .inr z => pure z.refuse
      let (W, sends) := s.desk.note (fun _ => default) marks B x r
      let s := { s with desk := W }
      match sends.bind fun m => (B.requests[m.2.attempt.1]?).map (m, ·) with
      | some ((j, l), req) => do
        let a := l.attempt; let σ := { W.setting req l with holds := s.slots req a l.kit, lead := s.lead j a }
        let m ← (ownSend C C'.1 σ (s.points key j a (req.nonce a.2) l.kit) (s.noise a j) j l).via fun | .inl z => hashed z | .inr z => look z
        pure ((r, some ⟨l, m⟩), s)
      | none => pure ((r, none), s)
    else pure ((Call.refuse x, none), s)
  | .engine z, s => (·, s) <$> port (E.pass z)
/-- The game, as a program that calls the engine alone. `H` and the oracles of `Wire/Game` are random oracles inside it. -/
def play (P : F.Player Z β B (Bytes × Sig)) : Prog Q A Prop := aside (fun _ => unif Out) <| aside Table.law do
  let key ← sample (ideal Stock.key)
  let ((msg, σ), s) ← P.serve (σ := F.Home C C') (fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => turn N E key x s) {}
  pure ((← accepts hashed 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)

/-! ## The two games -/
variable (F C C')
/-- The adversary's calls of the real engine: its hash, the known streams, and the replies of the coordinator. -/
inductive Mail
  | hash (z : (F.setting C C').Hash) | fix (known : (F.setting C C').Program → (F.setting C C').Table) | join (j : p.Party) (n : ℕ) (y : F.Mac)
  | reply (j : p.Party) (n : ℕ) (e : F.Str) | verdict (j : p.Party) (n : ℕ) (y : (F.setting C C').Ver)
variable {F C C'} in
def Mail.call : F.Mail C C' → (F.setting C C').Call
  | hash z => .hash z | fix k => .fix k | join j n y => .join j n y (fun _ => ()) | reply j n e => .reply j n e () | verdict j n y => .verdict j n y
/-- The engine's calls. -/
def mailPorts : Ports F C C' (F.setting C C').Call (Call.Ans _) (F.Mail C C') (F.Dg × (p.Party → F.Mac)) fun z => Call.Ans _ z.call where
  store i v y := call (Setting.Call.store (G := F.setting C C') (.short ⟨16, by omega⟩) i v y)
  draw j := call (Setting.Call.draw (G := F.setting C C') j)
  start j x w := call (Setting.Call.start (G := F.setting C C') j x w)
  result j n := call (Setting.Call.result (G := F.setting C C') j n)
  pass z := call z.call
/-- The two sides of the functionality. Entries are empty, and stand at each call. -/
def runPorts : Ports F C C' (F.setting C C').Both (Both.Ans _) (F.setting C C').Adv (F.Dg × ℕ) (Adv.Ans _) :=
  let user (c : (F.setting C C').User) : Prog _ (Both.Ans _) (User.Ans _ c) := call (Sum.inl c)
  { store i v y := user (.store (.short ⟨16, by omega⟩) i v y), draw j := user (.draw j), start j x w := user (.start j x w)
    result j n := user (.result j n)
    pass z := do
      if let .enter j n .. := z then user (.give j n fun _ => ())
      call (R := Both.Ans _) (Sum.inr z) }
abbrev MailPlayer := F.Player (F.Mail C C') (F.Dg × (p.Party → F.Mac)) fun z => Call.Ans _ z.call
abbrev RunPlayer := F.Player (F.setting C C').Adv (F.Dg × ℕ) (Adv.Ans _)
variable {F C C'} (X : F.Rules C C')
/-- The chance of a forgery with all batches and all steps after the message on messages. -/
def onMessages (P : F.MailPlayer C C' (Bytes × Sig)) : ℝ := (real X.profile).Pr (play N (F.mailPorts C C') P)
/-- The chance of a forgery with the batches on the functionality of the engine. -/
def onRuns (P : F.RunPlayer C C' (Bytes × Sig)) : ℝ := (func X.profile X.matching).Pr (play N (F.runPorts C C') P)
end Frame

end MoulinCores.Run
