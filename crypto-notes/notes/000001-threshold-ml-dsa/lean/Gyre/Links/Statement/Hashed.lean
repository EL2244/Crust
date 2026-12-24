import Gyre.Links.Statement.Real
/-! # Gyre's engine with real digests

The parties of `Gyre.Links.Statement.Real`, where lists, parcels, transcripts, bodies and names stand in all inputs and signed
texts by their digests of 64 bytes. A member gets headers of digests and its own parcels alone, computes each challenge, and
names a process by its nonce. Digests, keyed values and challenges come from one random oracle.

What stays ideal: seeds are fresh draws, a disclosure shows keys and no coins of fresh encapsulations, and a nonce is a value of a private random function. Statements and groups enter
tags and pads as they are, and the key enters a transcript through the name in the task. There is one committee.

Scope: one record. Each party has one identity key and one link key, taken as authentic, so signed link keys, purposes, resharing
and a key copied from another record are out. So are progress, robust openings, approvals, certificates and the strong form, and a message is excused by echoes.
A dealer sends itself a parcel,
and a false digest, set of dealers or own header, or a missing or surplus header or parcel, halts a process where the specification refuses the delivery.
Signatures cover a one-to-one encoding of
the text, where the code signs its digest. -/
noncomputable section
namespace Gyre.Links
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators

/-- The same KEM beside a signature scheme that checks nothing. On the ideal service the log alone decides for an honest signer, and a corrupt signer passes once it has enrolled. -/
def Primitives.bare (π : Primitives) : Primitives :=
  { π with sig := ⟨Unit, Unit, Unit, pure ((), ()), fun _ _ => pure (some ()), fun _ _ _ => pure True⟩
           checks := fun _ _ _ => True, verify_eq := fun _ _ _ => rfl }
namespace Hashed
variable {p : Setup} {π : Primitives}
abbrev Parcel (p : Setup) (π : Primitives) := Wire p π.bare
abbrev Digests (p : Setup) := Party p → Option Digest
structure Head (p : Setup) where (digests : Digests p) (sigma : Fin (p.f + 1) → Ext Fq)
inductive Job | keygen | sign (name : Digest) (w B : ℕ)
/-- The nonce and the spare key of each listed member. -/
abbrev Hellos (p : Setup) (π : Primitives) := Party p → Option (Digest × π.kem.EK)
inductive Claim | vouch (V : Digest) | shares (V body : Digest) | vote
inductive Text (p : Setup) (π : Primitives)
  | hello (job : Job) (nonce : Digest) (ek : π.kem.EK) | head (sid : Digest) (h : Head p) | objection (i : Party p)
  | claim (sid : Digest) (y : Claim)
/-- The inputs of `Hash`. A pair `(l, i)` is an objection of `l` to `i`. -/
inductive Node (p : Setup) (π : Primitives)
  | parcel (w : Parcel p π) | list (job : Job) (M : Hellos p π) (objections : Finset (Party p × Party p))
  | first (sid : Digest) (D : Finset (Party p)) (h : Party p → Option (Head p)) | next (V : Digest) (e : Event p)
  | name (sid V : Digest) (rho : Rho) (t : Vec 6 Fq) | body (v : List Fq)
/-- The inputs of the oracle. The adversary cannot read `nonce`. -/
inductive In (p : Setup) (π : Primitives)
  | mask (spare : Bool) (K : Key) (ct : π.kem.CT) (sid : Digest) (i l : Party p) (κ : Digest)
  | kappa (k : Key) (sid : Digest) (i l : Party p) | stream (k : Key) (sid : Digest) (i l : Party p)
  | half (k : Key) (sid : Digest) (i l : Party p) | tag (k : Key) (sid : Digest) (i l : Party p) (y : Claim)
  | pad (k : Key) (sid V : Digest) (G : Finset (Party p)) (v : ℕ) (i l : Party p)
  | deal (sid : Digest) (i : Party p) (d : Digests p) | coin (V : Digest)
  | hash (x : Node p π) | nonce (n : ℕ) (i : Party p) (job : Job) (ek : π.kem.EK)
abbrev In.Out : In p π → Type
  | .mask .. | .half .. | .tag .. => Key | .kappa .. | .hash _ | .nonce .. => Digest | .stream .. => Rows p Fq | .pad .. => Fq
  | .deal .. | .coin _ => Ext Fq
def In.law : (x : In p π) → PMF x.Out
  | .mask .. | .half .. | .tag .. => unif Key | .kappa .. | .hash _ | .nonce .. => unif Digest | .stream .. => unif (Rows p Fq)
  | .pad .. => unif Fq | .deal .. | .coin _ => unif (Ext Fq)

/-- In `parts`, `groups` stands for a list of one entry for each value of the round, which the adversary writes out: `none` asks for nothing and gets 0,
places past the round are not read, and the move may be repeated. -/
inductive Move (p : Setup) (π : Primitives)
  | enrol (i : Party p) (vk : π.sig.PK) (ek : π.kem.EK) | start (i : Party p) (job : Job)
  | deal (n : ℕ) (M : Hellos p π) (hellos : Sigs p π) (objections : Party p → Sigs p π)
  | test (n : ℕ) (D : Finset (Party p)) (h : Party p → Option (Head p)) (w : Wires p π.bare) (s : Sigs p π)
      (answers : Party p → Option (π.kem.CT × Key))
  | answer (n : ℕ) (l : Party p) (s : π.sig.Sig)
  | parts (n : ℕ) (groups : ℕ → Option (Finset (Party p))) | sums (n : ℕ) (o : List Fq) | coin (n : ℕ)
  | vouch (n : ℕ) | pass (n : ℕ) (τ : Proofs p π) | release (n : ℕ) | take (n : ℕ) (P : List (Poly p)) (τ : Proofs p π)
  | message (n : ℕ) (m : Bytes) | vote (n : ℕ) | disclose (n : ℕ) (τ : Proofs p π) | attest (n : ℕ) (y : Claim)
structure Sent (p : Setup) (π : Primitives) where
  (values : List Fq := []) (keys : List Key := []) (tags : Tags p := fun _ => none) (sigs : Sigs p π := fun _ => none)
  (head : Option (Head p × Wires p π.bare) := none) (hello : Option (Digest × π.kem.EK) := none) (ct : Option π.kem.CT := none)
/-- It returns the name of a stored key, a message and a signature. -/
abbrev Adversary (p : Setup) (π : Primitives) :=
  Public p.N π → Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) (Digest × Bytes × Sig)

/-- The dealers, the events after the test, and the digest of the whole transcript. -/
structure Seen (p : Setup) where (D : Finset (Party p)) (rest : View p) (V : Digest)
structure Proc (p : Setup) (π : Primitives) where
  (party : Party p) (job : Job) (nonce : Digest) (spare : π.kem.EK × π.kem.DK) (batch : Option (Digest × Hellos p π))
  (out : Party p → Key) (own : Option (Head p × Wires p π.bare)) (fresh : List Key) (objected : Finset (Party p))
  (keys : Party p → Option Key) (points : Party p → Rows p Fq) (seen : Option (Seen p)) (halted : Bool)
  (said : List (Claim × View p))
structure Share (p : Setup) where (party : Party p) (name : Digest) (rho : Rho) (t : Vec 6 Fq) (s1 : Vec 5 Fq)
/-- `first` lists each opening after a lock at its first release: the task, the batch, the transcript and the attempts that begin. -/
structure State (p : Setup) (π : Primitives) where
  (procs : List (Proc p π)) (disk : List (Share p)) (first : List (Job × Digest × Digest × ℕ))
def State.stored (s : State p π) (i : Party p) (name : Digest) : Option (Share p) := s.disk.find? fun x => x.party = i ∧ x.name = name
def listed (M : Hellos p π) : Members p := fun i => (M i).map fun _ => 0
/-- The task of a job under the key `(ρ, t)`, and the rows of a dealing. -/
def Job.task (rho : Rho) (t : Vec 6 Fq) : Job → Task p | .keygen => .keygen | .sign _ w B => .sign ⟨fun _ => none, [], rho, t⟩ w B
def rows (job : Job) (M : Hellos p π) : ℕ := rowsOf (job.task 0 0, listed M)

variable (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- Where a process stands, and whether it has locked. -/
def place (s : State p π) (x : Proc p π) : Plan Fq × Bool := match x.seen, x.batch with
  | some V, some b =>
    let k : Share p := match x.job with | .sign name .. => (s.stored x.party name).getD ⟨x.party, 0, 0, 0, 0⟩ | _ => ⟨x.party, 0, 0, 0, 0⟩
    (program Γ H E (rows x.job b.2 * (#V.D - p.f)) k.s1 (tape V.D x.points) (x.job.task (p := p) k.rho k.t)).run V.rest
  | _, _ => (.stop, false)

abbrev Code (p : Setup) (π : Primitives) := Prog (Service p.N π ⊕ In p π) (Two Service.Reply In.Out)
def use (x : Service p.N π) : Code p π x.Reply := call (R := Two Service.Reply In.Out) (.inl x)
def ask (x : In p π) : Code p π x.Out := call (R := Two Service.Reply In.Out) (.inr x)
def hash (x : Node p π) : Code p π Digest := ask (.hash x)
def signedBy (i : Party p) (m : Text p π) (s : Option π.sig.Sig) : Code p π Prop := s.elim (pure False) fun s => use (.verify i (enc m) s)
def tagsOn (x : Proc p π) (sid : Digest) (y : Claim) : Code p π (Tags p) :=
  each p.N fun l => (x.keys l).elim (pure none) fun k => some <$> ask (.tag k sid l x.party y)
def valid (x : Proc p π) (sid : Digest) (M : Hellos p π) (y : Party p → Claim) (τ : Proofs p π) : Code p π (Finset (Party p)) :=
  (fun v => univ.filter fun i => (M i).isSome ∧ v i) <$> each p.N fun i => match τ i with
    | some (.inl a) => (fun (b : Key) => a = b) <$> ask (.tag (x.out i) sid x.party i (y i))
    | some (.inr s) => signedBy enc i (.claim sid (y i)) (some s)
    | none => pure False
def part (x : Proc p π) (sid V : Digest) (G : Finset (Party p)) (v : ℕ) (a : Fq) : Code p π Fq :=
  let j := x.party
  (G.erase j).toList.foldlM (fun a i => do
    let k : Key := (← ask (.half (x.out i) sid j i)) + (← ask (.half ((x.keys i).getD 0) sid i j))
    let y : Fq ← ask (.pad k sid V G v (min i j) (max i j))
    pure (if j < i then a + y else a - y)) (weight G j * a)
def masked (spare : Bool) (c : π.kem.CT × Key) (sid : Digest) (i l : Party p) (κ : Digest) (k : Key) : Code p π Key :=
  (fun (m : Key) => k + m) <$> ask (.mask spare c.2 c.1 sid i l κ)

/-- All hellos and all listed objections are signed, and each objection is between members. -/
def vetted (job : Job) (M : Hellos p π) (hellos : Sigs p π) (objections : Party p → Sigs p π) : Code p π Prop := do
  let a ← each p.N fun i => (M i).elim (pure True) fun m => signedBy enc i (.hello job m.1 m.2) (hellos i)
  let b ← each p.N fun l => each p.N fun i => (objections l i).elim (pure True) fun s =>
    (· ∧ (M l).isSome ∧ (M i).isSome) <$> signedBy enc l (.objection i) (some s)
  pure ((∀ i, a i) ∧ ∀ l i, b l i)
def deal (x : Proc p π) (M : Hellos p π) (hellos : Sigs p π) (objections : Party p → Sigs p π) : Code p π (Sent p π × Proc p π) := do
  let j := x.party
  if ¬ (x.batch = none ∧ M j = some (x.nonce, x.spare.1) ∧ (← vetted enc x.job M hellos objections)) then return ({}, x)
  let sid ← hash (.list x.job M {y | (objections y.1 y.2).isSome})
  let links ← each p.N fun l => match M l, objections l j with
    | some m, some _ => some <$> closed (π.kem.encaps m.2)
    | _, _ => use (.link j l)
  if ¬ (p.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ p.T + p.f ∧ ∀ l, (M l).isSome → (links l).isSome) then return ({}, x)
  let k ← sample (unif (Party p → Key))
  let κ ← each p.N fun l => ask (.kappa (k l) sid j l)
  let s ← each p.N fun l => trim (rows x.job M) <$> ask (.stream (k l) sid j l)
  let c : Rows p (Poly p) := fun t => through (listed M) j (s · t)
  let w : Wires p π.bare ← each p.N fun l => ((M l).bind fun _ => links l).elim (pure none) fun e =>
    (fun m => some ⟨(objections l j).isSome, e.1, m, κ l, fun t => (c t).at l - s l t⟩) <$>
      masked (objections l j).isSome e sid j l (κ l) (k l)
  let d ← each p.N fun l => (w l).elim (pure none) fun a => some <$> hash (.parcel a)
  let h : Head p := ⟨d, (header (rows x.job M) c (← ask (.deal sid j d))).sigma⟩
  let σ ← use (.sign j (enc (.head sid h)))
  let fresh := (List.finRange p.N).filterMap fun l => ((M l).bind fun _ => links l).bind fun e =>
    if (objections l j).isSome then some e.2 else none
  pure ({ head := some (h, w), sigs := fun _ => σ }, { x with batch := some (sid, M), out := k, own := some (h, w), fresh })
def unmask (x : Proc p π) (sid : Digest) (i : Party p) (w : Parcel p π) (a : Option (π.kem.CT × Key)) : Code p π (Option Key) := do
  let (ct, c) : π.kem.CT × Key := if i ∈ x.objected then a.getD (w.ct, w.c) else (w.ct, w.c)
  let spare : Bool := w.spare ∨ (i ∈ x.objected ∧ a.isSome)
  let K ← if spare then pure (π.opens x.spare.2 ct) else use (.decaps x.party ct)
  let k : Key := c - (← ask (.mask spare K ct sid i x.party w.kappa))
  pure (if (← ask (.kappa k sid i x.party)) = w.kappa then some k else none)
/-- All headers are signed. -/
def signed (sid : Digest) (h : Party p → Option (Head p)) (s : Sigs p π) : Code p π Prop :=
  (fun v => ∀ i, v i) <$> each p.N fun i => (h i).elim (pure True) fun k => signedBy enc i (.head sid k) (s i)
/-- The public part of the test: digests of the member's parcels, and challenges. -/
def opened (j : Party p) (sid : Digest) (M : Hellos p π) (D : Finset (Party p)) (h : Party p → Option (Head p))
    (w : Wires p π.bare) : Code p π (Prop × (Party p → Ext Fq)) := do
  let d ← each p.N fun i => (w i).elim (pure none) fun a => some <$> hash (.parcel a)
  let γ ← each p.N fun i => (h i).elim (pure 0) fun k => ask (.deal sid i k.digests)
  pure (j ∈ D ∧ p.T ≤ #D ∧ ∀ i, (h i).elim (i ∉ D ∧ w i = none) fun k =>
    i ∈ D ∧ (M i).isSome ∧ (w i).isSome ∧ d i = k.digests j, γ)
def test (x : Proc p π) (sid : Digest) (M : Hellos p π) (D : Finset (Party p)) (h : Party p → Option (Head p)) (w : Wires p π.bare)
    (s : Sigs p π) (answers : Party p → Option (π.kem.CT × Key)) : Code p π (Sent p π × Proc p π) := do
  let j := x.party
  if ¬ (← signed enc sid h s) then return ({}, x)
  let (ok, γ) ← opened j sid M D h w
  if ¬ (ok ∧ h j = x.own.map (·.1)) then return ({}, { x with halted := true })
  let keys ← each p.N fun i => (w i).elim (pure none) fun a => unmask x sid i a (answers i)
  let late : Finset (Party p) := {i | keys i = none ∧ ∃ a ∈ w i, ¬ a.spare ∧ ¬ (i ∈ x.objected ∧ (answers i).isSome)}
  if late.Nonempty then
    let σ ← each p.N fun i => if i ∈ late then use (.sign j (enc (.objection i))) else pure none
    return ({ sigs := σ }, { x with objected := x.objected ∪ late })
  let points ← each p.N fun i => match keys i, w i with
    | some k, some a => (fun (v : Rows p Fq) => trim (rows x.job M) v + a.item) <$> ask (.stream k sid i j)
    | _, _ => pure 0
  if ∀ i ∈ D, (keys i).isSome ∧ ∀ k ∈ h i, ∑ e, point j ^ e.val • k.sigma e = total (γ i) (points i) then
    (fun V => ({}, { x with keys, points, seen := some ⟨D, [], V⟩ })) <$> hash (.first sid D h)
  else pure ({}, { x with keys, halted := true })

/-- One step of process `n`, which has joined the batch `sid` with the list `M`. -/
def step (n : ℕ) (x : Proc p π) (sid : Digest) (M : Hellos p π) (mv : Move p π) (s : State p π) : Code p π (Sent p π × State p π) :=
  let j := x.party
  let (c, locked) := place Γ H E s x
  let put (y : Proc p π) : State p π := { s with procs := s.procs.set n y }
  let said (y : Claim) : Prop := y ∈ x.said.map (·.1)
  let say (y : Proc p π) (z : Claim) : Proc p π := { y with said := (z, x.seen.elim [] (·.rest)) :: y.said }
  match mv with
  | .answer _ l t => match x.own.bind (·.2 l), M l with
    | some w, some m => do
      if ¬ (← signedBy enc l (.objection j) (some t)) then return ({}, s)
      let e ← closed (π.kem.encaps m.2)
      pure ({ ct := some e.1, keys := [← masked true e sid j l w.kappa (x.out l)] }, put { x with fresh := e.2 :: x.fresh })
    | _, _ => pure ({}, s)
  | .attest _ y => if said y then (fun σ => ({ sigs := fun _ => σ }, s)) <$> use (.sign j (enc (.claim sid y))) else pure ({}, s)
  | .vote _ => if locked then pure ({}, s) else
      (fun τ => ({ tags := τ }, put (say { x with halted := true } .vote))) <$> tagsOn x sid .vote
  | .disclose _ τ => (fun A => if said .vote ∧ p.T ≤ #(insert j A) then ({ keys := List.ofFn x.out ++ x.fresh }, s) else ({}, s)) <$>
      valid enc x sid M (fun _ => .vote) τ
  | .test _ D h w t a => if x.halted ∨ x.seen.isSome then pure ({}, s) else (fun y => (y.1, put y.2)) <$> test enc x sid M D h w t a
  | mv => match x.halted, x.seen with
    | false, some V =>
      let next (y : Proc p π) (e : Event p) : Code p π (Proc p π) :=
        (fun d => { y with seen := some ⟨V.D, V.rest ++ [e], d⟩ }) <$> hash (.next V.V e)
      let go (e : Event p) : Code p π (Sent p π × State p π) := (fun y => ({}, put y)) <$> next x e
      let mark (note : Note) (t : State p π) : State p π :=
        if locked ∧ ¬ ∃ k, (x.job, sid, V.V, k) ∈ s.first then { t with first := (x.job, sid, V.V, note.length) :: s.first } else t
      match mv, c with
      | .parts _ g, .sum v _ => if ∀ i < v.length, ∀ G ∈ g i, G ⊆ V.D ∧ #G = 2 * p.f + 1 then
          (fun o => ({ values := o }, s)) <$> (List.range v.length).mapM fun i =>
            match g i with | some G => if j ∈ G then part x sid V.V G i (v.getD i 0) else pure 0 | none => pure 0
        else pure ({}, s)
      | .sums _ o, .sum v _ => if o.length = v.length then go (.sums o) else pure ({}, s)
      | .coin _, .coin _ => do go (.coin (← ask (.coin V.V)))
      | .vouch _, .echo _ => (fun τ => ({ tags := τ }, put (say x (.vouch V.V)))) <$> tagsOn x sid (.vouch V.V)
      | .pass _ τ, .echo _ => do
        if said (.vouch V.V) ∧ p.T ≤ #(insert j (← valid enc x sid M (fun _ => .vouch V.V) τ)) then go .echoed else pure ({}, s)
      | .message _ m, .ask _ => go (.message m)
      | .release _, c => do
        let v := match c with | .show v .. | .tell v _ => v | _ => []
        let y : Claim := .shares V.V (← hash (.body v))
        match c with
        | .show _ note _ => pure ({ values := v, tags := ← tagsOn x sid y }, mark note (put (say x y)))
        | .tell .. => pure ({ values := v }, mark [] (put (← next (say x y) .told)))
        | _ => pure ({}, s)
      | .take _ P τ, c => do
        let d ← each p.N fun i => hash (.body (P.map (·.at i)))
        let .show v _ k := c | pure ({}, s)
        let A ← valid enc x sid M (fun i => .shares V.V (d i)) τ
        let o := P.map (· 0)
        if ¬ (P.length = v.length ∧ said (.shares V.V (d j)) ∧ 2 * p.f + 1 ≤ #(insert j A)) then return ({}, s)
        let y ← next x (.shown o)
        let .store rho t s1 := k o | pure ({}, put y)
        let name ← hash (.name sid (y.seen.elim V.V (·.V)) rho t)
        pure ({}, { put y with disk := s.disk ++ [⟨j, name, rho, t, s1⟩] })
      | _, _ => pure ({}, s)
    | _, _ => pure ({}, s)
def Move.proc : Move p π → ℕ
  | .deal n .. | .test n .. | .answer n .. | .parts n _ | .sums n _ | .coin n | .vouch n | .pass n _ | .release n | .take n ..
  | .message n _ | .vote n | .disclose n _ | .attest n _ => n
  | _ => 0
def drive (mv : Move p π) (s : State p π) : Code p π (Sent p π × State p π) := match mv, s.procs[mv.proc]? with
  | .enrol i vk ek, _ => (fun _ => ({}, s)) <$> use (.enrol i vk ek)
  | .start i job, _ =>
    let holds : Prop := match job with | .keygen => True | .sign name .. => (s.stored i name).isSome
    if i ∉ p.C ∧ s.procs.length < p.procs ∧ holds then do
      let e ← closed π.kem.keygen
      let v : Digest ← ask (.nonce s.procs.length i job e.1)
      let σ ← use (.sign i (enc (.hello job v e.1)))
      pure ({ hello := some (v, e.1), sigs := fun _ => σ },
        { s with procs := s.procs ++ [⟨i, job, v, e, none, 0, none, [], ∅, fun _ => none, 0, none, false, []⟩] })
    else pure ({}, s)
  | .deal n M a b, some x => (fun y => (y.1, { s with procs := s.procs.set n y.2 })) <$> deal enc x M a b
  | mv, some x => x.batch.elim (pure ({}, s)) fun b => step enc Γ H E mv.proc x b.1 b.2 mv s
  | _, none => pure ({}, s)
def answer : (x : In p π ⊕ Move p π) → State p π → Code p π (Two In.Out (fun _ => Sent p π) x × State p π)
  | .inl (.nonce ..), s => pure (0, s)
  | .inl x, s => (·, s) <$> ask x
  | .inr mv, s => drive enc Γ H E mv s

/-! ## The game -/
def State.born (s : State p π) : List Digest :=
  (s.first.reverse.filterMap fun x => match x.1 with | .keygen => some x.2.1 | _ => none).eraseDups
/-- Enough members echoed the message at one transcript of one batch under this name. Corrupt parties count. -/
def State.Excused (s : State p π) (name : Digest) (m : Bytes) : Prop := ∃ w B sid V, p.T ≤ #p.C + #{j | ∃ x ∈ s.procs,
  x.party = j ∧ x.job = .sign name w B ∧ x.batch.map (·.1) = some sid ∧
    ∃ rest, (Claim.vouch V, rest ++ [.message m]) ∈ x.said}
/-- The adversary with the parties, as a program over the service and the oracle. -/
def served (𝒜 : Adversary p π) (keys : Public p.N π) : Code p π ((Digest × Bytes × Sig) × State p π) :=
  (𝒜 keys).serve (answer enc Γ H E) ⟨[], [], []⟩
/-- It wins with a valid signature under a key that an honest party stored under the name, on a message with no excuse, in a run with at most `NG` key
generations and `N` attempts that opened. -/
def client (NG N : ℕ) (𝒜 : Adversary p π) : Client p.N π := fun keys => do
  let ((name, m, σ), s) ← aside In.law (served enc Γ H E 𝒜 keys)
  let some k := s.disk.find? (·.name = name) | pure False
  pure ((← closed (accepts (fun x => (pure (H x) : Prog Empty Nil Out)) 55 (.of (k.rho, E k.rho) k.t) m σ)) ∧
    ¬ s.Excused name m ∧ s.born.length ≤ NG ∧ (s.first.map (·.2.2.2)).sum ≤ N)
end Hashed
end Gyre.Links
