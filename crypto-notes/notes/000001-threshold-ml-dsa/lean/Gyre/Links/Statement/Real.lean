import Gyre.Links.Statement.Provider
import Gyre.Engine.Statement.Game
/-! # Gyre's engine on real links

The parties run key generation and signing in one committee, as in `Gyre.Engine`, but nothing reaches them except through the
adversary. Points come from streams and items, batch keys travel under masks from KEM links, and signatures, tags and pads
are computed. One random oracle with typed inputs stands for cSHAKE256.

What stays ideal: public data stand for their digests (lists, headers, transcripts and bodies are hashed whole), a process
is named by its number in place of a nonce, and seeds are fresh draws, so that a disclosure shows the keys themselves, but not the coins of fresh
encapsulations, which the specification's seed gives.
A dealer treats itself as it treats other members. A corrupt hello is a number, which may encode its spare key and the listed
objections.

Scope: one record. Each party has one identity key and one link key, taken as authentic, so signed link keys, purposes, resharing
and a key copied from another record are out. So are progress, robust openings and the strong form. Signatures cover a one-to-one
encoding of the text, and a false `γ` in a header halts a process. -/
noncomputable section
namespace Gyre.Links
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators

abbrev Digest := Fin 64 → ZMod 256
variable {p : Setup} {π : Primitives}
/-- What a dealer sends one member: a ciphertext (to its spare key if the flag is set), the masked key, its hash and the item. -/
structure Wire (p : Setup) (π : Primitives) where (spare : Bool) (ct : π.kem.CT) (c : Key) (kappa : Digest) (item : Rows p Fq)
abbrev Wires (p : Setup) (π : Primitives) := Party p → Option (Wire p π)
structure Head (p : Setup) (π : Primitives) where (wires : Wires p π) (sigma : Fin (p.f + 1) → Ext Fq) (gamma : Ext Fq)
/-- A transcript: the dealers with their headers, and the later events. -/
structure Script (p : Setup) (π : Primitives) where (D : Finset (Party p)) (heads : Party p → Option (Head p π)) (rest : View p)
structure Label (p : Setup) (π : Primitives) where (members : Members p) (script : Script p π) (rho : Rho) (t : Vec 6 Fq)
inductive Job (p : Setup) (π : Primitives) | keygen | sign (name : Label p π) (w B : ℕ)
abbrev Batch (p : Setup) (π : Primitives) := Job p π × Members p
inductive Claim (p : Setup) (π : Primitives) | vouch (V : Script p π) | shares (V : Script p π) (v : List Fq) | vote
/-- The signed texts. Approvals and certificates are absent, and a message is excused by echoes. -/
inductive Text (p : Setup) (π : Primitives)
  | hello (n : ℕ) (job : Job p π) (ek : π.kem.EK) | head (sid : Batch p π) (h : Head p π) | objection (i : Party p)
  | claim (sid : Batch p π) (y : Claim p π)

/-- The inputs of the oracle. A key `k` at `sid, i, l` is one that dealer `i` drew for member `l`, but `pad` takes the pad key of the pair. -/
inductive In (p : Setup) (π : Primitives)
  | mask (spare : Bool) (K : Key) (ct : π.kem.CT) (sid : Batch p π) (i l : Party p) (κ : Digest)
  | kappa (k : Key) (sid : Batch p π) (i l : Party p) | stream (k : Key) (sid : Batch p π) (i l : Party p)
  | half (k : Key) (sid : Batch p π) (i l : Party p) | tag (k : Key) (sid : Batch p π) (i l : Party p) (x : Claim p π)
  | pad (k : Key) (sid : Batch p π) (V : Script p π) (G : Finset (Party p)) (v : ℕ) (i l : Party p)
  | deal (sid : Batch p π) (i : Party p) (w : Wires p π) | coin (sid : Batch p π) (V : Script p π)
abbrev In.Out : In p π → Type
  | .mask .. | .half .. | .tag .. => Key | .kappa .. => Digest | .stream .. => Rows p Fq | .pad .. => Fq
  | .deal .. | .coin .. => Ext Fq
def In.law : (x : In p π) → PMF x.Out
  | .mask .. | .half .. | .tag .. => unif Key | .kappa .. => unif Digest | .stream .. => unif (Rows p Fq) | .pad .. => unif Fq
  | .deal .. | .coin .. => unif (Ext Fq)

abbrev Sigs (p : Setup) (π : Primitives) := Party p → Option π.sig.Sig
abbrev Tags (p : Setup) := Party p → Option Key
/-- A claim comes with a tag, or with a signature that counts for every member. -/
abbrev Proofs (p : Setup) (π : Primitives) := Party p → Option (Key ⊕ π.sig.Sig)
/-- The number after a move's name is the process that acts. `status` shows where a process stands.
In `parts`, `groups` stands for a list of one entry for each value of the round, which the adversary writes out: `none` asks for nothing and gets 0,
places past the round are not read, and the move may be repeated. -/
inductive Move (p : Setup) (π : Primitives)
  | enrol (i : Party p) (vk : π.sig.PK) (ek : π.kem.EK) | start (i : Party p) (job : Job p π)
  | deal (n : ℕ) (M : Members p) (spares : Party p → π.kem.EK) (hellos objections : Sigs p π)
  | test (n : ℕ) (D : Finset (Party p)) (h : Party p → Option (Head p π)) (s : Sigs p π) (answers : Party p → Option (π.kem.CT × Key))
  | answer (n : ℕ) (l : Party p) (s : π.sig.Sig)
  | parts (n : ℕ) (groups : ℕ → Option (Finset (Party p))) | sums (n : ℕ) (o : List Fq) | coin (n : ℕ)
  | vouch (n : ℕ) | pass (n : ℕ) (τ : Proofs p π) | release (n : ℕ) | take (n : ℕ) (P : List (Poly p)) (τ : Proofs p π)
  | message (n : ℕ) (m : Bytes) | vote (n : ℕ) | disclose (n : ℕ) (τ : Proofs p π) | attest (n : ℕ) (y : Claim p π) | status (n : ℕ)
/-- What a process sends. -/
structure Sent (p : Setup) (π : Primitives) where
  (values : List Fq := []) (keys : List Key := []) (tags : Tags p := fun _ => none) (sigs : Sigs p π := fun _ => none)
  (head : Option (Head p π) := none) (ek : Option π.kem.EK := none) (ct : Option π.kem.CT := none)
  (script : Option (Script p π) := none) (halted : Bool := false) (names : List (Label p π) := [])
/-- It calls the oracle and drives the processes, and returns the name of a stored key, a message and a signature. -/
abbrev Adversary (p : Setup) (π : Primitives) :=
  Public p.N π → Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) (Label p π × Bytes × Sig)

/-- A process. `out` holds the keys that it drew, `keys` those that it accepted, and `fresh` the keys of its fresh encapsulations. -/
structure Proc (p : Setup) (π : Primitives) where
  (party : Party p) (job : Job p π) (spare : π.kem.EK × π.kem.DK) (members : Option (Members p × (Party p → π.kem.EK)))
  (out : Party p → Key) (own : Option (Head p π)) (fresh : List Key) (objected : Finset (Party p))
  (keys : Party p → Option Key) (points : Party p → Rows p Fq) (script : Option (Script p π)) (halted : Bool) (said : List (Claim p π))
/-- `first` lists each opening after a lock at its first release, with the count of attempts that begin there. -/
structure State (p : Setup) (π : Primitives) where
  (procs : List (Proc p π)) (disk : List (Party p × Label p π × Vec 5 Fq)) (first : List (Batch p π × Script p π × ℕ))
def State.stored (s : State p π) (i : Party p) (name : Label p π) : Option (Vec 5 Fq) :=
  (s.disk.find? fun x => x.1 = i ∧ x.2.1 = name).map (·.2.2)
def Script.push (V : Script p π) (e : Event p) : Script p π := { V with rest := V.rest ++ [e] }
/-- The `f + 1` listed members after `i`, in cyclic order. -/
def seeded (M : Members p) (i : Party p) : List (Party p) :=
  (((List.finRange p.N).rotate (i.val + 1)).filter fun l => (M l).isSome).take (p.f + 1)
/-- The polynomial through the streams of the seeded members. -/
def through (M : Members p) (i : Party p) (s : Party p → Fq) : Poly p := epsilon fun c : Poly p => ∀ l ∈ seeded M i, c.at l = s l
/-- The task of a job, as far as programs and sizes read it: the key, and no header. -/
def Job.task : Job p π → Task p | .keygen => .keygen | .sign a w B => .sign ⟨a.members, [], a.rho, a.t⟩ w B
/-- The rows of a dealing in the batch. -/
def Batch.rows (sid : Batch p π) : ℕ := rowsOf (sid.1.task, sid.2)

variable (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- Where a process stands, and whether it has locked. -/
def place (s : State p π) (x : Proc p π) : Plan Fq × Bool := match x.script, x.members with
  | some V, some M =>
    let s1 := match x.job with | .sign name .. => (s.stored x.party name).getD 0 | _ => 0
    (program Γ H E (size (x.job.task, M.1) V.D) s1 (tape V.D x.points) x.job.task).run V.rest
  | _, _ => (.stop, false)

/-- The code of the parties calls the service and the oracle. -/
abbrev Code (p : Setup) (π : Primitives) := Prog (Service p.N π ⊕ In p π) (Two Service.Reply In.Out)
def use (x : Service p.N π) : Code p π x.Reply := call (R := Two Service.Reply In.Out) (.inl x)
def ask (x : In p π) : Code p π x.Out := call (R := Two Service.Reply In.Out) (.inr x)
def signedBy (i : Party p) (m : Text p π) (s : Option π.sig.Sig) : Code p π Prop := s.elim (pure False) fun s => use (.verify i (enc m) s)
/-- The tags of `x` on a claim, under the keys that it accepted. -/
def tagsOn (x : Proc p π) (sid : Batch p π) (y : Claim p π) : Code p π (Tags p) :=
  each p.N fun l => (x.keys l).elim (pure none) fun k => some <$> ask (.tag k sid l x.party y)
/-- The listed members `i` that prove the claim `y i`, by a tag under the key that `x` drew for them or by a signature. -/
def valid (x : Proc p π) (sid : Batch p π) (y : Party p → Claim p π) (τ : Proofs p π) : Code p π (Finset (Party p)) :=
  (fun v => univ.filter fun i => (sid.2 i).isSome ∧ v i) <$> each p.N fun i => match τ i with
    | some (.inl a) => (fun (b : Key) => a = b) <$> ask (.tag (x.out i) sid x.party i (y i))
    | some (.inr s) => signedBy enc i (.claim sid (y i)) (some s)
    | none => pure False
/-- A part: the weighted local value, and pads under the keys of the pairs. -/
def part (x : Proc p π) (sid : Batch p π) (V : Script p π) (G : Finset (Party p)) (v : ℕ) (a : Fq) : Code p π Fq :=
  let j := x.party
  (G.erase j).toList.foldlM (fun a i => do
    let k : Key := (← ask (.half (x.out i) sid j i)) + (← ask (.half ((x.keys i).getD 0) sid i j))
    let y : Fq ← ask (.pad k sid V G v (min i j) (max i j))
    pure (if j < i then a + y else a - y)) (weight G j * a)
/-- A key under the mask of an encapsulation. -/
def masked (spare : Bool) (c : π.kem.CT × Key) (sid : Batch p π) (i l : Party p) (κ : Digest) (k : Key) : Code p π Key :=
  (fun (m : Key) => k + m) <$> ask (.mask spare c.2 c.1 sid i l κ)

/-- The check of a list. It gives an encapsulation for each member, to its spare key if it has objected. -/
def checkList (n : ℕ) (x : Proc p π) (M : Members p) (spares : Party p → π.kem.EK) (hellos objections : Sigs p π) :
    Code p π (Option (Party p → Option (Bool × π.kem.CT × Key))) := do
  let j := x.party
  let ok ← each p.N fun i => (M i).elim (pure True) fun m => signedBy enc i (.hello m x.job (spares i)) (hellos i)
  let objects ← each p.N fun l => signedBy enc l (.objection j) (objections l)
  let links ← each p.N fun l => if objects l then some <$> closed (π.kem.encaps (spares l)) else use (.link j l)
  pure (if x.members = none ∧ M j = some n ∧ p.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ p.T + p.f ∧ (∀ i, ok i) ∧
    ∀ l, (M l).isSome → (links l).isSome then some fun l => (M l).bind fun _ => (links l).map (decide (objects l), ·) else none)
/-- The header for the keys `k`, their hashes, the items and `Σ` as a function of `γ`, with its signature. -/
def publish (x : Proc p π) (M : Members p) (spares : Party p → π.kem.EK) (links : Party p → Option (Bool × π.kem.CT × Key))
    (k : Party p → Key) (κ : Party p → Digest) (item : Party p → Rows p Fq) (gamma : Wires p π → Code p π (Ext Fq))
    (sigma : Ext Fq → Fin (p.f + 1) → Ext Fq) : Code p π (Sent p π × Proc p π) := do
  let j := x.party; let sid : Batch p π := (x.job, M)
  let w ← each p.N fun l => (links l).elim (pure none) fun e =>
    (fun m => some ⟨e.1, e.2.1, m, κ l, item l⟩) <$> masked e.1 e.2 sid j l (κ l) (k l)
  let γ ← gamma w
  let h : Head p π := ⟨w, sigma γ, γ⟩
  let σ ← use (.sign j (enc (.head sid h)))
  let fresh := (List.finRange p.N).filterMap fun l => (links l).bind fun e => if e.1 then some e.2.2 else none
  pure ({ head := some h, sigs := fun _ => σ }, { x with members := some (M, spares), out := k, own := some h, fresh })
/-- Dealing: the streams of the seeded members fix the polynomials. -/
def deal (n : ℕ) (x : Proc p π) (M : Members p) (spares : Party p → π.kem.EK) (hellos objections : Sigs p π) :
    Code p π (Sent p π × Proc p π) := do
  let j := x.party; let sid : Batch p π := (x.job, M)
  let some links ← checkList enc n x M spares hellos objections | pure ({}, x)
  let k ← sample (unif (Party p → Key))
  let κ ← each p.N fun l => ask (.kappa (k l) sid j l)
  let s ← each p.N fun l => trim sid.rows <$> ask (.stream (k l) sid j l)
  let c : Rows p (Poly p) := fun t => through M j (s · t)
  publish enc x M spares links k κ (fun l t => (c t).at l - s l t) (fun w => ask (.deal sid j w)) fun γ => (header sid.rows c γ).sigma
/-- The key that member `x` unmasks from dealer `i`, if its hash fits. An answer counts only after an objection. -/
def unmask (x : Proc p π) (sid : Batch p π) (i : Party p) (w : Wire p π) (a : Option (π.kem.CT × Key)) : Code p π (Option Key) := do
  let (ct, c) := if i ∈ x.objected then a.getD (w.ct, w.c) else (w.ct, w.c)
  let spare : Bool := w.spare ∨ (i ∈ x.objected ∧ a.isSome)
  let K ← if spare then pure (π.opens x.spare.2 ct) else use (.decaps x.party ct)
  let k : Key := c - (← ask (.mask spare K ct sid i x.party w.kappa))
  pure (if (← ask (.kappa k sid i x.party)) = w.kappa then some k else none)
/-- The test. A false signature changes nothing, a key that fails on a link gives an objection, and any other failure halts, also a false set of dealers, a
missing or surplus header, a missing wire or a false own header, where the specification refuses the delivery. -/
def test (x : Proc p π) (sid : Batch p π) (D : Finset (Party p)) (h : Party p → Option (Head p π)) (s : Sigs p π)
    (answers : Party p → Option (π.kem.CT × Key)) : Code p π (Sent p π × Proc p π) := do
  let j := x.party
  let wire (i : Party p) := (h i).bind (·.wires j)
  let signed ← each p.N fun i => (h i).elim (pure True) fun k => signedBy enc i (.head sid k) (s i)
  if ∃ i, ¬ signed i then return ({}, x)
  let ok ← each p.N fun i => (h i).elim (pure (i ∉ D)) fun k => do
    pure (i ∈ D ∧ (sid.2 i).isSome ∧ (wire i).isSome ∧ k.gamma = (← ask (.deal sid i k.wires)))
  if ¬ (j ∈ D ∧ p.T ≤ #D ∧ h j = x.own ∧ ∀ i, ok i) then return ({}, { x with halted := true })
  let keys ← each p.N fun i => (wire i).elim (pure none) fun w => unmask x sid i w (answers i)
  let late : Finset (Party p) := {i | keys i = none ∧ ∃ w ∈ wire i, ¬ w.spare ∧ ¬ (i ∈ x.objected ∧ (answers i).isSome)}
  if late.Nonempty then
    let σ ← each p.N fun i => if i ∈ late then use (.sign j (enc (.objection i))) else pure none
    return ({ sigs := σ }, { x with objected := x.objected ∪ late })
  let points ← each p.N fun i => match keys i, wire i with
    | some k, some w => (fun (v : Rows p Fq) => trim sid.rows v + w.item) <$> ask (.stream k sid i j)
    | _, _ => pure 0
  pure ({}, if ∀ i ∈ D, (keys i).isSome ∧ ∀ k ∈ h i, ∑ e, point j ^ e.val • k.sigma e = total k.gamma (points i)
    then { x with keys, points, script := some ⟨D, h, []⟩ } else { x with keys, halted := true })

/-- One step of process `n`, which has joined the batch `sid`. A step that the rules refuse changes nothing. -/
def step (n : ℕ) (x : Proc p π) (sid : Batch p π) (spares : Party p → π.kem.EK) (mv : Move p π) (s : State p π) :
    Code p π (Sent p π × State p π) :=
  let j := x.party
  let (c, locked) := place Γ H E s x
  let put (y : Proc p π) : State p π := { s with procs := s.procs.set n y }
  let say (y : Proc p π) (z : Claim p π) : Proc p π := { y with said := z :: y.said }
  match mv with
  | .answer _ l t => (x.own.bind (·.wires l)).elim (pure ({}, s)) fun w => do
    if ¬ (← signedBy enc l (.objection j) (some t)) then return ({}, s)
    let e ← closed (π.kem.encaps (spares l))
    pure ({ ct := some e.1, keys := [← masked true e sid j l w.kappa (x.out l)] }, put { x with fresh := e.2 :: x.fresh })
  | .attest _ y => if y ∈ x.said then (fun σ => ({ sigs := fun _ => σ }, s)) <$> use (.sign j (enc (.claim sid y))) else pure ({}, s)
  | .vote _ => if locked then pure ({}, s) else
      (fun τ => ({ tags := τ }, put (say { x with halted := true } .vote))) <$> tagsOn x sid .vote
  | .disclose _ τ => (fun A => if .vote ∈ x.said ∧ p.T ≤ #(insert j A) then ({ keys := List.ofFn x.out ++ x.fresh }, s) else ({}, s)) <$>
      valid enc x sid (fun _ => .vote) τ
  | .test _ D h t a => if x.halted ∨ x.script.isSome then pure ({}, s) else (fun y => (y.1, put y.2)) <$> test enc x sid D h t a
  | mv => match x.halted, x.script with
    | false, some V =>
      let next (e : Event p) : Proc p π := { x with script := some (V.push e) }
      let give (v : List Fq) (note : Note) (y : Proc p π) (tagged : Bool) : Code p π (Sent p π × State p π) := do
        let τ ← if tagged then tagsOn x sid (.shares V v) else pure fun _ => none
        let s' := put (say y (.shares V v))
        pure ({ values := v, tags := τ },
          if locked ∧ ¬ ∃ k, (sid, V, k) ∈ s.first then { s' with first := (sid, V, note.length) :: s.first } else s')
      match mv, c with
      | .parts _ g, .sum v _ => if ∀ i < v.length, ∀ G ∈ g i, G ⊆ V.D ∧ #G = 2 * p.f + 1 then
          (fun o => ({ values := o }, s)) <$> (List.range v.length).mapM fun i =>
            match g i with | some G => if j ∈ G then part x sid V G i (v.getD i 0) else pure 0 | none => pure 0
        else pure ({}, s)
      | .sums _ o, .sum v _ => pure ({}, if o.length = v.length then put (next (.sums o)) else s)
      | .coin _, .coin _ => (fun r => ({}, put (next (.coin r)))) <$> ask (.coin sid V)
      | .vouch _, .echo _ => (fun τ => ({ tags := τ }, put (say x (.vouch V)))) <$> tagsOn x sid (.vouch V)
      | .pass _ τ, .echo _ => (fun A => ({}, if .vouch V ∈ x.said ∧ p.T ≤ #(insert j A) then put (next .echoed) else s)) <$>
          valid enc x sid (fun _ => .vouch V) τ
      | .message _ m, .ask _ => pure ({}, put (next (.message m)))
      | .release _, .show v note _ => give v note x true
      | .release _, .tell v _ => give v [] (next .told) false
      | .take _ P τ, .show v _ k => do
        let y (i : Party p) : Claim p π := .shares V (P.map (·.at i))
        let A ← valid enc x sid y τ
        let o := P.map (· 0)
        pure ({}, if P.length = v.length ∧ y j ∈ x.said ∧ 2 * p.f + 1 ≤ #(insert j A) then
          match k o with
          | .store rho t s1 => { put (next (.shown o)) with disk := s.disk ++ [(j, ⟨sid.2, V.push (.shown o), rho, t⟩, s1)] }
          | _ => put (next (.shown o))
        else s)
      | _, _ => pure ({}, s)
    | _, _ => pure ({}, s)
def Move.proc : Move p π → ℕ
  | .deal n .. | .test n .. | .answer n .. | .parts n _ | .sums n _ | .coin n | .vouch n | .pass n _ | .release n | .take n ..
  | .message n _ | .vote n | .disclose n _ | .attest n _ | .status n => n
  | _ => 0
/-- A move of a process. -/
def drive (mv : Move p π) (s : State p π) : Code p π (Sent p π × State p π) := match mv, s.procs[mv.proc]? with
  | .enrol i vk ek, _ => (fun _ => ({}, s)) <$> use (.enrol i vk ek)
  | .start i job, _ =>
    let holds : Prop := match job with | .keygen => True | .sign name .. => (s.stored i name).isSome
    if i ∉ p.C ∧ s.procs.length < p.procs ∧ holds then do
      let e ← closed π.kem.keygen
      let σ ← use (.sign i (enc (.hello s.procs.length job e.1)))
      pure ({ ek := some e.1, sigs := fun _ => σ },
        { s with procs := s.procs ++ [⟨i, job, e, none, 0, none, [], ∅, fun _ => none, 0, none, false, []⟩] })
    else pure ({}, s)
  | .deal n M e a b, some x => (fun y => (y.1, { s with procs := s.procs.set n y.2 })) <$> deal enc n x M e a b
  | .status _, some x => pure ({ script := x.script, halted := x.halted, names := (s.disk.filter (·.1 = x.party)).map (·.2.1) }, s)
  | mv, some x => x.members.elim (pure ({}, s)) fun M => step enc Γ H E mv.proc x (x.job, M.1) M.2 mv s
  | _, none => pure ({}, s)
def answer : (x : In p π ⊕ Move p π) → State p π → Code p π (Two In.Out (fun _ => Sent p π) x × State p π)
  | .inl x, s => (·, s) <$> ask x
  | .inr mv, s => drive enc Γ H E mv s

/-! ## The game -/
def State.born (s : State p π) : List (Members p) :=
  (s.first.reverse.filterMap fun x => match x.1.1 with | .keygen => some x.1.2 | _ => none).eraseDups
/-- Enough members echoed the message at one place of one batch under this name. Corrupt parties count. -/
def State.Excused (s : State p π) (name : Label p π) (m : Bytes) : Prop := ∃ w B M V, p.T ≤ #p.C + #{j | ∃ x ∈ s.procs,
  x.party = j ∧ x.job = .sign name w B ∧ x.members.map (·.1) = some M ∧ .vouch (Script.push V (.message m)) ∈ x.said}
/-- The parties and the adversary as one client of the service. The rule for winning is that of `Gyre.Engine.game`. -/
def client (NG N : ℕ) (𝒜 : Adversary p π) : Client p.N π := fun keys => do
  let ((name, m, σ), s) ← aside In.law ((𝒜 keys).serve (answer enc Γ H E) ⟨[], [], []⟩)
  pure ((← closed (accepts (fun x => (pure (H x) : Prog Empty Nil Out)) 55 (.of (name.rho, E name.rho) name.t) m σ)) ∧
    (∃ i, (s.stored i name).isSome) ∧ ¬ s.Excused name m ∧ s.born.length ≤ NG ∧ (s.first.map (·.2.2)).sum ≤ N)
end Gyre.Links
