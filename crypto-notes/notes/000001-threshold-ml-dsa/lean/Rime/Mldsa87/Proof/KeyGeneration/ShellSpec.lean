import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Mldsa87.Proof.KeyGeneration.Plan
/-! # Key generation at ML-DSA-87: the forger of identity keys, and the guess of the run

The code here runs the inner game with signing under identity keys cut out as a call. It keeps the history of each run
and the list of signed messages, looks for a forgery before each step, and stops at the first one. The layer toEuf
sends the calls for signatures to a signing oracle, names rnd as the protocol draws it (or as the adversary gives it,
for other work of a seed), and outputs the forgery. The game noted answers these calls itself, and the steps split its
win by events. -/
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Keygen.Shell
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G} {α β : Type}

/-- A step up to its signature: it is done, or it asks for a signature on m in the context c with rnd and goes on by k. -/
inductive Job (L : Scheme) (β : Type) | done (b : β) | sign (c : String) (m : Dig) (rnd : Key) (k : L.Sig → β)
/-- The certification up to the view, the public values, the group identifier and the party's secret. -/
def reach (p : Description G) (i : Party G) (rs V₂ V₃ : Dig) (rho : Key) (sid : Dig) (e₃ : Party G → ThirdEntry G) (s : Party G → Dig)
    (got : Party G → List Key) (mine : Option Seed) (e : Party G → Option Seed) : Y T (Dig × Public G × Dig × Bytes) := do
  test (e i = mine ∧ ∀ j, (e j).isSome ↔ dealtBy j ≠ [])
  let pads ← (parties G).mapM fun j => (e j).elim (pure []) fun si => do
    let (di, pad) ← H (.image V₂ j si); test ((e₃ j).images.map (·.1) = some di); pure (List.ofFn pad)
  let im (C : PieceSet G) : Option (Vec 8 Fq) := do
    let j ← dealer C; let k := (dealtBy j).idxOf C
    Wide.read (Wide.xor (← (← (e₃ j).images).2[k]?) (← (← pads[j.val]?)[k]?))
  test (∀ C, (im C).isSome)
  let P : Public G := ⟨rho, sid, fun j => ((e₃ j).rootId, (e₃ j).pairIds, (e₃ j).sessionKey), fun C => (im C).getD 0⟩
  let V₄ ← view V₃ 4 fun j => .four (e j)
  let gid ← H (.group (← H (.description p)) V₄ (← H (.publicValues P)))
  let k ← if G.pairs then (others i).mapM fun j => H (.pairKey (s j)) else pure []
  let held ← (held i).mapM fun C => match dealer C with
    | some j => if j = i then H (.dealDraw rs (.seed C)) else pure ((got j).getD ((sent j i).idxOf C) 0)
    | none => failure
  pure (V₄, P, gid, flat ((← H (.dealDraw rs .root)) :: k ++ held))
/-- A step of a run as a job, with the group identifier if the step certifies and 0 otherwise. The seed is written as 0,
since inputs that hold it go to a private table. -/
def plan (p : Description G) (i : Party G) : Mldsa87.Run G → Reply G → Y T (Job G.W.identity (Message G × Option (Mldsa87.Run G)) × Dig)
  | .one sigma rs mine, .one e => do
    let pid ← H (.description p)
    test (e i = mine ∧ ∀ j, (e j).deals.length = (above j).length)
    all (parties G) fun j => all ((above j).filter (sent j · = [])) fun k => do
      test ((e j).deal j k = some (← H (.dealDigest pid j k [])))
    let V₁ ← view pid 1 fun j => .one (e j)
    let m : SecondEntry G := ⟨(G.W.kem.gen (← H (.draw sigma V₁ .kem))).1, ← H (.dealDraw rs .coin)⟩
    pure (.sign "round" (← H (.round V₁ 2 (number i) (← H (.entry (.two m))))) (← H (.draw sigma V₁ .sig))
      fun s => (.two (m, s), some (.two sigma rs V₁ e (m, s))), 0)
  | .four sigma rs V₂ V₃ rho sid e₃ s got mine, .four e => do
    let (V₄, P, gid, secret) ← reach p i rs V₂ V₃ rho sid e₃ s got mine e
    let mac ← H (.mac 0 gid (number i) secret); let b : Box := (xorBytes secret (← H (.box 0 mac)).bytes, mac)
    discard (load P i (keys (← unbox 0 gid (number i) b))); test (b.1 ≠ secret)
    pure (.sign "certify" (← H (.certify gid (number i) b)) (← H (.draw sigma V₄ .sig)) fun x => (.certification V₄ P (b, x), none), gid)
  | a, r => (fun x => (.done x, 0)) <$> a.step p 0 i r
/-- Other work of an honest seed as a job. It verifies under the public key vk and does not read the identity key pair. -/
def planAway (vk : Option G.W.identity.VK) : (x : Away G) → Y T (Job G.W.identity x.Reply)
  | .run z r => .done <$> (Away.run z r).answer 0
  | .round V k j e rnd => do pure (.sign "round" (← H (.round (← V.value) k j e)) rnd id)
  | .certify z V pub j secret tail rnd => do
    let gid ← H (.group (← z.value) V pub); let mac ← H (.mac 0 gid j secret); let pad ← H (.box 0 mac)
    pure (.sign "certify" (← H (.certify gid j (xorBytes secret pad.bytes ++ tail, mac))) rnd fun s => (mac, pad, s))
  | .reopen z V pub j b s => do
    let gid ← H (.group (← z.value) V pub); let d ← H (.certify gid j b)
    test (∃ v ∈ vk, G.W.identity.verify v (context "certify") d.bytes s); .done <$> H (.box 0 b.2)
  | .ack gid rnd => pure (.sign "ack" gid rnd id)

/-- The history of a run: its party, its run value, the value rs behind Deal, its entry of round 1, and each step that it
passed, with the group identifier at the certification. -/
structure Past (G : Setting) where
  (i : Party G) (sigma rs : Dig) (one : FirstEntry) (steps : List (Mldsa87.Run G × Reply G × Message G × Dig))
/-- An honest party, a context with a message, and a signature. -/
abbrev Forged (G : Setting) := HonestParty G × Signed × G.W.identity.Sig
/-- The records: the histories of the runs, the messages signed under each honest key, and the forgery once one is found. -/
structure Ghost (G : Setting) where (past : List (Past G)) (signed : List (Party G × Signed)) (forged : Option (Forged G))
/-- The state of the inner game with the records. -/
abbrev Now (T : Signer G) := State T × Ghost G
/-- A request for a signature: an honest party, a context with a message, and rnd. -/
abbrev Sg (G : Setting) := HonestParty G × Signed × Key
/-- A program on the signing oracle, the oracles and the private tables. -/
abbrev Full (T : Signer G) := Prog (Sg G ⊕ Ora T ⊕ Cell G) (Two (Signing G.W.identity (HonestParty G)) (Below T))
def low (p : Low T α) : Full T α := p.via fun z => call (Sum.inr z)
/-- The protocol's code p, run with the private table of party i. -/
def as (i : Party G) (p : Y T α) : Full T (Option α) := low (p.run.via (priv i))
/-- Runs a job. It goes on only with a signature that verifies, and lists the message as signed if the signer returned a
signature. -/
def Job.run (vk : Option G.W.identity.VK) (i : Party G) : Option (Job G.W.identity β) → Full T (Option β × List (Party G × Signed))
  | none => pure (none, [])
  | some (.done b) => pure (some b, [])
  | some (.sign c m rnd k) => if h : Honest i then (fun s : Option G.W.identity.Sig =>
      ((s.filter fun s => ∃ v ∈ vk, G.W.identity.verify v (context c) m.bytes s).map k, s.toList.map fun _ => (i, context c, m.bytes))) <$>
      call (Sum.inl (⟨i, h⟩, (context c, m.bytes), rnd)) else pure (none, [])
/-- The honest parties, as a list. -/
def goods (G : Setting) : List (HonestParty G) := (parties G).filterMap fun j => if h : Honest j then some ⟨j, h⟩ else none
/-- The signatures under honest keys in recovery data, with the messages on which Check verifies them. -/
def seals (p : Description G) (r : RecoveryData G) : Y T (List (Forged G)) := do
  let gid ← H (.group (← H (.description p)) r.view (← H (.publicValues r.publicValues)))
  (goods G).mapM fun j : HonestParty G => do pure (j, (context "certify", (← H (.certify gid (number j.1) (r.certifications j.1).1)).bytes), (r.certifications j.1).2)
/-- The signatures under honest keys that a call brings: in a reply of round 2, in recovery data, or with a box on another
description. -/
def brought (s : State T) : Call T → Y T (List (Forged G))
  | .step m (.two e) => match s.runs[m]? with
    | some (_, some (.two _ _ V₁ ..)) => (goods G).mapM fun j : HonestParty G => do
      pure (j, (context "round", (← H (.round V₁ 2 (number j.1) (← H (.entry (.two (e j.1).1))))).bytes), (e j.1).2)
    | _ => pure []
  | .recover _ r => s.description.elim (pure []) (seals · r)
  | .away i (.reopen z V pub j b x) => if h : Honest i then do
      pure [(⟨i, h⟩, (context "certify", (← H (.certify (← H (.group (← z.value) V pub)) j b)).bytes), x)] else pure []
  | _ => pure []
/-- The first listed signature that verifies on a message that was not signed under its key. -/
def spot (s : Now T) (l : Option (List (Forged G))) : Option (Forged G) := (l.getD []).find? fun f =>
  (∃ v ∈ s.1.vk f.1, G.W.identity.verify v f.2.1.1 f.2.1.2 f.2.2) ∧ (f.1.1, f.2.1) ∉ s.2.signed
/-- The answers once the game has stopped: an oracle call is answered, and a message is refused. -/
def refused : (x : Call T) → Full T x.Reply
  | .ora z => low (base z) | .name _ => pure () | .start _ | .step .. | .request .. | .away .. => pure none | .recover .. => pure (false, [])
/-- The answer to a message, with the records brought up to date. -/
def work' : (x : Call T) → Now T → Full T (x.Reply × Now T)
  | .start i, s => (fun r : Option (Message G) × State T => (r.1, r.2, match r.2.runs[s.1.runs.length]? with
      | some (_, some (.one sigma rs e)) => { s.2 with past := s.2.past ++ [⟨i, sigma, rs, e, []⟩] }
      | _ => s.2)) <$> low (answer₁ (.start i) s.1)
  | .step m r, s => match s.1.description, s.1.runs[m]? with
    | some p, some (i, some a) => do
      let j ← as i (plan p i a r); let o ← Job.run (s.1.vk i) i (j.map (·.1))
      let y ← o.1.elim (as i (a.spill i r)) fun x => pure (some x.1)
      pure (y, { s.1 with runs := s.1.runs.set m (i, o.1.bind (·.2)) }, { s.2 with
        signed := o.2 ++ s.2.signed
        past := o.1.elim s.2.past fun x => s.2.past.modify m fun q =>
          { q with steps := q.steps ++ [(a, r, x.1, (j.map (·.2)).getD 0)] } })
    | _, _ => pure (none, s)
  | .away i x, s => if Honest i ∧ ∀ p ∈ s.1.description, x.root ≠ some (.inl p) then do
      let o ← Job.run (s.1.vk i) i (← as i (planAway (s.1.vk i) x))
      pure (o.1, { s.1 with away := (x.root.bind Sum.getLeft?).toList ++ s.1.away }, { s.2 with signed := o.2 ++ s.2.signed })
    else pure (none, s)
  | x, s => (fun r => (r.1, r.2, s.2)) <$> low (answer₁ x s.1)
/-- An oracle call is answered. A message is first searched for a forgery, and it is refused if it brings one or if one
was found before. -/
def serve (x : Call T) (s : Now T) : Full T (x.Reply × Now T) :=
  if x.isOra ∨ s.2.forged.isSome then (·, s) <$> refused x else do
    match spot s (← low ((brought s.1 x).run.via base)) with
    | some f => (·, s.1, { s.2 with forged := f }) <$> refused x
    | none => work' x s
/-- The first state, on given identity keys of the honest parties. -/
def begin (vk : HonestParty G → G.W.identity.VK) : (Party G → Option G.W.identity.VK) × Now T :=
  let v := fun i => if h : Honest i then some (vk ⟨i, h⟩) else none
  (v, ⟨0, v, none, [], [], [], fun _ => T.empty, []⟩, ⟨[], [], none⟩)
/-- The forgery found during the game, or else in the recovery data of the adversary's output. -/
def found (f : Forgery G) (s : Now T) : Low T (Option (Forged G)) :=
  s.2.forged.elim (spot s <$> (s.1.description.elim (pure []) (seals (T := T) · f.recoveryData)).run.via base) fun x => pure (some x)
/-- The forger of identity keys. It gets the honest keys and a signing oracle, plays the inner game with oracles of its
own, and outputs the forgery that it found. The layer toSigner narrows it to one key. -/
def toEuf (T : Signer G) : ToEuf T where
  σ := Now T
  Z := Ora T ⊕ Cell G
  V := Below T
  ν := laws Ora.law Cell.law
  first vk := pure (begin vk)
  host := serve
  last f s := low (found f s)

/-- The signing oracle, from the private tables of the seeds. -/
def signer : (c : Sg G ⊕ Ora T ⊕ Cell G) → Low T (Two (Signing G.W.identity (HonestParty G)) (Below T) c)
  | .inl c => (fun x => G.W.identity.sign (G.W.identity.gen x).2 c.2.1.1 c.2.1.2 c.2.2) <$> cell (.seed c.1 .host)
  | .inr z => call z
/-- The verdict of the inner game, the group identifier that Check gives for the output's recovery data, and whether a
forgery was found. -/
structure Ending where (win : Bool) (gid : Option Dig) (forged : Bool)
/-- The ending of a run of the game, for the win c and the output f. -/
def ending (c : Win) (f : Forgery G) (s : Now T) : Low T Ending := do
  let x ← found f s; let b ← (raise ((game T c).last f s.1)).via base
  let g ← (s.1.description.elim (pure none) fun p => (check (T := T) p f.recoveryData).run).via base
  pure ⟨b, g.map (·.gid), x.isSome⟩
/-- The first step of noted: the identity keys come from the private tables of the seeds. -/
def opening (T : Signer G) : Low T ((Party G → Option G.W.identity.VK) × Now T) :=
  (fun x : Fin G.n → Key => begin fun i => (G.W.identity.gen (x i)).1) <$>
    each G.n fun i => if Honest i then cell (.seed i .host) else pure 0
/-- The game with records, won if the event E holds of the ending and the last state. -/
def noted (T : Signer G) (c : Win) (E : Ending → Now T → Prop) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  Game.on (laws Ora.law Cell.law) (V := Below T) (opening T) (fun x s => (serve x s).via signer)
    fun f s => (fun e => decide (E e s)) <$> ending c f s
/-- The 64-byte value at each input whose values must differ. -/
def mark : (z : Ora T ⊕ Cell G) → Below T z → Option Dig
  | .inl (.h (.description _)), v | .inl (.h (.other _)), v | .inl (.h (.entry _)), v | .inl (.h (.round ..)), v
  | .inl (.h (.view ..)), v | .inl (.h (.pair ..)), v | .inl (.h (.tag ..)), v | .inl (.h (.group ..)), v
  | .inl (.h (.publicValues _)), v | .inl (.h (.certify ..)), v | .inl (.h (.piece ..)), v | .inl (.h (.coin ..)), v
  | .inr (.seed _ (.mac ..)), v => some v
  | _, _ => none
/-- The inputs whose values must differ: descriptions and other first values of runs, entries, messages to sign, views,
pair values, tags, group identifiers, public values, labels of pieces, digests of coins and macs. -/
def watch : Ora T ⊕ Cell G → Bool
  | .inl (.h (.description _)) | .inl (.h (.other _)) | .inl (.h (.entry _)) | .inl (.h (.round ..)) | .inl (.h (.view ..))
  | .inl (.h (.pair ..)) | .inl (.h (.tag ..)) | .inl (.h (.group ..)) | .inl (.h (.publicValues _)) | .inl (.h (.certify ..))
  | .inl (.h (.piece ..)) | .inl (.h (.coin ..)) | .inr (.seed _ (.mac ..)) => true
  | _ => false
/-- Two runs have one nonce. -/
def Twice (s : Now T) : Prop := ¬ (s.2.past.map (·.one.nonce)).Nodup
/-- The number of run r of the party h among all runs. -/
def mineOf (r : ℕ) (s : Now T) : Option ℕ := ((List.range s.2.past.length).filter fun m => (s.2.past[m]?.map (·.i)) = some G.W.h)[r]?
/-- Run m certified the group identifier gid with the view V, the public values P and the box b. -/
def Sealed (s : Now T) (m : ℕ) (gid V : Dig) (P : Public G) (b : Box) : Prop :=
  ∃ q ∈ s.2.past[m]?, ∃ a r x, (a, r, .certification V P (b, x), gid) ∈ q.steps
/-- The event that the summand r pays for. Below qG it is a win with no forgery and no repeated nonce, under an identifier
that run r of h certified. At qG it is a repeated nonce with no forgery found during the game. -/
def Event (r : ℕ) (e : Ending) (s : Now T) : Prop := if r = G.W.qG then Twice s ∧ s.2.forged = none else
  e.win ∧ ¬ e.forged ∧ ¬ Twice s ∧ ∃ m ∈ mineOf r s, ∃ gid ∈ e.gid, ∃ V P b, Sealed s m gid V P b
/-- A win with no forgery, under an identifier that no run of h certified. -/
def Stray (e : Ending) (s : Now T) : Prop := e.win ∧ ¬ e.forged ∧ ∀ r < G.W.qG, ∀ m ∈ mineOf r s, ∀ gid ∈ e.gid, ∀ V P b, ¬ Sealed s m gid V P b
/-- The game noted, won only if also no two watched inputs that the game's own code called have one value. -/
def apart (T : Signer G) (c : Win) (E : Ending → Now T → Prop) :=
  (noted T c E).logged Call.isOra watch fun b _ l => b ∧ Apart mark l

/-- The chance in seeded is at most the sum of the price of a collision, the advantages of the forgers, and the chances of
Stray and of each Event with no collision. -/
def Charges : Prop := Outer fun {G} T c _ _ A v n => (seeded T c).chance A ≤ v.collide 1 n (1 / 2 ^ 512) +
  ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((toEuf T).run A)) + (apart T c Stray).chance A +
  ∑ r ∈ range (G.W.qG + 1), (apart T c (Event r)).chance A
/-- Stray cannot happen without a collision. -/
def Strays : Prop := ∀ G (T : Signer G) c C' ld w A, Fit T C' ld w → (apart T c Stray).chance A = 0
/-- The chance of Event r with no collision is at most that of the caller upper r at level 0 of the box. -/
def Types : Prop := ∀ G (T : Signer G) c C' ld w A r, Fit T C' ld w → r ≤ G.W.qG →
  (apart T c (Event r)).chance A ≤ (boxed C' ld 0 T c).chance ((upper C' ld T r).run A)
end Rime.Mldsa87.Keygen.Shell
