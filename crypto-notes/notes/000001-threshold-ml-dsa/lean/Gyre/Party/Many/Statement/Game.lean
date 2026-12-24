import Gyre.Party.Statement.Game
import Gyre.Party.Statement.Newcomer
/-! # The forgery game on bytes, with many records and resharing

The adversary is the coordinator, the network, every party whose identity key is not an honest one, and the callers of the honest parties. It has
them sign link keys for purposes, join tasks of key generation, signing and resharing, take shares as newcomers, approve messages and erase
shares, and it delivers any bytes. The oracles and the formats are those of `Gyre.Party`. A `Machine` runs members and newcomers.

A committee is *fit* if at most `f` of its keys are not honest. A key is protected while each committee from its first one on is fit, and until an honest
holder gives its shares in a resharing from a fit committee to an unfit one. A message is excused once `T` members of one fit committee of the key are corrupt or have
approved it for that record, where `T` is the record's threshold. Erasure takes no excuse away.

The callers keep three rules that the specification does not print. A caller stores a name once, so it remembers the names of erased shares. It signs a
link key only beside a valid old record. It uses no record with more than `p.T` members or a bound above `p.f`. Theorem 1 of proofs/gyre-joins.md carries the
bound, for classical calls and at further terms, to callers that keep none of these rules, with the caps at 128 and 63 or at lower ones that all callers share.
An approval for a record needs no share. One honest gift to an unfit committee ends
the protection of a key, and no claim says how many holders must agree before it, though a gift waits for the tags of `T` members. A share that a member
makes and its caller does not keep counts as stored and erased.

One test stands for what the claims leave out, and no party could make it: a newcomer is handed no share from an unfit committee. The game is won by
forgery alone, so no claim says that a share which a newcomer stores and signs for fits the key.
Corruption is static, link seeds are drawn, and one form of masks serves all keys. -/
noncomputable section
namespace Gyre.Party.Many
open Common Classical Finset
open Gyre.Engine (Setup)

/-- The two counts in a task that does not sign. A caller may set any values of 64 bits. The name of the task hashes their low bytes, and no step reads them. -/
abbrev Unread := Fin (2 ^ 64) × Fin (2 ^ 64)
inductive Job | keygen (n : Unread) | sign (name : Bytes) (attempts atOnce : ℕ) | reshare (name : Bytes) (target : Committee) (n : Unread)
/-- What runs members and newcomers: their states, the shares that they store, and the public calls. `log` lists what a member has sent out after its lock,
by batch, view and count of attempts, and no call reads it. `ends` holds of the seeds on which a caller can build a key. -/
structure Machine where
  (σ Held : Type) (sharing : Held → Sharing) (log : σ → List (Bytes × Bytes × ℕ)) (ends : Rho → Prop)
  (join : Identity → Task → ℕ → Bytes → Option Held → Bytes → Option (σ × Bytes))
  (step : σ → Identity → Bytes → Except Abort Bytes × σ) (approve : σ → Bytes → Bytes → σ)
  (take : σ → Option Held → Option (Held × Bytes) × σ)
  (receive : Identity → Task → ℕ → Bytes → Option Held → Bytes → Except Abort (Held × Bytes))
def Job.task (c : Committee) (wide : Bool) (held : Option Sharing) : Job → Task
  | .keygen n => ⟨.keygen, c, none, n.1, n.2, wide, none⟩
  | .sign _ B w => ⟨.sign, c, held, B, w, wide, none⟩
  | .reshare _ next n => ⟨.reshare, c, held, n.1, n.2, wide, some next⟩
def Job.name : Job → Option Bytes | .keygen _ => none | .sign a .. => some a | .reshare a .. => some a
abbrev Decoder := ℕ → ℕ → List (ℕ × List Fq) → Option (List (ℕ × List Fq))
/-- `Gyre.Party.Receives` with a given decoder. -/
def receive (O : Oracles) (dec : Decoder) (me : Identity) (x : Task) (j : ℕ) (link : Bytes) (held : Option Share) (b : Bytes) :
    Except Abort (Share × Bytes) := do
  let l ← gifts O me x j link held b
  let (some old, some next, some g) := (x.sharing, x.target, dec x.who.f 1280 l) | throw .tooFew
  let s := made O (b.take 64) (cut b 64 64) old.rho old.t
  let v := through ((g.take (x.who.f + 1)).map (·.1)) (g.map (·.2)) 0 1280
  pure (⟨s, next.name O, j, x.wide, (v.getD · 0), link⟩, me.sign O "gyre/stored" (O.digest 25 (s.name ++ next.name O)))
/-- The view at which a member of a resharing gave its shares, with the count 0. The gift ends its program, after the lock. It counts also
if a later message of the same delivery takes the place of the reply. -/
def gifted (x : Member) : List (Bytes × ℕ) := match x.phase with
  | .running r => if x.task.kind = .reshare ∧ r.locked ∧ r.plan = .stop then [(r.view, 0)] else []
  | _ => []
/-- The gift and the openings of a member, each with the batch. -/
def logOf (x : Member) : List (Bytes × Bytes × ℕ) := (gifted x ++ x.log).map (x.batch.sid, ·)
/-- The specification as a machine. -/
def machine (O : Oracles) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (dec : Decoder) : Machine where
  σ := Member
  Held := Share
  sharing := (·.sharing)
  log := logOf
  ends := Ends
  join := join O
  step x me := x.step O H E Ends (some me)
  approve x := x.approve O
  take x := x.takeShare
  receive := receive O dec

/-- Honest parties go by their place among all parties. `link` gives a signed link key for the purpose of `c`, whose parent is the name of `old`.
`endorse` signs an approval for the name of a record and a key that the caller gives. -/
inductive Move (p : Setup)
  | hash (x : Label × Input) | link (j : Fin p.N) (c : Committee) (old : Option Committee) | join (j : Fin p.N) (c : Committee) (job : Job)
  | deliver (n : ℕ) (b : Bytes) | approve (n : ℕ) (context message : Bytes) | endorse (j : Fin p.N) (record : Bytes) (key : Rho × Vec 6 Fq) (m : Bytes)
  | receive (j : Fin p.N) (c : Committee) (old : Sharing) (next : Committee) (b : Bytes) (n : Unread) | erase (j : Fin p.N) (name : Bytes)
abbrev Move.Reply {p : Setup} : Move p → Type | .hash x => x.1.Out | _ => Except Abort Bytes
/-- It gets the identity keys, and returns the name of a stored sharing, a formatted message and a signature. -/
abbrev Adversary (p : Setup) := (Fin p.N → Bytes) → Prog (Move p) Move.Reply (Bytes × Bytes × Sig)
/-- A share with its link seed's place, its record, the first name of its key, and whether each committee from there on is fit. -/
structure Entry (p : Setup) (Held : Type) where (party : Fin p.N) (slot : ℕ) (held : Held) (record : Committee) (root : Bytes) (fit : Prop)
structure Proc (p : Setup) (σ : Type) where (party : Fin p.N) (slot : ℕ) (record : Committee) (job : Job) (member : σ)
/-- `seeds` lists the party and purpose of each link seed in use, `disk` all shares ever stored, and `gone` the places of those erased. `leaving` lists the processes that
would move a key from a fit committee to an unfit one, each with the first name of the key. -/
structure State (p : Setup) (σ Held : Type) where
  (seeds : List (Fin p.N × Bytes)) (procs : List (Proc p σ)) (disk : List (Entry p Held)) (gone : List ℕ)
  (approved : List (Fin p.N × Bytes × (Rho × Vec 6 Fq) × Bytes)) (leaving : List (ℕ × Bytes))
variable {p : Setup} {σ Held : Type}
/-- The share that lies under a link seed now. -/
def State.held (s : State p σ Held) (a : ℕ) : Option (Entry p Held) :=
  (s.disk.zipIdx.find? fun x => x.1.slot = a ∧ x.2 ∉ s.gone).map (·.1)
def State.stored (s : State p σ Held) (sharing : Held → Sharing) (j : Fin p.N) (name : Bytes) : Option (Entry p Held × ℕ) :=
  s.disk.zipIdx.find? fun x => x.1.party = j ∧ (sharing x.1.held).name = name ∧ x.2 ∉ s.gone
/-- The party has stored a share under this name, and may have erased it since. -/
def State.had (s : State p σ Held) (sharing : Held → Sharing) (j : Fin p.N) (name : Bytes) : Prop :=
  ∃ h ∈ s.disk, h.party = j ∧ (sharing h.held).name = name
def State.slot (s : State p σ Held) (j : Fin p.N) (u : Bytes) : Option ℕ := s.seeds.idxOf? (j, u)
variable (κ : Fixed) (K : ℕ) (ids : Fin p.N → Seed)
def identity (j : Fin p.N) (fresh : Bytes) : Identity :=
  let s := List.ofFn (ids j); let k := κ.keygen (s.take 32)
  ⟨k.1, k.2, s.drop 32, fresh⟩
/-- The places of keys that are not honest. -/
def foreign (c : Committee) : ℕ := c.keys.countP fun k => ∀ j ∉ p.C, (identity κ ids j []).vk ≠ k
def Fit (c : Committee) : Prop := foreign κ ids c ≤ c.f
def place (j : Fin p.N) (c : Committee) : ℕ := c.keys.idxOf (identity κ ids j []).vk + 1
/-- The sizes of the fields of a purpose, and the caps of the setup: at most `p.T` members and a bound of at most `p.f`. -/
def Formed (p : Setup) (c : Committee) : Prop := c.label.length = 32 ∧ c.origin.length = 64 ∧ c.parent.length = 64 ∧ c.f < 256 ∧ c.T < 256 ∧
  c.keys.length ≤ 128 ∧ (∀ k ∈ c.keys, k.length = 2592) ∧ c.keys.length ≤ p.T ∧ c.f ≤ p.f
variable (g : Table) (M : Machine) (links : Fin K → Seed) (wide : Bool)
/-- The answer to a move. A delivery to a member or a newcomer, or a message with its context, is refused at `2^62` bytes or more. Fresh bytes are drawn for
each process and each signature of a caller. -/
def answer : (x : Move p) → State p M.σ M.Held → Prog Empty (fun _ => Unit) (x.Reply × State p M.σ M.Held) := fun x s =>
  let O := oracles κ g; let me := identity κ ids; let link (a : ℕ) := List.ofFn (Circuit.nth links a)
  let no : Except Abort Bytes × State p M.σ M.Held := (throw .outOfTurn, s)
  match x with
  | .hash x => pure (g x, s)
  | .link j c old => let u := c.purpose O
    if j ∉ p.C ∧ Formed p c ∧ (me j []).vk ∈ c.keys ∧ c.parent = old.elim (zeros 64) (·.name O) ∧ (∀ o ∈ old, Formed p o ∧ o.Valid O) ∧
        s.slot j u = none ∧ s.seeds.length < K then
      (fun v => (pure (linkRecord O (me j (List.ofFn v)) (link s.seeds.length) u), { s with seeds := s.seeds ++ [(j, u)] })) <$> sample (unif Seed)
    else pure no
  | .join j c job => (s.slot j (c.purpose O)).elim (pure no) fun a =>
    let held := s.held a; let task := job.task c wide (held.map (M.sharing ·.held))
    if s.procs.length < p.procs ∧ Formed p c ∧ (∀ d ∈ task.target, Formed p d) ∧ job.name = held.map (fun h => (M.sharing h.held).name) then
      (fun v => (M.join (me j []) task (place κ ids j c) (link a) (held.map (·.held)) (List.ofFn v)).elim no fun y =>
        (pure y.2, { s with
          procs := s.procs ++ [⟨j, a, c, job, y.1⟩]
          leaving := if ∃ h ∈ held, ∃ d ∈ task.target, h.fit ∧ ¬ Fit κ ids d then held.toList.map (s.procs.length, ·.root) ++ s.leaving else s.leaving })) <$> sample (unif Seed)
    else pure no
  | .deliver n b => pure <| if 2 ^ 62 ≤ b.length then no else (s.procs[n]?).elim no fun x =>
      let y := M.step x.member (me x.party []) b; let z := M.take y.2 ((s.held x.slot).map (·.held))
      let new := (M.take y.2 none).1.toList; let kept := z.1.filter fun h => ¬ s.had M.sharing x.party (M.sharing h.1).name
      (kept.elim y.1 (pure ·.2), { s with
        procs := s.procs.set n { x with member := z.2 }
        disk := s.disk ++ new.map fun h => ⟨x.party, x.slot, h.1, x.record, (M.sharing h.1).name, Fit κ ids x.record⟩
        gone := if kept.isSome then s.gone else new.map (fun _ => s.disk.length) ++ s.gone })
  | .approve n ctx m => pure <| if 2 ^ 62 ≤ ctx.length + m.length then no else (s.procs[n]?).elim no fun x => match x.job with
    | .sign name .. => (s.stored M.sharing x.party name).elim no fun h => let k := M.sharing h.1.held
      (pure [], { s with
        procs := s.procs.set n { x with member := M.approve x.member ctx m }
        approved := if ctx.length ≤ 255 then (x.party, x.record.name O, (k.rho, k.t), formatted ctx m) :: s.approved else s.approved })
    | _ => no
  | .endorse j r k m => if j ∈ p.C ∨ r.length ≠ 64 ∨ ¬ M.ends k.1 ∨ 2 ^ 62 ≤ m.length then pure no else
      (fun v => (pure ((me j (List.ofFn v)).sign O "gyre/approval" (O.digest 21 (r ++ keyName O k.1 k.2 ++ m))),
        { s with approved := (j, r, k, m) :: s.approved })) <$> sample (unif Seed)
  | .receive j c old next b n => (s.slot j (next.purpose O)).elim (pure no) fun a =>
    let task := (Job.reshare old.name next n).task c wide (some old); let i := place κ ids j next; let held := (s.held a).map (·.held)
    if b.length < 2 ^ 62 ∧ 128 ≤ b.length ∧ Formed p c ∧ Formed p next ∧ Fit κ ids c ∧ M.ends old.rho ∧
        ¬ s.had M.sharing j (made O (b.take 64) (cut b 64 64) old.rho old.t).name then
      (fun v => match M.receive (me j (List.ofFn v)) task i (link a) held b with
        | .ok y => let k := s.disk.find? fun h => M.sharing h.held = old
          (pure y.2, { s with disk := s.disk ++ [⟨j, a, y.1, next, k.elim old.name (·.root), k.elim True (·.fit) ∧ Fit κ ids next⟩] })
        | .error e => (throw e, s)) <$> sample (unif Seed)
    else pure no
  | .erase j name => pure ((s.stored M.sharing j name).elim no fun h => (pure [], { s with gone := h.2 :: s.gone }))
/-- The openings and gifts after a lock, once for each job, batch and view, and the batches of key generation among them. -/
def State.opened (s : State p σ Held) (log : σ → List (Bytes × Bytes × ℕ)) : List (Job × Bytes × Bytes × ℕ) :=
  (s.procs.flatMap fun x => (log x.member).map (x.job, ·)).dedup
def State.born (s : State p σ Held) (log : σ → List (Bytes × Bytes × ℕ)) : List Bytes :=
  ((s.opened log).filterMap fun x => match x.1 with | .keygen _ => some x.2.1 | _ => none).dedup
def State.Excused (s : State p σ Held) (O : Oracles) (sharing : Held → Sharing) (root m : Bytes) : Prop := ∃ k ∈ s.disk, k.root = root ∧ k.fit ∧
  k.record.T ≤ foreign κ ids k.record + #{j | j ∉ p.C ∧ (identity κ ids j []).vk ∈ k.record.keys ∧
    (j, k.record.name O, ((sharing k.held).rho, (sharing k.held).t), m) ∈ s.approved}
/-- A process has given shares of the key with this first name from a fit committee to an unfit one. -/
def State.Broken (s : State p σ Held) (log : σ → List (Bytes × Bytes × ℕ)) (root : Bytes) : Prop :=
  ∃ n, (n, root) ∈ s.leaving ∧ ∃ x ∈ s.procs[n]?, log x.member ≠ []
/-- The rule for winning, but for the signature. -/
def State.Open (s : State p σ Held) (O : Oracles) (sharing : Held → Sharing) (log : σ → List (Bytes × Bytes × ℕ)) (NG N : ℕ)
    (h : Entry p Held) (m : Bytes) : Prop :=
  h.fit ∧ ¬ s.Broken log h.root ∧ ¬ s.Excused κ ids O sharing h.root m ∧ (s.born log).length ≤ NG ∧ ((s.opened log).map (·.2.2.2)).sum ≤ N
def keys (j : Fin p.N) : Bytes := if j ∈ p.C then [] else (identity κ ids j []).vk
/-- The adversary wins with a signature that the stock verifier accepts under a protected key that an honest party has stored, on a message
with no excuse, in a run with at most `NG` key generations and `N` attempts that opened. `K` caps the link seeds. -/
def game (p : Setup) (κ : Fixed) (K : ℕ) (machine : Table → Machine) (wide : Bool) (H : Bytes → Out) (E : Rho → Mat) (NG N : ℕ)
    (𝒜 : Adversary p) : ℝ := Env.closed.Pr do
  let g ← sample (unif Table); let ids ← sample (unif (Fin p.N → Seed)); let links ← sample (unif (Fin K → Seed))
  let M := machine g
  let ((name, m, σ), s) ← (𝒜 (keys κ ids)).serve (answer κ K ids g M links wide) ⟨[], [], [], [], [], []⟩
  let some h := s.disk.find? fun x => (M.sharing x.held).name = name | pure False
  let k := M.sharing h.held
  pure ((← accepts (fun x => pure (H x)) 55 (.of (k.rho, E k.rho) k.t) m σ) ∧ s.Open κ ids (oracles κ g) M.sharing M.log NG N h m)
end Gyre.Party.Many
