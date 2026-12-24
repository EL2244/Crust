import Gyre.Party.Bridge.Statement.Prims
/-! # The game on bytes with drawn secrets

The game of `Gyre.Party.Statement.Game`, where each value that the code derives from a secret seed is a fresh draw, drawn where the
service of `Gyre.Keyed` draws it: link keys and the coins of all links at the start, new coins of links to corrupt keys at the record,
a spare key and a nonce at each join, keys, coins and a seed when a member deals, and the coins of each signature by its digest,
afresh for each move. The member holds no seed: the game shows it at disclosure, and then
it opens the keys and coins that it stands for. The adversary also wins if two processes of a party deal under one name of a batch.
That this game and the game of the code are close is the first layer of the bridge (`Seeds`). -/
noncomputable section
namespace Gyre.Party.Drawn
open Common Classical Finset
open Gyre.Engine (Setup)
open Gyre.Party.Bridge

/-- The secrets of a process: its spare seed and nonce from the join, and, once it deals, its keys, their coins and its seed. -/
structure Wallet (p : Setup) where (spare nonce : Seed) (keys coins : Fin p.N → Seed32) (seed : Seed32)
/-- The secrets of the parties: seeds of link keys, and the coins of the link from each party to each. -/
structure Vault (p : Setup) where (kem : Fin p.N → Seed) (coins : Fin p.N → Fin p.N → Seed32)
/-- Party number `i`, from 1. -/
def party (p : Setup) (i : ℕ) : Option (Fin p.N) := if h : 0 < i ∧ i ≤ p.N then some ⟨i - 1, by omega⟩ else none
variable {p : Setup} (κ : Fixed) (g : Table)
/-- The oracles of party `i`: the table, with secrets in place of values that the code derives from seeds. `sign` gives the
coins of each signature by the digest that it signs. -/
def oracles (c : Committee) (v : Vault p) (i : ℕ) (w : Wallet p) (sign : Seed → Seed32) : Oracles :=
  let O := Party.oracles κ g
  let byKey (d : Bytes) : Seed32 := (party p i).elim 0 fun me =>
    ((List.finRange p.N).find? fun l => d = O.digest 9 (c.linkKey (l.val + 1))).elim 0 (v.coins me)
  let at' (f : Fin p.N → Seed32) (l : ℕ) : Bytes := List.ofFn ((party p l).elim 0 f)
  { O with
    linkKemSeed := fun _ => List.ofFn ((party p i).elim 0 v.kem), linkCoins := fun _ d => List.ofFn (byKey d)
    nonce := fun _ _ _ => List.ofFn w.nonce, spareSeed := fun _ _ _ => List.ofFn w.spare
    hedgeSeed := fun _ _ _ => [], hedge := fun _ _ => [], batchSeed := fun _ _ _ => [], sessionSeed := fun _ _ _ => zeros 32
    dealtKey := fun _ _ _ l => at' w.keys l, spareCoins := fun _ _ _ l => at' w.coins l
    signCoins := fun _ _ _ y => List.ofFn (sign fun k => y.getD k.val 0) }
/-- The specification as a machine on drawn secrets. A member keeps its wallet. -/
structure Proc (p : Setup) where (party : ℕ) (job : Job) (member : Member) (wallet : Wallet p)
structure State (p : Setup) where
  (linked : List ℕ) (record : Option Committee) (procs : List (Proc p)) (disk : List (ℕ × Share))
  (approved : List (ℕ × (Rho × Vec 6 Fq) × Bytes)) (vault : Vault p)
def State.stored (s : State p) (i : ℕ) (name : Bytes) : Option Share :=
  (s.disk.find? fun x => x.1 = i ∧ x.2.sharing.name = name).map (·.2)
/-- The keys or coins that a disclosed seed stands for, as the adversary reads them from the oracle. -/
def opened (s : State p) (l : Label) (b : Bytes) : Option Seed32 :=
  (s.procs.findSome? fun x => match x.member.phase with
    | .running r => if r.vote = .disclosed ∧ b.take (32 + 64 + 4) = List.ofFn x.wallet.seed ++ x.member.batch.sid ++ word x.party then
        (party p (number (b.drop (32 + 64 + 4)))).map fun j =>
          if l = .dealtKey then x.wallet.keys j else x.wallet.coins j
      else none
    | _ => none).filter fun _ => (l = .dealtKey ∨ l = .spareCoins) ∧ b.length = 32 + 64 + 8
/-- The value `v` with its first 32 bytes replaced. -/
def inset (v : Seed) (y : Seed32) : Seed := fun k => if h : k.val < 32 then y ⟨k, h⟩ else v k
/-- The oracle as the adversary reads it. -/
def reply (s : State p) : (x : Label × Input) → x.1.Out
  | (.dealtKey, b) => (opened s .dealtKey b.1).elim (g (.dealtKey, b)) (inset (g (.dealtKey, b)))
  | (.spareCoins, b) => (opened s .spareCoins b.1).elim (g (.spareCoins, b)) (inset (g (.spareCoins, b)))
  | x => g x
variable (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (wide : Bool) (ids : Fin p.N → Seed)
/-- The answer to a move, as in the game of the code. -/
def answer : (x : Move) → State p → Prog Empty (fun _ => Unit) (x.Reply × State p) := fun x s =>
  let me (i : ℕ) (fresh : Bytes) : Identity := { identity p κ ids i fresh with coins := [] }
  let no : Except Abort Bytes × State p := (throw .outOfTurn, s)
  let O (c : Committee) (i : ℕ) (w : Wallet p) (R : Seed → Seed32) := oracles κ g c s.vault i w R
  let anyC : Committee := s.record.getD ⟨0, 0, [], [], [], [], []⟩
  match x with
  | .hash x => pure (reply g s x, s)
  | .link i purpose => if Honest p i ∧ i ∉ s.linked ∧ purpose.length < 2 ^ 62 then (fun R => (pure (linkRecord (O anyC i ⟨0, 0, 0, 0, 0⟩ R) (me i []) [] purpose),
      { s with linked := i :: s.linked })) <$> sample (unif (Seed → Seed32)) else pure no
  | .record c => if s.record = none ∧ c.keys.length = p.N ∧ c.T = p.T ∧ c.f = p.f ∧ c.label.length = 32 ∧ (c.origin.length = 64 ∧ c.parent.length = 64) ∧
      ∀ i, Honest p i → i ∈ s.linked ∧ c.keys.getD (i - 1) [] = (me i []).vk then do
        let fresh ← each p.N fun l => if l ∈ p.C then some <$> sample (unif (Fin p.N → Seed32)) else pure none
        pure (pure [], { s with record := some c, vault := { s.vault with coins := fun i l => (fresh l).elim (s.vault.coins i l) (· i) } })
      else pure no
  | .join i job => match s.record with
    | some c => if Honest p i ∧ s.procs.length < p.procs then do
        let spare ← sample (unif Seed); let nonce ← sample (unif Seed); let R ← sample (unif (Seed → Seed32))
        let w : Wallet p := ⟨spare, nonce, 0, 0, 0⟩
        let held := match job with | .keygen => (s.disk.find? (·.1 = i)).map (·.2) | .sign name .. => s.stored i name
        pure <| (Party.join (O c i w R) (me i []) (job.task c wide (held.map (·.sharing))) i [] held []).elim no fun y =>
          (pure y.2, { s with procs := s.procs ++ [⟨i, job, y.1, w⟩] })
      else pure no
    | none => pure no
  | .deliver n b => if 2 ^ 62 ≤ b.length then pure no else (s.procs[n]?).elim (pure no) fun x => do
      let w ← match x.member.phase with
        | .hello _ => do pure { x.wallet with keys := ← sample (unif _), coins := ← sample (unif _), seed := ← sample (unif _) }
        | _ => pure x.wallet
      let R ← sample (unif (Seed → Seed32))
      let y := x.member.step (O x.member.task.who x.party w R) H E Ends (some (me x.party [])) b
      let z := y.2.takeShare ((s.disk.find? (·.1 = x.party)).map (·.2))
      pure (z.1.elim (if y.1 = pure (6 :: zeros 32) then pure (6 :: List.ofFn w.seed) else y.1) (pure ·.2),
        { s with procs := s.procs.set n ⟨x.party, x.job, z.2, w⟩, disk := s.disk ++ z.1.toList.map (x.party, ·.1) })
  | .approve n ctx m => pure <| if 2 ^ 62 ≤ ctx.length + m.length then no else match s.procs[n]? with
    | some ⟨i, .sign name B w, x, wal⟩ => (s.stored i name).elim no fun h => (pure [],
      { s with procs := s.procs.set n ⟨i, .sign name B w, x.approve (O anyC i wal 0) ctx m, wal⟩
               approved := if ctx.length ≤ 255 then (i, (h.sharing.rho, h.sharing.t), formatted ctx m) :: s.approved else s.approved })
    | _ => no
  | .endorse i name m => if 2 ^ 62 ≤ m.length then pure no else (s.stored i name).elim (pure no) fun h => let k := h.sharing
      let O := O anyC i ⟨0, 0, 0, 0, 0⟩
      (fun R => (pure ((me i []).sign (O R) "gyre/approval" ((O R).digest 21 ((s.record.map (·.name (O R))).getD [] ++ keyName (O R) k.rho k.t ++ m))),
        { s with approved := (i, (k.rho, k.t), m) :: s.approved })) <$> sample (unif (Seed → Seed32))
def State.opens (s : State p) : List (Job × Bytes × Bytes × ℕ) :=
  (s.procs.flatMap fun x => (x.member.log.map (x.member.batch.sid, ·)).map (x.job, ·)).dedup
def State.born (s : State p) : List Bytes := (s.opens.filterMap fun x => match x.1 with | .keygen => some x.2.1 | _ => none).dedup
/-- Two processes of one party have dealt under one name of a batch. -/
def State.Clash (s : State p) : Prop := ∃ n m : ℕ, n ≠ m ∧ ∃ x ∈ s.procs[n]?, ∃ y ∈ s.procs[m]?, x.party = y.party ∧
  (∀ b, x.member.phase ≠ .hello b) ∧ (∀ b, y.member.phase ≠ .hello b) ∧ x.member.batch.sid = y.member.batch.sid
/-- The game on drawn secrets, with the rule for winning of the game of the code, or a clash. -/
def game (NG N : ℕ) (𝒜 : Adversary) : ℝ := Env.closed.Pr do
  let g ← sample (unif Table); let ids ← sample (unif (Fin p.N → Seed))
  let kem ← sample (unif (Fin p.N → Seed)); let coins ← sample (unif (Fin p.N → Fin p.N → Seed32))
  let ((name, m, σ), s) ← (𝒜 ((upTo p.N).map fun i => if Honest p i then (identity p κ ids i []).vk else [])).serve
    (answer κ g H E Ends wide ids) ⟨[], none, [], [], [], ⟨kem, coins⟩⟩
  if s.Clash then return True
  let some h := s.disk.find? fun x => x.2.sharing.name = name | pure False
  let k := h.2.sharing
  pure ((← accepts (fun x => pure (H x)) 55 (.of (k.rho, E k.rho) k.t) m σ) ∧
    #p.C + #{j : Fin p.N | (j.val + 1, (k.rho, k.t), m) ∈ s.approved} < p.T ∧ s.born.length ≤ NG ∧ (s.opens.map (·.2.2.2)).sum ≤ N)
/-- The terms for at most `Q` calls of the hash and `a` other moves. A call guesses one session seed (32 bytes),
or a link seed, batch seed, hedge seed, hedge or fresh string (64 bytes). The other terms are collisions of the secrets of 64 bytes and of the keys for the coins of signatures (32 bytes). -/
def guessed (p : Setup) (Q a : ℕ) : ℝ := (Q + p.N ^ 2) / 2 ^ 256 + ((p.N + 4 * a) * Q + p.N ^ 2 + 5 * a ^ 2) / 2 ^ 512
def Seeds : Prop := ∀ (p : Setup) κ H E Ends wide NG N (𝒜 : Adversary) (Q a : ℕ), p.N ≤ 128 → a < 2 ^ 64 →
  (∀ k, (𝒜 k).Calls (· matches .hash _) Q ∧ (𝒜 k).Calls (fun x => !(x matches .hash _)) a) →
  Party.game p κ (fun g => machine (Party.oracles κ g) H E Ends wide) H E NG N 𝒜 ≤ game (p := p) κ H E Ends wide NG N 𝒜 + guessed p Q a
end Gyre.Party.Drawn
