import Gyre.Party.Many.Statement.Game
import Gyre.Records.Statement.Typed
import Gyre.Party.Bridge.Statement.Drawn
/-! # The game on bytes with drawn secrets

The game of `Gyre.Party.Many.Statement.Game`, where each value that the code derives from a secret seed is a fresh draw: link keys, and for each of
them the coins of its links by the digest of the other key, at the start, a spare key and a nonce at each join, keys, coins and a seed when a member
deals, and the coins of each signature by its digest, afresh for each move. The member holds no seed: the game shows it at disclosure, and then
it opens the keys and coins that it stands for. The adversary also wins if two processes deal under one name of a batch and one number. -/
noncomputable section
namespace Gyre.Party.Many
open Common Classical Finset
open Gyre.Engine (Setup)
open Gyre.Party.Bridge (Seed32 prims)
open Gyre.Party.Drawn (Wallet inset)

/-- The primitives of the code, with the cap on link keys and the seats of the largest committee. -/
def primitives (p : Setup) (κ : Fixed) (K : ℕ) : Records.Primitives := { prims κ with slots := K, seats := p.T }
/-- The seeds of link keys, and the coins of links by the digest of the other key. -/
structure Vault (K : ℕ) where (kem : Fin K → Seed) (coins : Fin K → Seed → Seed32)
variable {p : Setup} (κ : Fixed) (K : ℕ) (ids : Fin p.N → Seed) (g : Table)
/-- The party with number `i` in a record. -/
def party (pub : Fin p.N → Bytes) (c : Committee) (i : ℕ) : Option (Fin p.N) :=
  if i = 0 then none else Records.Typed.seat (π := primitives p κ 0) pub c.keys (i - 1)
def publics (j : Fin p.N) : Bytes := (identity κ ids j []).vk
namespace Drawn
/-- The oracles of the holder of slot `a` in the record `c`: the table, with secrets in place of values that the code derives from seeds. -/
def oracles (v : Vault K) (c : Committee) (a : ℕ) (w : Wallet p) (sign : Seed → Seed32) : Oracles :=
  let at' (f : Fin p.N → Seed32) (l : ℕ) : Bytes := List.ofFn ((party κ (publics κ ids) c l).elim 0 f)
  { Party.oracles κ g with
    linkKemSeed := fun _ => List.ofFn (Circuit.nth v.kem a), linkCoins := fun _ d => List.ofFn (Circuit.nth v.coins a fun k => d.getD k.val 0)
    nonce := fun _ _ _ => List.ofFn w.nonce, spareSeed := fun _ _ _ => List.ofFn w.spare
    hedgeSeed := fun _ _ _ => [], hedge := fun _ _ => [], batchSeed := fun _ _ _ => [], sessionSeed := fun _ _ _ => zeros 32
    dealtKey := fun _ _ _ l => at' w.keys l, spareCoins := fun _ _ _ l => at' w.coins l
    signCoins := fun _ _ _ y => List.ofFn (sign fun k => y.getD k.val 0) }
abbrev State (p : Setup) := Many.State p (Member × Wallet p) Share
/-- The keys or coins that a disclosed seed stands for, as the adversary reads them from the oracle. -/
def opened (s : State p) (l : Label) (b : Bytes) : Option Seed32 :=
  (s.procs.findSome? fun x => match x.member.1.phase with
    | .running r => if r.vote = .disclosed ∧ b.take (32 + 64 + 4) = List.ofFn x.member.2.seed ++ x.member.1.batch.sid ++ word x.member.1.me then
        (party κ (publics κ ids) x.record (number (b.drop (32 + 64 + 4)))).map fun j =>
          if l = .dealtKey then x.member.2.keys j else x.member.2.coins j
      else none
    | _ => none).filter fun _ => (l = .dealtKey ∨ l = .spareCoins) ∧ b.length = 32 + 64 + 8
def reply (s : State p) : (x : Label × Input) → x.1.Out
  | (.dealtKey, b) => (opened κ ids s .dealtKey b.1).elim (g (.dealtKey, b)) (inset (g (.dealtKey, b)))
  | (.spareCoins, b) => (opened κ ids s .spareCoins b.1).elim (g (.spareCoins, b)) (inset (g (.spareCoins, b)))
  | x => g x
variable (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (dec : Decoder) (wide : Bool) (v : Vault K)
/-- The answer to a move, as in the game of the code. An approval reads only the coins of its signature, so its oracles name no record. -/
def answer : (x : Move p) → State p → Prog Empty (fun _ => Unit) (x.Reply × State p) := fun x s =>
  let me (j : Fin p.N) : Identity := { identity κ ids j [] with coins := [] }
  let no : Except Abort Bytes × State p := (throw .outOfTurn, s)
  let O := oracles κ K ids g v; let P := Party.oracles κ g; let w₀ : Wallet p := ⟨0, 0, 0, 0, 0⟩
  match x with
  | .hash x => pure (reply κ ids g s x, s)
  | .link j c old => let u := c.purpose P
    if j ∉ p.C ∧ Formed p c ∧ (me j).vk ∈ c.keys ∧ c.parent = old.elim (zeros 64) (·.name P) ∧ (∀ o ∈ old, Formed p o ∧ o.Valid P) ∧
        s.slot j u = none ∧ s.seeds.length < K then
      (fun R => (pure (linkRecord (O c s.seeds.length w₀ R) (me j) [] u), { s with seeds := s.seeds ++ [(j, u)] })) <$> sample (unif (Seed → Seed32))
    else pure no
  | .join j c job => (s.slot j (c.purpose P)).elim (pure no) fun a =>
    let held := s.held a; let task := job.task c wide (held.map (·.held.sharing))
    if s.procs.length < p.procs ∧ Formed p c ∧ (∀ d ∈ task.target, Formed p d) ∧ job.name = held.map (·.held.sharing.name) then do
      let spare ← sample (unif Seed); let nonce ← sample (unif Seed); let R ← sample (unif (Seed → Seed32))
      let w : Wallet p := ⟨spare, nonce, 0, 0, 0⟩
      pure <| (Party.join (O c a w R) (me j) task (place κ ids j c) [] (held.map (·.held)) []).elim no fun y =>
        (pure y.2, { s with
          procs := s.procs ++ [⟨j, a, c, job, y.1, w⟩]
          leaving := if ∃ h ∈ held, ∃ d ∈ task.target, h.fit ∧ ¬ Fit κ ids d then held.toList.map (s.procs.length, ·.root) ++ s.leaving else s.leaving })
    else pure no
  | .deliver n b => if 2 ^ 62 ≤ b.length then pure no else (s.procs[n]?).elim (pure no) fun x => do
      let w ← match x.member.1.phase with
        | .hello _ => do pure { x.member.2 with keys := ← sample (unif _), coins := ← sample (unif _), seed := ← sample (unif _) }
        | _ => pure x.member.2
      let R ← sample (unif (Seed → Seed32))
      let y := x.member.1.step (O x.record x.slot w R) H E Ends (some (me x.party)) b
      let z := y.2.takeShare ((s.held x.slot).map (·.held))
      let new := (y.2.takeShare none).1.toList; let kept := z.1.filter fun h => ¬ s.had (·.sharing) x.party h.1.sharing.name
      pure (kept.elim (if y.1 = pure (6 :: zeros 32) then pure (6 :: List.ofFn w.seed) else y.1) (pure ·.2), { s with
        procs := s.procs.set n { x with member := (z.2, w) }
        disk := s.disk ++ new.map fun h => ⟨x.party, x.slot, h.1, x.record, h.1.sharing.name, Fit κ ids x.record⟩
        gone := if kept.isSome then s.gone else new.map (fun _ => s.disk.length) ++ s.gone })
  | .approve n ctx m => pure <| if 2 ^ 62 ≤ ctx.length + m.length then no else (s.procs[n]?).elim no fun x => match x.job with
    | .sign name .. => (s.stored (·.sharing) x.party name).elim no fun h => let k := h.1.held.sharing
      (pure [], { s with
        procs := s.procs.set n { x with member := (x.member.1.approve P ctx m, x.member.2) }
        approved := if ctx.length ≤ 255 then (x.party, x.record.name P, (k.rho, k.t), formatted ctx m) :: s.approved else s.approved })
    | _ => no
  | .endorse j r k m => if j ∈ p.C ∨ r.length ≠ 64 ∨ ¬ Ends k.1 ∨ 2 ^ 62 ≤ m.length then pure no else
      (fun R => (pure ((me j).sign (O ⟨0, 0, [], [], [], [], []⟩ 0 w₀ R) "gyre/approval" (P.digest 21 (r ++ keyName P k.1 k.2 ++ m))),
        { s with approved := (j, r, k, m) :: s.approved })) <$> sample (unif (Seed → Seed32))
  | .receive j c old next b n => (s.slot j (next.purpose P)).elim (pure no) fun a =>
    let task := (Job.reshare old.name next n).task c wide (some old); let i := place κ ids j next; let held := (s.held a).map (·.held)
    if b.length < 2 ^ 62 ∧ 128 ≤ b.length ∧ Formed p c ∧ Formed p next ∧ Fit κ ids c ∧ Ends old.rho ∧
        ¬ s.had (·.sharing) j (made P (b.take 64) (cut b 64 64) old.rho old.t).name then
      (fun R => match receive (O next a w₀ R) dec (me j) task i [] held b with
        | .ok y => let k := s.disk.find? (·.held.sharing = old)
          (pure y.2, { s with disk := s.disk ++ [⟨j, a, y.1, next, k.elim old.name (·.root), k.elim True (·.fit) ∧ Fit κ ids next⟩] })
        | .error e => (throw e, s)) <$> sample (unif (Seed → Seed32))
    else pure no
  | .erase j name => pure ((s.stored (·.sharing) j name).elim no fun h => (pure [], { s with gone := h.2 :: s.gone }))
def log (x : Member × Wallet p) : List (Bytes × Bytes × ℕ) := logOf x.1
/-- Two processes have dealt under one name of a batch and one number. -/
def Clash (s : State p) : Prop := ∃ n m : ℕ, n ≠ m ∧ ∃ x ∈ s.procs[n]?, ∃ y ∈ s.procs[m]?, x.member.1.me = y.member.1.me ∧
  (∀ b, x.member.1.phase ≠ .hello b) ∧ (∀ b, y.member.1.phase ≠ .hello b) ∧ x.member.1.batch.sid = y.member.1.batch.sid
/-- The game on drawn secrets, with the rule for winning of the game of the code, or a clash. -/
def game (p : Setup) (κ : Fixed) (K : ℕ) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (dec : Decoder) (wide : Bool) (NG N : ℕ)
    (𝒜 : Adversary p) : ℝ := Env.closed.Pr do
  let g ← sample (unif Table); let ids ← sample (unif (Fin p.N → Seed))
  let kem ← sample (unif (Fin K → Seed)); let coins ← sample (unif (Fin K → Seed → Seed32))
  let ((name, m, σ), s) ← (𝒜 (keys κ ids)).serve (answer κ K ids g H E Ends dec wide ⟨kem, coins⟩) ⟨[], [], [], [], [], []⟩
  if Clash s then return True
  let some h := s.disk.find? (·.held.sharing.name = name) | pure False
  let k := h.held.sharing
  pure ((← accepts (fun x => pure (H x)) 55 (.of (k.rho, E k.rho) k.t) m σ) ∧ s.Open κ ids (Party.oracles κ g) (·.sharing) log NG N h m)
/-- The terms for at most `Q` calls of the hash and `a` other moves: guesses of secrets, and collisions of secrets and of fresh bytes.
A guess of a session seed counts once for each of the 128 sizes of a record. -/
def guessed (p : Setup) (K Q a : ℕ) : ℝ := (128 * Q + p.N ^ 2) / 2 ^ 256 + ((p.N + K + 4 * a) * Q + (p.N + K) ^ 2 + 5 * a ^ 2) / 2 ^ 512
def Seeds : Prop := ∀ (p : Setup) κ K H E Ends dec wide NG N (𝒜 : Adversary p) (Q a : ℕ), p.T ≤ #p.C → a < 2 ^ 64 →
  (∀ k, (𝒜 k).Calls (· matches .hash _) Q ∧ (𝒜 k).Calls (fun x => !(x matches .hash _)) a) →
  Many.game p κ K (fun g => machine (Party.oracles κ g) H E Ends dec) wide H E NG N 𝒜 ≤ game p κ K H E Ends dec wide NG N 𝒜 + guessed p K Q a
end Drawn
end Gyre.Party.Many
