import Gyre.Party.Many.Statement.Drawn
import Gyre.Party.Many.Proof.SeedStep
import Gyre.Party.Proof.SeedTop
import Gyre.Party.Proof.SeedCouple
import Gyre.Party.Proof.SeedLaw
/-! # Seeds: a move on given draws, and the places of the table at which the code reads them -/
noncomputable section
namespace Gyre.Party.Many.Seeds
open Common Classical Finset Gyre.Party.Seeds
open Gyre.Engine (Setup)
open Gyre.Party.Bridge (Seed32)
open Gyre.Party.Drawn (Wallet)
open scoped ENNReal

abbrev Pr (p : Setup) := Many.Proc p (Member × Wallet p)
variable {p : Setup} (κ : Fixed) (K : ℕ) (g : Table) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (dec : Decoder) (wide : Bool)
  (ids : Fin p.N → Seed)

/-! ## One move of the game with drawn secrets, on given draws -/
def mine (j : Fin p.N) : Identity := { identity κ ids j [] with coins := [] }
/-- A delivery is refused. -/
def Shut {σ Held : Type} (_ : State p σ Held) (b : Bytes) : Prop := 2 ^ 62 ≤ b.length
def taskOf (s : Drawn.State p) (a : ℕ) (c : Committee) (job : Job) : Task := job.task c wide ((s.held a).map (·.held.sharing))
/-- `Drawn.answer` as a function of its draws. -/
def apply (v : Vault K) (x : Move p) (s : Drawn.State p) (e : Draw p) : Except Abort Bytes × Drawn.State p :=
  let me := mine κ ids; let R (y : Seed) := e (.sign y)
  let no : Except Abort Bytes × Drawn.State p := (throw .outOfTurn, s)
  let O := Drawn.oracles κ K ids g v; let P := Party.oracles κ g; let w₀ : Wallet p := ⟨0, 0, 0, 0, 0⟩
  match x with
  | .hash _ => no
  | .link j c old => let u := c.purpose P
    if j ∉ p.C ∧ Formed p c ∧ (me j).vk ∈ c.keys ∧ c.parent = old.elim (zeros 64) (·.name P) ∧ (∀ o ∈ old, Formed p o ∧ o.Valid P) ∧
        s.slot j u = none ∧ s.seeds.length < K then
      (pure (linkRecord (O c s.seeds.length w₀ R) (me j) [] u), { s with seeds := s.seeds ++ [(j, u)] })
    else no
  | .join j c job => (s.slot j (c.purpose P)).elim no fun a =>
    let held := s.held a; let task := taskOf wide s a c job
    if s.procs.length < p.procs ∧ Formed p c ∧ (∀ d ∈ task.target, Formed p d) ∧ job.name = held.map (·.held.sharing.name) then
      let w : Wallet p := ⟨glue (e (.spare false)) (e (.spare true)), glue (e (.nonce false)) (e (.nonce true)), 0, 0, 0⟩
      (Party.join (O c a w R) (me j) task (Many.place κ ids j c) [] (held.map (·.held)) []).elim no fun y =>
        (pure y.2, { s with
          procs := s.procs ++ [⟨j, a, c, job, y.1, w⟩]
          leaving := if ∃ h ∈ held, ∃ d ∈ task.target, h.fit ∧ ¬ Many.Fit κ ids d then held.toList.map (s.procs.length, ·.root) ++ s.leaving else s.leaving })
    else no
  | .deliver n b => if Shut s b then no else (s.procs[n]?).elim no fun x =>
      let w := if Waits x.member.1 then { x.member.2 with keys := fun l => e (.key l), coins := fun l => e (.coin l), seed := e .session } else x.member.2
      let y := x.member.1.step (O x.record x.slot w R) H E Ends (some (me x.party)) b
      let z := y.2.takeShare ((s.held x.slot).map (·.held))
      let new := (y.2.takeShare none).1.toList; let kept := z.1.filter fun h => ¬ s.had (·.sharing) x.party h.1.sharing.name
      (kept.elim (patch (List.ofFn w.seed) y.1) (pure ·.2), { s with
        procs := s.procs.set n { x with member := (z.2, w) }
        disk := s.disk ++ new.map fun h => ⟨x.party, x.slot, h.1, x.record, h.1.sharing.name, Many.Fit κ ids x.record⟩
        gone := if kept.isSome then s.gone else new.map (fun _ => s.disk.length) ++ s.gone })
  | .approve n ctx m => if 2 ^ 62 ≤ ctx.length + m.length then no else (s.procs[n]?).elim no fun x => match x.job with
    | .sign name .. => (s.stored (·.sharing) x.party name).elim no fun h => let k := h.1.held.sharing
      (pure [], { s with
        procs := s.procs.set n { x with member := (x.member.1.approve P ctx m, x.member.2) }
        approved := if ctx.length ≤ 255 then (x.party, x.record.name P, (k.rho, k.t), formatted ctx m) :: s.approved else s.approved })
    | _ => no
  | .endorse j r k m => if j ∈ p.C ∨ r.length ≠ 64 ∨ ¬ Ends k.1 ∨ 2 ^ 62 ≤ m.length then no else
      (pure ((me j).sign (O ⟨0, 0, [], [], [], [], []⟩ 0 w₀ R) "gyre/approval" (P.digest 21 (r ++ keyName P k.1 k.2 ++ m))),
        { s with approved := (j, r, k, m) :: s.approved })
  | .receive j c old next b n => (s.slot j (next.purpose P)).elim no fun a =>
    let task := (Job.reshare old.name next n).task c wide (some old); let i := Many.place κ ids j next; let held := (s.held a).map (·.held)
    if b.length < 2 ^ 62 ∧ 128 ≤ b.length ∧ Formed p c ∧ Formed p next ∧ Many.Fit κ ids c ∧ Ends old.rho ∧
        ¬ s.had (·.sharing) j (made P (b.take 64) (cut b 64 64) old.rho old.t).name then
      match receive (O next a w₀ R) dec (me j) task i [] held b with
        | .ok y => let k := s.disk.find? (·.held.sharing = old)
          (pure y.2, { s with disk := s.disk ++ [⟨j, a, y.1, next, k.elim old.name (·.root), k.elim True (·.fit) ∧ Many.Fit κ ids next⟩] })
        | .error e => (throw e, s)
    else no
  | .erase j name => (s.stored (·.sharing) j name).elim no fun h => (pure [], { s with gone := h.2 :: s.gone })
/-- The rule for winning, on a last state. -/
def Wins {σ Held : Type} (O : Oracles) (sharing : Held → Sharing) (log : σ → List (Bytes × Bytes × ℕ)) (NG N : ℕ) (y : Bytes × Bytes × Sig)
    (s : State p σ Held) : Prop := ∃ h ∈ s.disk.find? fun x => (sharing x.held).name = y.1, let k := sharing h.held
  Env.closed.law (accepts (fun x => pure (H x)) 55 (.of (k.rho, E k.rho) k.t) y.2.1 y.2.2) = .pure True ∧ s.Open κ ids O sharing log NG N h y.2.1
def Won (NG N : ℕ) (y : Bytes × Bytes × Sig) (s : Drawn.State p) : Prop := Wins κ H E ids (Party.oracles κ g) (·.sharing) Drawn.log NG N y s

/-! ## The left side: the draws are read from the table, where the code reads them -/
variable {K} in
def lk (links : Fin K → Seed) (a : ℕ) : Bytes := List.ofFn (Circuit.nth links a)
def ck (j : Fin p.N) : Bytes := (identity κ ids j []).coins ++ (Party.oracles κ g).digest 10 (identity κ ids j []).vk
/-- The number of a party in a record. -/
def numberOf (c : Committee) (l : Fin p.N) : Option ℕ := c.all.find? fun i => party κ (publics κ ids) c i = some l
variable (links : Fin K → Seed)
/-- The place of the table at which the code reads a slot in this move. `v` holds the move's fresh bytes, and `e` the values of
the slots on which the places of other slots depend. -/
def place (x : Move p) (s : Drawn.State p) (gh : Ghost) (v : Seed) (e : Draw p) : Slot p.N → Option Pt :=
  let O := Party.oracles κ g
  let signs (j : Fin p.N) (h : Bytes) (y : Seed) : Option Pt := some (.sign, inp (ck κ g ids j ++ h ++ List.ofFn y), false)
  match x with
  | .link j .. | .endorse j .. | .receive j .. => fun | .sign y => signs j (List.ofFn v) y | _ => none
  | .join j c job => fun l => (s.slot j (c.purpose O)).bind fun a => if a < K then
      let b := inp (lk links a ++ List.ofFn v ++ (taskOf wide s a c job).name O)
      match l with
      | .spare u => some (.spare, b, u) | .nonce u => some (.nonce, b, u) | .batch u => some (.batch, b, u) | .hedgeSeed u => some (.hedgeSeed, b, u)
      | .hedge u => some (.hedge, inp (List.ofFn (hsd e) ++ word 0 ++ word 0), u)
      | .sign y => signs j (List.ofFn (hdg e)) y
      | _ => none
    else none
  | .deliver n b => fun j => if Shut s b then none else (s.procs[n]?).bind fun x =>
      let c := (x.member.1.calls + 1) % 2 ^ 64; let cell (B : Batch) := B.sid ++ word x.member.1.me
      match j with
      | .hedge u => some (.hedge, inp ((gh.getD n ([], [])).2 ++ word c ++ word (c / 2 ^ 32)), u)
      | .sign y => signs x.party (List.ofFn (hdg e)) y
      | .session => (opens O x.member.1 b).map fun B => (.session, inp ((gh.getD n ([], [])).1 ++ cell B), false)
      | .key l => (opens O x.member.1 b).bind fun B => (numberOf κ ids x.record l).map fun i =>
          (.key, inp (List.ofFn (e .session) ++ cell B ++ word i), false)
      | .coin l => (opens O x.member.1 b).bind fun B => (numberOf κ ids x.record l).map fun i =>
          (.coin, inp (List.ofFn (e .session) ++ cell B ++ word i), false)
      | _ => none
  | _ => fun _ => none
/-- The draws with each placed slot read from the table: first the hedge seed, then the hedge and the session seed, then all. -/
def taken (s : Pt → Seed32) (x : Move p) (st : Drawn.State p) (gh : Ghost) (v : Seed) (e : Draw p) : Draw p :=
  let rd (d : Draw p) : Draw p := fun j => (place κ K g wide ids links x st gh v d j).elim (e j) s
  rd (rd (rd e))
def ghost (st st' : Drawn.State p) (gh : Ghost) (d : Draw p) : Ghost := if st.procs.length < st'.procs.length then
  gh ++ [(bs d, List.ofFn (hsd d))] else gh
/-- A host from its answers to the hash and to the other moves. -/
def both {σ : Type} (f : (x : Label × Input) → σ → PMF (x.1.Out × σ)) (h : Move p → σ → PMF (Except Abort Bytes × σ)) :
    (x : Move p) → σ → PMF (x.Reply × σ)
  | .hash x => f x | .link a b c => h (.link a b c) | .join a b c => h (.join a b c) | .deliver a b => h (.deliver a b)
  | .approve a b c => h (.approve a b c) | .endorse a b c d => h (.endorse a b c d) | .receive a b c d e g => h (.receive a b c d e g)
  | .erase a b => h (.erase a b)
def blank {σ Held : Type} : State p σ Held := ⟨[], [], [], [], [], []⟩
variable {K} in
/-- The link keys and the coins of links as the table gives them, and their places. -/
def vaultOf (s : Pt → Seed32) : Vault K :=
  ⟨fun a => whole s .kem (inp (List.ofFn (links a))), fun a d => s (.link, inp (List.ofFn (links a) ++ List.ofFn d), false)⟩
variable {K} in
def vaultSet : Set Pt :=
  {y | (∃ a b, y = (.kem, inp (List.ofFn (links a)), b)) ∨ ∃ a, ∃ d : Seed, y = (.link, inp (List.ofFn (links a) ++ List.ofFn d), false)}
/-- The left host on a whole table `s`. -/
def left (s : Pt → Seed32) := both (σ := Drawn.State p × Ghost) (fun x u => .pure (merge g s x, u)) fun x u =>
  (unif (Seed × Draw p)).map fun w => let d := taken κ K g wide ids links s x u.1 u.2 w.1 w.2
    let y := apply κ K g H E Ends dec wide ids (vaultOf links s) x u.1 d; (y.1, y.2, ghost u.1 y.2 u.2 d)
/-- The process and the state with other session seeds in the wallets. -/
abbrev sow (σ : Seed32) (x : Pr p) : Pr p := { x with member := (x.member.1, { x.member.2 with seed := σ }) }
def reseed (f : ℕ → Seed32) (s : Drawn.State p) : Drawn.State p := { s with procs := s.procs.mapIdx fun n => sow (f n) }
variable {K} in
/-- Two link seeds meet, or two secrets of the first moves: fresh bytes, batch seeds, hedge seeds or hedges. -/
def Twice {a : ℕ} (k : Early p a) : Prop := ¬ Function.Injective links ∨ ¬ Apart k
/-- What holds of a process between moves. -/
structure Fine (y : Pr p) : Prop where
  (fit : Fit y.member.1) (nodup : y.record.keys.Nodup) (small : y.record.keys.length ≤ 128) (me : y.member.1.me ≤ 128)
  (pos : 0 < y.record.keys.length) (cap : y.record.keys.length ≤ p.T)
end Gyre.Party.Many.Seeds
