import Calls.Answers
/-! The game: committees with an honest majority and a threshold above the number of corrupt parties, their key generations, batches, online phases, resharings and disputes. The adversary is the
network and the coordinator, holds the parties that are corrupt from the start, chooses all coins of runs and clones processes. All stored shares ever
written can be loaded. -/
namespace Threshold.Moulin
open Skel hiding upd
open Classical
open E2E (Y bytesOf upd)

/-- The set-up of a party; round 1 of a key generation, of a batch, and of a resharing at an old and at a new party; the reply to
round 1; a later reply; the request for M' at a holder that approves; a step of an online phase; the end of a batch with disclosure; handed
tags; the key that ends a phase and returns its later nonces; the request at a holder that is not asked to approve; a call of a dispute. -/
inductive Entry where | make | keygen | batch | leave | join | first | step | begin | phase | close | handed | free | assist | hear
  deriving DecidableEq
/-- The blank store with parts of given lengths, the public part of a store, and the entries. -/
structure Machine (Q σ : Type) : Type 1 where
  blank : Nat → Nat → σ
  view : σ → Bytes
  exec : Entry → σ → In → Prog Q Y (List (Ev σ))

/-- Threshold of approvals, degree of the sharing, number of parties, overlap, corrupt parties. -/
structure Com where
  (T f N b : Nat)
  bad : List Nat
/-- The least size of a run; of w holders, max(least, ⌈(w + b)/2⌉) bind a request, and two such sets meet in gap parties or more. -/
def Com.least (c : Com) : Nat := max c.T (2 * c.f + 1)
def Com.gap (c : Com) (w : Nat) : Nat := 2 * max c.least ((w + c.b + 1) / 2) - w
def Com.Fit (c : Com) : Prop := 1 ≤ c.f ∧ c.f < c.T ∧ c.least ≤ c.N ∧ c.N ≤ 128 ∧ c.bad.length ≤ c.f ∧ c.f < c.b ∧ c.b ≤ c.least
/-- The number of a committee, and a party: number and index. -/
abbrev Num := Fin (2 ^ 64)
abbrev Id := Num × Nat
inductive Cmd (Q : Type) where
  | xof (p : Q)
  /-- an honest party makes its keys; a corrupt party names its key -/
  | make (p : Id)
  | claim (p : Id) (ek : Octets)
  /-- a party starts a process on a blank store; other is the second committee of a resharing -/
  | start (p : Id) (e : Entry) (other : Num) (pub sec : Nat) (inp coins : Octets)
  | call (h : Nat) (e : Entry) (inp msg : Octets)
  /-- a clone of process h becomes a further process; kg says whether h is a key generation -/
  | copy (h : Nat) (kg : Bool)
  /-- a party answers from the stored share with the name at the start of inp -/
  | hear (p : Id) (inp : Octets)

structure Call where
  e : Entry
  other : Num
  (inp msg coins : Bytes)
/-- A process: its party, its first call, the later calls that count, in order, those up to the last one that was answered, and its store. -/
structure Proc (σ : Type) where
  who : Id
  task : Call
  (calls said : List Call)
  store : σ
/-- Public keys and secrets of the parties; stored shares (party, public part, secret part); processes; the phases begun (party, those asked
to approve, public key, M'); whether a call has faulted or broken the order of commit and reply. -/
structure World (σ : Type) where
  ek : Id → Option Bytes
  secret : Id → Bytes
  files : List (Id × Bytes × Bytes)
  procs : List (Proc σ)
  begun : List (Id × List Nat × Bytes × Bytes)
  flag : Bool

/-- A task: the name of a sharing (64 bytes), K, the packing factor, the number of holders, and a set of parties. The second mask of
16 bytes in a request names those that are asked to approve. -/
def setOf (inp : Bytes) : List Nat := (inp.drop 68).take (inp.getD 67 0)
def holders (inp : Bytes) : List Nat := (setOf inp).take (inp.getD 66 0)
def asked (inp : Bytes) : List Nat := (List.range 128).filter fun i => (inp.getD (16 + i / 8) 0).testBit (i % 8)
/-- A call of phase counts only if it is one of the two replies and was answered; the others change nothing. -/
def Call.Counts (c : Call) (answered : Bool) : Prop := c.e = .phase → answered ∧ c.inp.getD 1 0 ∈ [1, 2]

variable {Q σ : Type} (m : Machine Q σ) (W : Num → Com) (w : World σ)
def Honest (p : Id) : Prop := p.2 < (W p.1).N ∧ p.2 ∉ (W p.1).bad
def head (d : Num) : Bytes := (List.range 8).map (d.val / 256 ^ · % 256) ++ [(W d).T, 192 + (W d).f, (W d).N, (W d).b]
def World.comDescr (d : Num) : Option Bytes := ((List.range (W d).N).mapM fun i => w.ek (d, i)).map (head W d ++ ·.flatten)
/-- What the operator and the disk add to a task: descriptions, and the stored share with the name in the task. A new party starts only on a
name that an honest party has written. -/
noncomputable def World.input (p : Id) (e : Entry) (other : Num) (inp : Bytes) : Option (Bytes × Bytes) :=
  let named := w.files.filter fun x => x.2.1.take 64 = inp.take 64
  let file := (named.find? (·.1 = p)).map (·.2)
  match e with
  | .keygen => (w.comDescr W p.1).map fun r => (p.2 :: r, [])
  | .batch => file
  | .leave => file.bind fun x => (w.comDescr W other).map fun r => (x.1 ++ r, x.2)
  | .join => if named = [] then none else (w.comDescr W p.1).bind fun r => (w.comDescr W other).map fun r' => (p.2 :: r ++ r', [])
  | _ => none
/-- The adversary sees all but the secret parts of stores and replies. -/
def see : Ev σ → Ev Bytes
  | .leak x => .leak x
  | .hash d l n => .hash d l n
  | .reveal x => .reveal x
  | .commit s => .commit (m.view s)
  | .reply out _ => .reply out []
  | .fault => .fault
def replies (l : List (Ev σ)) : List (Bytes × Bytes) := l.filterMap fun | .reply a b => some (a, b) | _ => none
def stored (l : List (Ev σ)) : Option σ := (l.filterMap fun | .commit s => some s | _ => none).getLast?
/-- One reply, after at most one commit. -/
def orderly (l : List (Ev σ)) : Prop :=
  l.filterMap (fun | .commit _ => some true | .reply .. => some false | _ => none) ∈ [[false], [true, false]]
/-- A call runs whole. A reply with a secret part writes a stored share, whose public part is the start of the reply. A phase is begun
when the request is answered: by begin, or by assist at a party that is not asked to approve. put gives the processes after the call, from the store and whether the reply holds a byte. -/
noncomputable def World.run (P : Proc σ) (c : Call) (priv : Bytes) (put : σ → Bool → List (Proc σ)) : Prog Q Y (Ans × World σ) :=
  (m.exec c.e P.store ⟨c.inp, c.msg, priv, c.coins⟩).map fun l => (.seen (l.map (see m)), { w with
    procs := put ((stored l).getD P.store) ((replies l).any (·.1 ≠ []))
    files := ((replies l).filter (·.2 ≠ [])).map (fun o => (P.who, o.1.take 8813, o.2)) ++ w.files
    begun := if (c.e = .begin ∨ c.e = .assist ∧ P.who.2 ∉ asked c.inp) ∧ P.task.e = .batch ∧ ∃ o ∈ replies l, o.1 ≠ [] then
      (P.who, asked c.inp, (P.task.msg.drop 1632).take 2592, c.msg) :: w.begun else w.begun
    flag := w.flag || l.any (·.isFault) || ¬ orderly l })
noncomputable def step : Cmd Q → Prog Q Y (Ans × World σ)
  | .xof p => .ask p fun y => .ret (.y y, w)
  | .make p => if Honest W p ∧ w.ek p = none then .coin (iid (Dist.unif (MM.univ Y)) 2) fun ys =>
      (m.exec .make (m.blank 0 0) ⟨[], [], [], ys.flatMap bytesOf⟩).map fun l => let o := (replies l).headD ([], [])
        (.seen (l.map (see m)), { w with ek := upd w.ek p (some o.1), secret := upd w.secret p o.2, flag := w.flag || l.any (·.isFault) || ¬ orderly l })
    else .ret (.seen [], w)
  | .claim p ek => .ret (.seen [], if ¬ Honest W p ∧ w.ek p = none ∧ ek.length = 1568 then { w with ek := upd w.ek p (some ek.nat) } else w)
  | .start p e other a b inp coins => match w.ek p, w.input W p e other inp.nat with
    | some ek, some x => if Honest W p then
        let c : Call := ⟨e, other, inp.nat, ek ++ x.1, coins.nat⟩
        w.run m ⟨p, c, [], [], m.blank a b⟩ c (w.secret p ++ x.2) fun s _ => w.procs ++ [⟨p, c, [], [], s⟩]
      else .ret (.seen [], w)
    | _, _ => .ret (.seen [], w)
  | .call h e inp msg => match w.procs[h]? with
    | some P => if e ∈ [.first, .step, .begin, .phase, .close, .handed, .free, .assist] then
        let c : Call := ⟨e, 0, inp.nat, msg.nat, []⟩
        w.run m P c [] fun s a => w.procs.set h (if c.Counts a then
          { P with calls := P.calls ++ [c], said := if a then P.calls ++ [c] else P.said, store := s } else { P with store := s })
      else .ret (.seen [], w)
    | none => .ret (.seen [], w)
  | .copy h kg => .ret (.seen [], { w with procs := w.procs ++ w.procs[h]?.toList.filter fun P => decide (P.task.e = .keygen) == kg })
  | .hear p inp => match w.input W p .batch 0 inp.nat with
    | some x => (m.exec .hear (m.blank 0 0) ⟨inp.nat, x.1, x.2, []⟩).map fun l =>
        (.seen (l.map (see m)), { w with flag := w.flag || l.any (·.isFault) || ¬ orderly l })
    | none => .ret (.seen [], w)

/-- A run: whether it is a batch, the old and the new committee (the same, but in a resharing), and the task. -/
abbrev Run := Bool × Num × Num × Bytes
def Proc.run (P : Proc σ) : Run := match P.task.e with
  | .leave => (false, P.who.1, P.task.other, P.task.inp)
  | .join => (false, P.task.other, P.who.1, P.task.inp)
  | e => (e = .batch, P.who.1, P.who.1, P.task.inp)
def parties (d : Num) : List Id := (List.range (W d).N).map (d, ·)
def places (r : Run) : List Id :=
  if r.1 then (setOf r.2.2.2).map (r.2.1, ·) else if r.2.1 = r.2.2.1 then parties W r.2.1
  else (setOf r.2.2.2).map (r.2.1, ·) ++ parties W r.2.2.1
/-- L carries the run: in a batch with w distinct parties as holders, enough for a run, it lists gap w of them; else all places. -/
def Supports (r : Run) (L : List Id) : Prop :=
  let c := W r.2.1; let H := holders r.2.2.2
  if r.1 then H.Nodup ∧ (∀ i ∈ H, i < c.N) ∧ c.least ≤ H.length ∧ L.Nodup ∧ L ⊆ H.map (r.2.1, ·) ∧ c.gap H.length ≤ L.length else L = places W r
/-- P is a process of party p in the session of the run r with the nonces ns, which open the reply to round 1. -/
def Proc.In (P : Proc σ) (p : Id) (r : Run) (ns : Bytes) : Prop :=
  P.who = p ∧ P.run = r ∧ ∃ c, P.said.find? (·.e = .first) = some c ∧ c.inp.take (64 * (places W r).length) = ns
/-- Two processes of p in the session come from one start, or from starts on equal coins, and each has answered after calls that the other
has not taken. -/
def World.Cloned (p : Id) (r : Run) (ns : Bytes) : Prop := ∃ P ∈ w.procs, ∃ P' ∈ w.procs, P.In W p r ns ∧ P'.In W p r ns ∧
  P.task.coins = P'.task.coins ∧ ¬ P.said <+: P'.calls ∧ ¬ P'.said <+: P.calls
/-- Distinct parties of committee d, enough for a run, T or more of them in A. -/
def Quorum (d : Num) (A L : List Nat) : Prop :=
  (W d).least ≤ L.length ∧ (W d).T ≤ (L.filter (· ∈ A)).length ∧ L.Nodup ∧ ∀ i ∈ L, i < (W d).N
/-- A session has all its honest places, and all honest parties of a set that carries it are cloned. -/
def World.NoGood : Prop := ∃ r ns L, Supports W r L ∧
  (∀ p ∈ places W r, Honest W p → ∃ P ∈ w.procs, P.In W p r ns) ∧ ∀ p ∈ L, Honest W p → w.Cloned W p r ns
/-- All honest parties of such a set have begun a phase on M' under pk, with A asked to approve. -/
def World.Signed (pk M : Bytes) : Prop := ∃ d A L, Quorum W d A L ∧ ∀ i ∈ L, Honest W (d, i) → ((d, i), A, pk, M) ∈ w.begun
/-- A key generation has reported pk: byte 0 of the public part of its store is 5, and the key follows. -/
def World.Born (pk : Bytes) : Prop := ∃ P ∈ w.procs, P.task.e = .keygen ∧ (m.view P.store).take 2593 = 5 :: pk

/-- Public key, M' and signature. -/
abbrev Forgery := Octets × Octets × Octets
abbrev Adv (Q : Type) := Prog (Cmd Q) Ans Forgery
/-- The flag is set; or there is no session with no good party, the key was reported, M' is not signed, and the verifier accepts or runs
out of its bounded streams (none). The verifier of the statements rejects the empty M'. -/
noncomputable def won (verify : Bytes → Bytes → Bytes → Prog Q Y (Option Bool)) (o : Forgery) : Prog Q Y Bool :=
  if w.flag then .ret true
  else if ¬ w.NoGood W ∧ w.Born m o.1.nat ∧ ¬ w.Signed W o.1.nat o.2.1.nat then (verify o.1.nat o.2.1.nat o.2.2.nat).map (· != some false)
  else .ret false
def start (σ : Type) : World σ := ⟨fun _ => none, fun _ => [], [], [], [], false⟩
/-- The chance of a win, over lazily drawn oracles. -/
noncomputable def succ (verify : Bytes → Bytes → Bytes → Prog Q Y (Option Bool)) (A : Adv Q) : Rat :=
  (((A.via (step m W) (start σ)).bind fun r => won m W r.2 verify r.1).run (lazy (MM.univ Y)) []).Pr (·.1)

/-- Budgets: queries to the oracles, other commands, set-ups, starts of key generations and resharings, starts and clones of key
generations. -/
def Cmd.isXof : Cmd Q → Nat | .xof _ => 1 | _ => 0
def Cmd.isCall : Cmd Q → Nat | .xof _ => 0 | _ => 1
def Cmd.isMake : Cmd Q → Nat | .make _ => 1 | _ => 0
def Cmd.isKeyRun : Cmd Q → Nat | .start _ e .. => if e = .batch then 0 else 1 | _ => 0
def Cmd.isKeygen : Cmd Q → Nat | .start _ .keygen .. | .copy _ true => 1 | _ => 0
end Threshold.Moulin
