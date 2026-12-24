import Sylvanite.Spec.Uc.Functionality
/-!
F_OPRF of Jarecki, Krawczyk and Xu (eprint 2018/163, Fig. 3) clause by clause, for one sid and an
honest server, and the protocol that runs one key, one tag and inputs of one length under it.
Two amendments can be switched on. Where the figure is silent: a repeated ssid is ignored, a prefix
counts as used once either side has output it, and Compromise, SndrComplete and OfflineEval are
ignored before Init. Other choices: an ssid stands for the pair (ssid, U); values lie in `O`; the
sid is not hashed, so nothing is said about several instances; the hashes in `free` form a global
oracle; the outputs of one activation are handed over together, at the next call that is not a
hash; `Act.effect` is OfflineEval in superposition, with no locality condition on the simulator.
-/
open ENNReal
namespace Sylvanite.Final.Uc.Jkx
open Model

structure Amend where
  /-- App. A, change (3), p. 56, and (2), p. 57: the adversary may send SndrComplete for a
  compromised server. -/
  complete : Bool
  /-- The adversary is told that the server evaluates offline, so that it can produce the leakage. -/
  notify : Bool

/-- Function indices. The function `(i, t)` has its values at the points `(i, t, x)`. -/
abbrev Idx := Index × Bytes
/-- Transcript prefixes: a key reference with the prefix of a request, or a number. -/
abbrev Pfx := Bytes × Bytes ⊕ ℕ
abbrev Input (len : ℕ) := {x : Bytes // x.length = len}

/-- Inputs of the honest parties. -/
inductive In (len : ℕ)
  | init
  | offline (x : Input len)
  | eval (ssid : ℕ) (server : Bytes) (x : Input len)
  | sndr (ssid : ℕ)

/-- Outputs of the honest parties. -/
inductive Out
  | offline (y : Bytes)
  | prefixU (ssid : ℕ) (p : Pfx)
  | prefixS (ssid : ℕ) (p : Pfx)
  | eval (ssid : ℕ) (y : Bytes)

/-- Instructions to the dummy adversary: compromise the server, or deliver a message. -/
inductive Net
  | compromise
  | key (ssid : ℕ) (pk : Bytes)
  | req (ssid : ℕ) (req : Bytes)
  | resp (ssid : ℕ) (resp : Bytes)

inductive Call {Q : Type} (free : Q → Prop) (len : ℕ)
  | hash (q : Q) (h : free q)
  | party (m : In len)
  | adv (m : Net)

/-- What the adversary reports: leakage and messages. -/
abbrev Msg (Leak : Type) := List Leak × List Bytes

abbrev Call.Ans {Q : Type} (R : Q → Type) (Leak : Type) {free : Q → Prop} {len : ℕ} :
    Call free len → Type
  | .hash q _ => R q
  | _ => List Out × Msg Leak

abbrev Env {Q R} (M : Model Q R) (free : Q → Prop) (len : ℕ) (Leak : Type) :=
  M.Adv (Call free len) (Call.Ans R Leak)

/-! ### The functionality -/

/-- What activates the ideal adversary. -/
inductive Note
  | init
  | offline
  | eval (ssid : ℕ) (server : Bytes)
  | sndr (ssid : ℕ)
  | net (m : Net)

/-- The messages of the ideal adversary to the functionality; `adv` says that the party is the
adversary itself. -/
inductive Cmd
  | offline (i : Idx) (x : Bytes)
  | eval (ssid : ℕ) (x : Bytes)
  | prefixU (ssid : ℕ) (adv : Bool) (p : Pfx)
  | sndr (ssid : ℕ)
  | prefixS (ssid : ℕ) (adv : Bool) (p : Pfx)
  | rcv (ssid : ℕ) (adv : Bool) (i : Idx)

/-- A user's sub-session waits for its prefix and is then recorded; `none` stands for OK. -/
inductive User
  | idle
  | waiting (x : Bytes)
  | record (x : Bytes) (p : Option Pfx)
  deriving DecidableEq

/-- The record with prefix `p` becomes OK. Prefixes are used once, so there is at most one. -/
def User.ok (p : Pfx) : User → User
  | .record x q => .record x (if q = some p then none else q)
  | u => u

inductive Sender
  | idle | waiting | done
  deriving DecidableEq

structure State where
  inited : Bool := false
  compromised : Bool := false
  tx : ℕ := 0
  user : ℕ × Bool → User := fun _ => .idle
  sender : ℕ × Bool → Sender := fun _ => .idle
  used : List Pfx := []
  /-- Outputs not yet handed to the environment. -/
  out : List Out := []

namespace State
variable (a : Amend) (srv : Idx) (s : State)

def locked (p : Point) : Prop := (p.1, p.2.1) = srv ∧ ¬ s.compromised

def evalBy (k : ℕ × Bool) (x : Bytes) : State :=
  if s.user k = .idle then { s with user := Function.update s.user k (.waiting x) } else s

def sndrBy (k : ℕ × Bool) : State :=
  if s.sender k = .idle then { s with sender := Function.update s.sender k .waiting } else s

open Classical in
noncomputable def prefixU (k : ℕ × Bool) (p : Pfx) : State :=
  match s.user k with
  | .waiting x => if p ∈ s.used then s else
    { s with user := Function.update s.user k (.record x (some p)), used := p :: s.used
             out := s.out ++ if k.2 then [] else [.prefixU k.1 p] }
  | _ => s

open Classical in
noncomputable def prefixS (k : ℕ × Bool) (p : Pfx) : State :=
  if s.sender k ≠ .waiting then s else
  { s with
    sender := Function.update s.sender k .done, used := p :: s.used
    out := s.out ++ if k.2 then [] else [.prefixS k.1 p]
    user := fun u => if u.2 then s.user u else (s.user u).ok p
    tx := if ∃ n x, s.user (n, false) = .record x (some p) then s.tx else s.tx + 1 }

/-- The input to evaluate, unless the message is ignored. -/
def rcv (k : ℕ × Bool) (i : Idx) : Option (Bytes × State) :=
  match s.user k with
  | .record x p => if i = srv ∧ s.tx = 0 ∧ p ≠ none then none else
    some (x, if i = srv ∧ p ≠ none then { s with tx := s.tx - 1 } else s)
  | _ => none

end State

variable {Q O : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} (W : World Q R O)
  {free : Q → Prop} {len : ℕ} {α : Type}

/-- The ideal adversary hashes, runs its own effect (it may lock more points than it must), and
talks to the functionality. -/
inductive Act
  | hash (q : Q)
  | effect (L : Point → Prop) (e : W.M.E)
  | cmd (c : Cmd)

abbrev Act.Ans : Act W → Type
  | .hash q => R q
  | .effect _ e => W.M.RE e
  | .cmd _ => Option O

structure Simulator (M : Model Q R) (Leak : Type) where
  σ : Type
  init : σ
  step : ∀ q : (M.E ⊕ Q) ⊕ Note, σ → Comp (Act W) (Act.Ans W) (SumR (SumR M.RE R) (fun _ => Msg Leak) q × σ)

variable {W} (a : Amend) (srv : Idx) (X : Simulator W M Leak)

noncomputable def act : ∀ q : Act W, State → W.M.Prog (q.Ans W × State)
  | .hash q, s => (·, s) <$> hash q
  | .effect L e, s => (·, s) <$> W.gate (fun p => L p ∨ s.locked srv p) e
  | .cmd (.offline i x), s =>
    if i ≠ srv ∨ s.compromised then (some ·, s) <$> read (i.1, i.2, x) else pure (none, s)
  | .cmd (.eval n x), s => pure (none, s.evalBy (n, true) x)
  | .cmd (.prefixU n b p), s => pure (none, s.prefixU (n, b) p)
  | .cmd (.sndr n), s => pure (none, if a.complete ∧ s.compromised then s.sndrBy (n, true) else s)
  | .cmd (.prefixS n b p), s => pure (none, s.prefixS (n, b) p)
  | .cmd (.rcv n b i), s =>
    match s.rcv srv (n, b) i with
    | none => pure (none, s)
    | some (x, s) => (fun y => if b then (some y, s) else
        (none, { s with out := s.out ++ [.eval n (W.bytes y)] })) <$> read (i.1, i.2, x)

noncomputable def sim (q : (M.E ⊕ Q) ⊕ Note) (s : X.σ × State) :
    W.M.Prog (SumR (SumR M.RE R) (fun _ => Msg Leak) q × (X.σ × State)) :=
  (fun o => (o.1.1, o.1.2, o.2)) <$> (X.step q s.1).sim (act a srv) s.2

/-- The honest parties' inputs and the adversary's instructions, before outputs are handed over. -/
noncomputable def receive : In len ⊕ Net → X.σ × State → W.M.Prog (Msg Leak × (X.σ × State))
  | .inl .init, (t, s) => if s.inited then pure (([], []), t, s) else
    sim a srv X (.inr .init) (t, { s with inited := true, tx := 0 })
  | .inl (.offline x), (t, s) => if !s.inited then pure (([], []), t, s) else do
    let (m, t, s) ← if a.notify then sim a srv X (.inr .offline) (t, s) else pure (([], []), t, s)
    (fun y => (m, t, { s with out := s.out ++ [.offline (W.bytes y)] })) <$> read (srv.1, srv.2, x.1)
  | .inl (.eval n server x), (t, s) => if s.user (n, false) ≠ .idle then pure (([], []), t, s) else
    sim a srv X (.inr (.eval n server)) (t, s.evalBy (n, false) x.1)
  | .inl (.sndr n), (t, s) =>
    if !s.inited ∨ s.sender (n, false) ≠ .idle then pure (([], []), t, s) else
    sim a srv X (.inr (.sndr n)) (t, s.sndrBy (n, false))
  | .inr .compromise, (t, s) => if !s.inited then pure (([], []), t, s) else
    sim a srv X (.inr (.net .compromise)) (t, { s with compromised := true })
  | .inr m, s => sim a srv X (.inr (.net m)) s

/-- Hands the outputs to the environment. -/
def flush {σ} (o : Msg Leak × σ × State) : (List Out × Msg Leak) × σ × State :=
  ((o.2.2.out, o.1), o.2.1, { o.2.2 with out := [] })

noncomputable def step : ∀ q : (M.E ⊕ Q) ⊕ Call free len, X.σ × State →
    W.M.Prog (SumR (SumR M.RE R) (Call.Ans R Leak) q × (X.σ × State))
  | .inl q, s => sim a srv X (.inl q) s
  | .inr (.hash q _), s => (·, s) <$> hash q
  | .inr (.party m), s => flush <$> receive a srv X (.inl m) s
  | .inr (.adv m), s => flush <$> receive (len := len) a srv X (.inr m) s

noncomputable def ideal (Z : Env M free len Leak α) : PMF α :=
  W.M.run (Prod.fst <$> Z.sim (step a srv X) (X.init, {}))

/-! ### The protocol -/

/-- A user waits for the public key, which is the first message and is not authenticated. -/
inductive Stage
  | idle
  | waiting (x : Bytes)
  | running (j : ℕ)
  deriving DecidableEq

structure Parties where
  inited : Bool := false
  ref : Bytes := []
  user : ℕ → Stage := fun _ => .idle
  sender : ℕ → Sender := fun _ => .idle
  /-- The number of keys loaded, and of sessions started. -/
  count : ℕ := 0
  /-- KeyGen or a direct evaluation failed. -/
  failed : Bool := false

variable (pre : Bytes → Bytes) (tag : Bytes) (shown : Bool)

/-- One call of the parties of Spec/Uc/Functionality. -/
abbrev ask (q : Uc.Call free) : Uc.Env M free Leak (q.Ans R Leak) := call (RG := Uc.Call.Ans R Leak) q

/-- The server has key 0. The leakage of a direct evaluation goes to the adversary if `shown`. -/
def protocol : ∀ q : Call free len, Parties → Uc.Env M free Leak (q.Ans R Leak × Parties)
  | .hash q h, s => (·, s) <$> ask (.hash q h)
  | .party .init, s => if s.inited then pure (([], [], []), s) else
    (fun r => (([], r.1, r.2.toList.flatMap fun k => [k.1, k.2]),
      { s with inited := true, ref := r.2.elim [] Prod.snd, failed := s.failed || r.2.isNone })) <$>
      ask (.key none)
  | .party (.offline x), s => if !s.inited then pure (([], [], []), s) else
    (fun r => ((r.2.toList.map .offline, if shown then r.1 else [], []),
      { s with failed := s.failed || r.2.isNone })) <$> ask (.value 0 tag x.1)
  | .party (.eval n _ x), s => pure (([], [], []), if s.user n ≠ .idle then s else
      { s with user := Function.update s.user n (.waiting x.1) })
  | .party (.sndr n), s => pure (([], [], []), if !s.inited ∨ s.sender n ≠ .idle then s else
      { s with sender := Function.update s.sender n .waiting })
  | .adv .compromise, s => if !s.inited then pure (([], [], []), s) else
    (fun r => (([], [], r.toList), s)) <$> ask (.corrupt 0)
  | .adv (.key n pk), s =>
    match s.user n with
    | .waiting x => do
      let k ← ask (.cli (.load (.full pk none)))
      let r ← ask (.cli (.start s.count tag [x]))
      pure ((r.2.toList.map fun req => .prefixU n (.inl (k.2.getD [], pre req)), k.1 ++ r.1, r.2.toList),
        { s with user := Function.update s.user n (.running s.count), count := s.count + 1 })
    | _ => pure (([], [], []), s)
  | .adv (.req n req), s => if s.sender n ≠ .waiting then pure (([], [], []), s) else
    (fun r => ((r.2.toList.map fun _ => .prefixS n (.inl (s.ref, pre req)), r.1, r.2.toList),
      { s with sender := Function.update s.sender n .done })) <$> ask (.eval 0 tag req)
  | .adv (.resp n resp), s =>
    match s.user n with
    | .running j => (fun r => (((r.2.getD []).map (.eval n), r.1, []), s)) <$>
        ask (.cli (.finish j resp))
    | _ => pure (([], [], []), s)

/-- The environment together with the protocol, and whether the server failed. -/
def under (Z : Env M free len Leak α) : Uc.Env M free Leak (α × Bool) :=
  (fun o => (o.1, o.2.failed)) <$> wrap (protocol pre tag shown) Z {}

end Sylvanite.Final.Uc.Jkx
