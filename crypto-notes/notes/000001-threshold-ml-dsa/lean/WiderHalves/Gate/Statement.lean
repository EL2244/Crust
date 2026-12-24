import WiderHalves.Gate.Statement.Tags
/-! # Servers gated by approvals: the statement

Let m servers run any signer Π. Each of N approvers shares a key of 32 bytes with each server. An approver tags the digest μ of a
message with a session identifier sid, once for each server, and a server takes Π's step of approval only on valid tags of T
approvers. The claims follow the step through the gate in Theorem 1 of proofs/outside-servers-steps.md, form (D), on tags that read μ and sid, with two further
forms: one counts sessions, and one has adaptive corruption.

Π enters by its game alone: the game shows the context, the message and sid at the step
of approval, after the tests of Π, and lets its caller approve or refuse. In that file the tests of the gate come first. The gated game puts the gate's code between the
adversary and this game. The reduction is the same code, run by an adversary of Π's game.

Limits of the model.
* FIPS 204's hash, the oracles of Π and the hash with the tag "approve" are random oracles, apart from each other, with classical
  calls. F is any fixed function. There is one gate on one key, so gid is a constant and is left out of the hash. The rules on stores, on one gate for a key and
  on other paths to the step are built in and not proved to be needed.
* Types give some rules for free: approvers are distinct and in range, tags, sid and contexts have their lengths, and an input
  of the hash has one reading. The tests 1 ≤ T ≤ N and m of m, and tests of keys and stores at the start of a process with their share of qT, are left
  out. At T = 0, or once T approvers have fallen, each session that a server formed counts as backed.
* A dealer draws the keys of the gate once pk is fixed. The set-up of Π is any program on the oracles of Π, so it may hold a key
  generation against an early part of the adversary, which hands its memory on in the public value. Nobody falls during it.
* A form where μ, sid and the effect of a refusal follow from sent bytes is not stated, nor is a server that
  gets μ alone. No multi-party signer of this tree is put in for Π. The witnesses put in the stock signer of ML-DSA-65 at one server.
* The two named goals are for m of m, where each server must approve, and for messages in the pure mode. Each tag counts as an
  approval of its session. An approver keeps no state and tags each sid that comes, so the counted goal caps nothing for one approval
  by the application. The gate passes replayed tags again, so single use of a sid falls on Π. A session of Rime can give several
  signatures, so there the counted goal needs its factor K. No witness bounds Adv_Π at this goal.
* Each step runs whole and right. Calls are counted, and work is not. -/
noncomputable section
namespace WiderHalves.Gate
open Classical Finset Common
variable {Z α β : Type} {V : Z → Type}

/-- A context of at most 255 bytes and a message. -/
structure Msg where (ctx body : Bytes) (short : ctx.length < 256)
/-- The formatted message M' of FIPS 204, in the pure mode. -/
def Msg.format (x : Msg) : Bytes := 0 :: .ofNat 256 x.ctx.length :: x.ctx ++ x.body
/-- The answers of FIPS 204's hash and of the oracles Z of Π. -/
abbrev Base (V : Z → Type) := Two (fun _ : Bytes => Out) V
abbrev Code (V : Z → Type) := Prog (Bytes ⊕ Z) (Base V)
def fips (y : Bytes) : Code V Out := call (Sum.inl y)
/-- All are random oracles, and ν z is the distribution of Π's oracle at z. -/
def Base.law (ν : (z : Z) → PMF (V z)) : (z : Bytes ⊕ Z) → PMF (Base V z) | .inl _ => unif Out | .inr z => ν z

/-! ## The game of Π -/
/-- The signer, with its model of corruption. State holds the stores and memories of all servers that the game runs. Pub holds
pk and the stores of the servers that are corrupt from the start. If adaptive holds, servers may fall later. -/
structure Signer (V : Z → Type) where
  (m : ℕ) (Pub State Step Request Said Shown : Type) (Reply : Step → Type) (corrupt : Finset (Fin m)) (adaptive : Prop)
  setup : Code V (Pub × State)
  pk : Pub → PK
  /-- All steps that ask for no approval of a message. -/
  step : (x : Step) → State → Code V (Reply x × State)
  /-- The step of approval at a server, up to the question: all tests of Π, and then the message and sid, or none. -/
  asks : Fin m → Request → State → Code V (Option (Msg × Dig) × State)
  /-- The rest of this step, after an approval or a refusal. -/
  acts : Fin m → Request → Bool → State → Code V (Said × State)
  /-- What a fall shows. -/
  falls : Fin m → State → Shown × State
namespace Signer
variable (P : Signer V)
/-- A server, a message and a session identifier. -/
abbrev Session := Fin P.m × Msg × Dig
inductive Call | oracle (z : Bytes ⊕ Z) | step (x : P.Step) | ask (a : Fin P.m) (r : P.Request) | decide (b : Bool) | fall (a : Fin P.m)
variable {P} in
abbrev Call.Reply : P.Call → Type
  | oracle z => Base V z | step x => Option (P.Reply x) | ask .. => Option (Msg × Dig) | decide _ => Option P.Said
  | fall _ => Option P.Shown
variable {P} in
def Call.isOracle : P.Call → Bool | oracle _ => true | _ => false
/-- The state of Π, a step that waits for its answer, the approvals so far and the servers that have fallen. -/
structure Config where
  (state : P.State) (waiting : Option (Fin P.m × P.Request × Option (Msg × Dig))) (approved : List P.Session) (fallen : List (Fin P.m))
/-- Ask shows the message and sid, and decide gives the answer. Between the two only oracle calls are answered, so a step runs
whole. A fallen server takes no step of approval in the game, since the adversary plays it. -/
def answer : (c : P.Call) → P.Config → Code V (c.Reply × P.Config)
  | .oracle z, g => (·, g) <$> call z
  | .step x, g => if g.waiting.isNone then (fun r => (some r.1, { g with state := r.2 })) <$> P.step x g.state else pure (none, g)
  | .ask a r, g => if g.waiting.isNone ∧ a ∉ g.fallen then
      (fun y => (y.1, { g with state := y.2, waiting := some (a, r, y.1) })) <$> P.asks a r g.state else pure (none, g)
  | .decide b, g => g.waiting.elim (pure (none, g)) fun (a, r, y) => let y := y.filter fun _ => b
      (fun o => (some o.1, ⟨o.2, none, (y.map (a, ·)).toList ++ g.approved, g.fallen⟩)) <$> P.acts a r y.isSome g.state
  | .fall a, g => pure (if P.adaptive ∧ g.waiting.isNone then
      (some (P.falls a g.state).1, { g with state := (P.falls a g.state).2, fallen := a :: g.fallen }) else (none, g))
def first (s : P.State) : P.Config := ⟨s, none, [], P.corrupt.toList⟩
abbrev Adversary (α : Type) := P.Pub → Prog P.Call Call.Reply α
/-- A goal reads the adversary's output, the last state and the fallen servers, may call the oracles, and gives a test on the set
of sessions that count as approved. -/
abbrev Goal (α : Type) := P.Pub → α → P.State → List (Fin P.m) → Code V (Set P.Session → Prop)
variable {P} in
/-- More approvals never help the adversary. -/
def Goal.Antitone (goal : P.Goal α) : Prop := ∀ pub o s l, Leaves (fun test => _root_.Antitone test) (goal pub o s l)
/-- Adv_Π: the chance that B reaches the goal, read at the sessions that the servers approved. -/
def chance (ν : (z : Z) → PMF (V z)) (goal : P.Goal α) (B : P.Adversary α) : ℝ := (Env.random (Base.law ν)).Pr do
  let (pub, s) ← P.setup; let (o, g) ← (B pub).serve P.answer (P.first s)
  (· {x | x ∈ g.approved}) <$> goal pub o g.state g.fallen
/-- A valid signature on a message that some standing server approved in no session. -/
def unapproved : P.Goal (Msg × Sig) := fun pub (x, s) _ fallen =>
  (fun ok approved => ok ∧ ∃ a ∉ fallen, ∀ sid, (a, x, sid) ∉ approved) <$> accepts fips 55 (P.pk pub) x.format s
/-- For some standing server, more distinct valid signatures on a message than K for each session in which it approved it. -/
def oneMore (K : ℕ) : P.Goal (Msg × List Sig) := fun pub (x, l) _ fallen =>
  (fun ok approved => (∀ v ∈ ok, v) ∧ l.Nodup ∧ ∃ a ∉ fallen, K * {sid | (a, x, sid) ∈ approved}.ncard < l.length) <$>
    l.mapM (accepts fips 55 (P.pk pub) x.format)
end Signer

/-! ## The gate -/
/-- N approvers, the threshold T, the keyed function, and the approvers that are corrupt from the start. If late holds, approvers
may fall later. -/
structure Approvers where (N T : ℕ) (F : Prf) (corrupt : Finset (Fin N)) (late : Prop)
variable (P : Signer V) (G : Approvers)
/-- A server and an approver, which share a key. -/
abbrev Link := Fin P.m × Fin G.N
/-- An input of the hash with the tag "approve": μ, sid, the server and the approver. -/
abbrev Point := Bytes × Dig × Link P G
/-- All random oracles. -/
abbrev Ora := (Bytes ⊕ Z) ⊕ Point P G
abbrev Ora.Ans : Ora P G → Type := Two (Base V) fun _ => Dig
def world (ν : (z : Z) → PMF (V z)) : Env (Ora P G) (Ora.Ans P G) := .random fun | .inl z => Base.law ν z | .inr _ => unif Dig
/-- The links whose key the adversary has from the start. -/
def known : Finset (Link P G) := {e | e.1 ∈ P.corrupt ∨ e.2 ∈ G.corrupt}

/-- The adversary's moves. Tag is the approval of a message by approver i, for a string sid of the adversary's choice. Request
is the step of approval at server a, with a set S of approvers and their tags. Its reply shows the message and sid that the server
formed, the verdict on each tag, and the reply of Π. -/
inductive Move
  | oracle (z : Ora P G) | step (x : P.Step) | tag (i : Fin G.N) (x : Msg) (sid : Dig)
  | request (a : Fin P.m) (r : P.Request) (S : Finset (Fin G.N)) (t : Fin G.N → Key)
  | fallServer (a : Fin P.m) | fallApprover (i : Fin G.N)
variable {P G}
abbrev Move.Reply : Move P G → Type
  | oracle z => Ora.Ans P G z | step x => Option (P.Reply x) | tag .. => Fin P.m → Key
  | request .. => Option (Msg × Dig) × (Fin G.N → Bool) × Option P.Said
  | fallServer _ => Option (P.Shown × (Fin G.N → Key)) | fallApprover _ => Option (Fin P.m → Key)
def Move.isOracle : Move P G → Bool | oracle _ => true | _ => false
def Move.isRequest : Move P G → Bool | request .. => true | _ => false
/-- The adversary gets Π's public value and the keys of the known links. -/
abbrev Adversary (P : Signer V) (G : Approvers) (α : Type) := P.Pub × (Fin P.m → Fin G.N → Option Key) → Prog (Move P G) Move.Reply α
/-- What the gate's code calls: the game of Π, the hash and the tags. -/
inductive Ask (P : Signer V) (G : Approvers) | signer (c : P.Call) | hash (p : Point P G) | tags (y : Tagging (Link P G))
abbrev Ask.Ans : Ask P G → Type | signer c => c.Reply | hash _ => Dig | tags y => y.Ans
abbrev Acts (P : Signer V) (G : Approvers) := Prog (Ask P G) Ask.Ans
/-- For the verdict: the approvals with their sid, the sessions that servers formed, and the approvers that have fallen. -/
structure Log (P : Signer V) (G : Approvers) where
  (tagged : List (Fin G.N × Msg × Dig)) (asked : List P.Session) (fallen : List (Fin G.N))

/-- μ, from the gate's own pk. -/
def muOf (pk : PK) (x : Msg) : Acts P G Bytes := digest (fun y => call (Ask.signer (.oracle (.inl y)))) pk x.format
/-- The input of F for a tag: the number of the approver, and the hash of μ, sid, the server and the approver. -/
def input (mu : Bytes) (sid : Dig) (e : Link P G) : Acts P G Input := (e.2 + 1, ·) <$> call (Ask.hash (mu, sid, e))
/-- The tests at server a: T distinct approvers, and then the tag of each, on the own μ, sid and a. -/
def verdicts (pk : PK) (a : Fin P.m) (S : Finset (Fin G.N)) (t : Fin G.N → Key) (y : Msg × Dig) : Acts P G (Fin G.N → Bool) :=
  if #S = G.T then do
    let mu ← muOf pk y.1
    each _ fun i => if i ∈ S then do call (Ask.tags (.test (a, i) (← input mu y.2 (a, i)) (t i))) else pure false
  else pure fun _ => false
/-- The code of approvers and gates. A fall shows the keys of the party's links. -/
def answer (pk : PK) : (x : Move P G) → Log P G → Acts P G (x.Reply × Log P G)
  | .oracle (.inl z), w => (·, w) <$> call (Ask.signer (.oracle z))
  | .oracle (.inr p), w => (·, w) <$> call (Ask.hash p)
  | .step x, w => (·, w) <$> call (Ask.signer (.step x))
  | .tag i x sid, w => do
    let mu ← muOf pk x
    (·, { w with tagged := (i, x, sid) :: w.tagged }) <$> each _ fun a => do call (Ask.tags (.give (a, i) (← input mu sid (a, i))))
  | .request a r S t, w => do
    let y ← call (Ask.signer (.ask a r)); let v ← y.elim (pure fun _ => false) (verdicts pk a S t)
    (fun o => ((y, v, o), { w with asked := (y.map (a, ·)).toList ++ w.asked })) <$>
      call (Ask.signer (.decide (y.isSome ∧ #S = G.T ∧ ∀ i ∈ S, v i)))
  | .fallServer a, w => do
    (← call (Ask.signer (.fall a))).elim (pure (none, w)) fun s =>
      (fun k => (some (s, k), w)) <$> each _ fun i => call (Ask.tags (.shown (a, i)))
  | .fallApprover i, w => if G.late then
      (fun k => (some k, { w with fallen := i :: w.fallen })) <$> each _ fun a => call (Ask.tags (.shown (a, i)))
    else pure (none, w)
/-- The adversary behind the gate's code. -/
def front (A : Adversary P G α) (pub : P.Pub) : Acts P G (α × Log P G) := do
  let k ← each _ fun a => each _ fun i => if (a, i) ∈ known P G then some <$> call (Ask.tags (.shown (a, i))) else pure none
  (A (pub, k)).serve (answer (P.pk pub)) ⟨[], [], G.corrupt.toList⟩
/-- The sessions that a server formed, and whose message and sid T approvers have tagged, where each fallen approver counts. -/
def Log.backed (w : Log P G) : Set P.Session := {x | x ∈ w.asked ∧ G.T ≤ #{i | i ∈ w.fallen ∨ (i, x.2) ∈ w.tagged}}
/-- Code of Π, in the gated game. -/
def up (p : Code V β) : Tagged (Link P G) (Ora.Ans P G) β := p.via fun z => call (Sum.inl (Sum.inl z))
/-- What answers the gate's code in the gated game: the servers run Π. -/
def servers : (x : Ask P G) → P.Config → Tagged (Link P G) (Ora.Ans P G) (x.Ans × P.Config)
  | .signer c, g => up (P.answer c g)
  | .hash p, g => (·, g) <$> call (Sum.inl (Sum.inr p))
  | .tags y, g => (·, g) <$> call (Sum.inr y)
/-- The gated game, with its oracles and tags left open. The goal is read at the backed sessions. -/
def play (goal : P.Goal α) (A : Adversary P G α) : Tagged (Link P G) (Ora.Ans P G) Prop := do
  let (pub, s) ← up P.setup; let ((o, w), g) ← (front A pub).serve servers (P.first s)
  (· w.backed) <$> up (goal pub o g.state g.fallen)
/-- The chance of a win against the gate. -/
def chance (ν : (z : Z) → PMF (V z)) (goal : P.Goal α) (A : Adversary P G α) : ℝ := (world P G ν).Pr (keyed G.F (play goal A))
/-- The reduction to Π. It draws all keys, keeps the hash as an oracle of its own, plays the approvers and the gate, and passes
the rest to the game of Π. -/
def reduction (A : Adversary P G α) : P.Adversary α := fun pub => aside (fun _ : Point P G => unif Dig) do
  let k ← sample (unif (Link P G → Key))
  Prod.fst <$> (front A pub).via fun | .signer c => call (Sum.inl c) | .hash p => call (Sum.inr p) | .tags y => pure (y.real G.F k)

/-! ## The claims -/
/-- A claim for each signer, gate, goal that is antitone and adversary, where on each path, for all answers of oracles and tags,
all parties together make at most qH oracle calls, those of the set-up and the verdict among them, and qT tests of tags. -/
def Each (claim : ∀ {Z α : Type} {V : Z → Type} (_ : (z : Z) → PMF (V z)) (P : Signer V) (G : Approvers) (_ : P.Goal α)
    (_ : Adversary P G α) (_qH _qT : ℕ), Prop) : Prop :=
  ∀ (Z α : Type) (V : Z → Type) ν (P : Signer V) G (goal : P.Goal α) A qH qT, goal.Antitone →
    Law.Calls Sum.isLeft (play goal A) qH → Law.Calls isTest (play goal A) qT → claim ν P G goal A qH qT
/-- **Static corruption**, for any such goal: one term of F for each link of two honest parties. -/
def Static : Prop := Each fun ν P G goal A qH qT => ¬ P.adaptive → ¬ G.late → chance ν goal A ≤ P.chance ν goal (reduction A)
  + ∑ e ∈ (known P G)ᶜ, advantage G.F (world P G ν) (hybrid G.F (known P G) (play goal A) e) + qT / 2 ^ 256 + qH ^ 2 / 2 ^ 513
/-- **Adaptive corruption**, after the set-up and between steps. The reduction to F guesses the link of a false tag, so each link
pays for all tests. If servers may fall, Adv_Π is that of the adaptive game of Π. -/
def Adaptive : Prop := Each fun ν P G goal A qH qT => chance ν goal A ≤ P.chance ν goal (reduction A)
  + ∑ e ∈ (known P G)ᶜ, (advantage G.F (world P G ν) (guess G.F (play goal A) e) + qT / 2 ^ 256) + qH ^ 2 / 2 ^ 513
/-- The two named goals are antitone. With all servers but one corrupt the sum has at most N terms, and else at most m N. -/
def Reads : Prop := ∀ (Z : Type) (V : Z → Type) (P : Signer V) (G : Approvers), P.unapproved.Antitone ∧ (∀ K, (P.oneMore K).Antitone) ∧
  (∀ a, P.corrupt = {a}ᶜ → #(known P G)ᶜ ≤ G.N) ∧ #(known P G)ᶜ ≤ P.m * G.N
/-- **Counts.** Let the adversary make at most q oracle calls and n other moves, r of them requests. Then at most T r tags are
tested. The reduction makes at most q + 2n oracle calls and 2n other calls. If the gated game makes at most qH oracle calls, so
does each distinguisher, beside at most n calls of F. -/
def Counts : Prop := ∀ (Z α : Type) (V : Z → Type) (P : Signer V) (G : Approvers) (goal : P.Goal α) (A : Adversary P G α) q n r,
  (∀ i, (A i).Calls Move.isOracle q) → (∀ i, (A i).Calls (!·.isOracle) n) → (∀ i, (A i).Calls Move.isRequest r) →
  Law.Calls isTest (play goal A) (G.T * r) ∧
  (∀ pub, (reduction A pub).Calls Signer.Call.isOracle (q + 2 * n) ∧ (reduction A pub).Calls (!·.isOracle) (2 * n)) ∧
  ∀ e, ∀ D ∈ [hybrid G.F (known P G) (play goal A) e, guess G.F (play goal A) e], Law.Calls Sum.isRight D n ∧
    ∀ qH, Law.Calls Sum.isLeft (play goal A) qH → Law.Calls Sum.isLeft D qH
end WiderHalves.Gate
