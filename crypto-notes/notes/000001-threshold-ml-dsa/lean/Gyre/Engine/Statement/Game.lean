import Gyre.Engine.Statement.Plan
/-! # Gyre's engine: parties, the adversary and the claim

The adversary is the coordinator and the network. It controls a fixed set `C` of at most `f` parties, starts any number of
processes of the honest parties, copies started from disk among them, and drives each step of each process in any order.
A copy of the memory of a running process is outside the model. A set holds `w + 1` attempts.

Five parts are ideal. *Channels*: a dealer's points reach an honest member unseen and unchanged, or not at all. *Signatures*: a
list of members names a process of an honest party only for that party and its task, and an honest dealer's header is its own.
*Tags*: a member accepts a statement from an honest member only if that member's process made it. *Digests*: a transcript stands
for its hash, and the hash of a corrupt dealer's header reads the points in it. *Pads*: a random function, which the adversary may
read for a pair with a corrupt end or an end that has disclosed. The hash `G` of the engine is a random oracle. The hash `H`
of FIPS 204 and ExpandA are any fixed functions.

This file has one committee, with key generation and signing, and at most `f` corrupt parties in all. `Gyre.Reshare` adds
committees and resharing. The adversary learns all of `t`, so the target is the stock game with `t` given. It calls `G` classically,
and `Statement/Quantum` lifts that. No claim here says that a batch ends: `Fits` is the part of progress that openings need. -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset
open scoped BigOperators

/-- `N` parties, threshold `T`, at most `f` corrupt, at most `rows` rows in a dealing and at most `procs` processes. `used` gives the
rows of a dealing from the attempts of its task (none in key generation) and the number of listed members. -/
structure Setup where (N T f rows procs : ℕ) (C : Finset (Fin N)) (used : Option ℕ → ℕ → ℕ)
def Setup.Ok (p : Setup) : Prop := p.N ≤ 128 ∧ 2 * p.f + 1 ≤ p.T ∧ p.T ≤ p.N ∧ #p.C ≤ p.f
variable {p : Setup}
abbrev Party (p : Setup) := Fin p.N
/-- The point of a party. -/
def point (j : Party p) : Fq := j.val + 1
/-- A polynomial of degree at most `f`, by its coefficients, and its value at a party's point. -/
abbrev Poly (p : Setup) := Fin (p.f + 1) → Fq
def Poly.at (c : Poly p) (j : Party p) : Fq := ∑ k, c k * point j ^ k.val
/-- The Lagrange weight of `j` at 0 among the parties of `G`. -/
def weight (G : Finset (Party p)) (j : Party p) : Fq := ∏ i ∈ G.erase j, point i * (point i - point j)⁻¹

/-! ## Dealings and transcripts -/
/-- The rows of a dealing, and 16 more for the mask `χ`. -/
abbrev Rows (p : Setup) (β : Type) := Fin (p.rows + 16) → β
/-- `χ + ∑_t γ^(t+1) p_t`, on points or on coefficients. -/
def total (γ : Ext Fq) (v : Rows p Fq) : Ext Fq :=
  Ext.read (nth v) p.rows + ∑ t ∈ range p.rows, nth v t • γ.pow (t + 1)
/-- A dealing of `r` rows: the rows from `r` on are zero, and the mask stays. -/
def trim {β : Type} [Zero β] (r : ℕ) (v : Rows p β) : Rows p β := fun t => if r ≤ t.val ∧ t.val < p.rows then 0 else v t
/-- The points of a corrupt dealer for each member (none for an honest dealer), the coefficients of `Σ`, `γ` and the count of rows. -/
structure Header (p : Setup) where
  (points : Option (Party p → Rows p Fq)) (sigma : Fin (p.f + 1) → Ext Fq) (gamma : Ext Fq) (rows : ℕ)
inductive Event (p : Setup)
  | dealt (D : Finset (Party p)) (h : Party p → Option (Header p))
  | sums (o : List Fq) | coin (r : Ext Fq) | echoed | shown (o : List Fq) | told | message (m : Bytes)
abbrev View (p : Setup) := List (Event p)
/-- The process that a batch lists for each member. -/
abbrev Members (p : Setup) := Party p → Option ℕ
/-- The name of a sharing: the batch and transcript that made it, and the key. -/
structure Name (p : Setup) where (members : Members p) (view : View p) (rho : Rho) (t : Vec 6 Fq)
inductive Task (p : Setup) | keygen | sign (name : Name p) (w B : ℕ)
abbrev Sid (p : Setup) := Task p × Members p
/-- The rows of a dealing in the batch, and the number of values that the dealers `D` give. -/
def rowsOf (sid : Sid p) : ℕ :=
  min p.rows (p.used (match sid.1 with | .keygen => none | .sign _ _ B => some B) #{i | (sid.2 i).isSome})
def size (sid : Sid p) (D : Finset (Party p)) : ℕ := rowsOf sid * (#D - p.f)
/-- The rest of a program after an event, with a mark if it has locked. An event that does not fit ends it. -/
def Plan.after {S : Type} : Plan S → Event p → Plan S × Bool := fun c e =>
  let c' : Plan S := match c, e with
    | .sum _ k, .sums o => k o | .coin k, .coin r => k r | .echo k, .echoed => k | .show _ _ k, .shown o => k o
    | .tell _ k, .told => k | .ask k, .message m => k m | _, _ => .stop
  match c' with | .lock k => (k, true) | c' => (c', false)
def Plan.run {S : Type} (c : Plan S) (V : View p) : Plan S × Bool :=
  V.foldl (fun x e => let y := x.1.after e; (y.1, x.2 || y.2)) (c, false)

/-! ## The state -/
inductive Statement (p : Setup) | vouch (V : View p) | shares (V : View p) (v : List Fq) | vote
/-- A process: its party and task, the batch that it joined, its transcript, whether it has left the program, and its header. -/
structure Proc (p : Setup) where
  (party : Party p) (task : Task p) (members : Option (Members p)) (view : View p) (halted : Bool) (own : Option (Header p))
/-- `disk` holds the stored shares. `first` lists each opening after a lock at its first release, with the count of attempts that
begin there, newest first. -/
structure State (p : Setup) where
  (procs : List (Proc p)) (said : List (Party p × Sid p × Statement p)) (disclosed : List (Party p × Sid p))
  (disk : List (Party p × Name p × Vec 5 Fq)) (first : List (Sid p × View p × ℕ))
/-- The coins of all processes: the polynomials that each deals. -/
abbrev Coins (p : Setup) := Fin p.procs → Rows p (Poly p)
def Coins.of (ω : Coins p) (n : ℕ) : Rows p (Poly p) := nth ω n
def State.stored (s : State p) (i : Party p) (name : Name p) : Option (Vec 5 Fq) :=
  (s.disk.find? fun x => x.1 = i ∧ x.2.1 = name).map (·.2.2)
/-- The points that member `j` holds from dealer `i`. -/
def pointsOf (ω : Coins p) (M : Members p) (h : Party p → Option (Header p)) (i j : Party p) : Rows p Fq :=
  match (h i).bind (·.points) with
  | some v => v j
  | none => fun t => (trim ((h i).elim 0 (·.rows)) (ω.of ((M i).getD 0)) t).at j
/-- Extraction. Row `t` of the dealers `D` gives `|D| - f` values, by a Vandermonde matrix on the dealers' points. -/
def tape (D : Finset (Party p)) (v : Party p → Rows p Fq) (x : ℕ) : Fq :=
  ∑ i ∈ D, point i ^ (x % (#D - p.f)) * nth (v i) (x / (#D - p.f))
variable (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- The program of a task on `n` extracted values. Signing prepares the attempts that the values fill. -/
def program (n : ℕ) (s1 : Vec 5 Fq) (τ : ℕ → Fq) : Task p → Plan Fq
  | .keygen => if 2944 + 11544 ≤ n then keygen E τ else .stop
  | .sign name w B => if 2944 ≤ n then sign Γ H (name.rho, E name.rho) name.t s1 w (min B ((n - 2944) / Γ.len)) τ else .stop
/-- Where member `j` of the batch `sid` stands after the transcript `V`, and whether it has locked. -/
def node (ω : Coins p) (s : State p) (sid : Sid p) (j : Party p) : View p → Plan Fq × Bool
  | .dealt D h :: V =>
    let s1 := match sid.1 with | .sign name .. => (s.stored j name).getD 0 | _ => 0
    (program Γ H E (size sid D) s1 (tape D fun i => pointsOf ω sid.2 h i j) sid.1).run V
  | _ => (.stop, false)
/-- The statement counts from member `j`: it is listed, and it is corrupt or made the statement in this batch. So counts run over the whole list, and `step`
also lets a process vote before its test. In the specification only the dealers that the test names count, and they vote after their test. -/
def State.valid (s : State p) (sid : Sid p) (x : Statement p) (j : Party p) : Prop :=
  (sid.2 j).isSome ∧ (j ∈ p.C ∨ (j, sid, x) ∈ s.said)
def State.count (s : State p) (sid : Sid p) (x : Statement p) : ℕ := #{j | s.valid sid x j}

/-! ## The oracles and the moves -/
/-- An input of `G`: a batch with a dealer and its points, or with a transcript. -/
abbrev HashIn (p : Setup) := Sid p × (Party p × Option (Party p → Rows p Fq) ⊕ View p)
/-- A pad reads the batch, the transcript, the group, the place of the value and the pair, lower party first. -/
abbrev PadIn (p : Setup) := Sid p × View p × Finset (Party p) × ℕ × Party p × Party p
abbrev Ask (p : Setup) := HashIn p ⊕ PadIn p
abbrev Ask.Reply : Ask p → Type := Two (fun _ => Ext Fq) fun _ => Fq
def Ask.law : (x : Ask p) → PMF x.Reply | .inl _ => unif (Ext Fq) | .inr _ => unif Fq
/-- The number after a move's name is the process that acts.
In `parts`, `groups` stands for a list of one entry for each value of the round, which the adversary writes out: `none` asks for nothing and gets 0,
places past the round are not read, and the move may be repeated. -/
inductive Move (p : Setup)
  | hash (x : HashIn p) | pad (x : PadIn p) | start (i : Party p) (task : Task p) | deal (n : ℕ) (M : Members p)
  | test (n : ℕ) (D : Finset (Party p)) (h : Party p → Option (Header p))
  | parts (n : ℕ) (groups : ℕ → Option (Finset (Party p))) | sums (n : ℕ) (o : List Fq) | coin (n : ℕ)
  | vouch (n : ℕ) | pass (n : ℕ) | release (n : ℕ) | take (n : ℕ) (P : List (Poly p)) | message (n : ℕ) (m : Bytes)
  | vote (n : ℕ) | disclose (n : ℕ)
/-- It returns the name of a stored key, a message and a signature. -/
abbrev Adversary (p : Setup) := Prog (Move p) (fun _ => List Fq) (Name p × Bytes × Sig)

section Host
variable {Q σ : Type} {R : Q → Type}
abbrev Act (p : Setup) (Q : Type) (R : Q → Type) := Prog (Q ⊕ Ask p) (Two R Ask.Reply)
def hashG (x : HashIn p) : Act p Q R (Ext Fq) := call (R := Two R Ask.Reply) (.inr (.inl x))
def padOf (x : PadIn p) : Act p Q R Fq := call (R := Two R Ask.Reply) (.inr (.inr x))
/-- The header of an honest dealer with the polynomials `c`. -/
def header (r : ℕ) (c : Rows p (Poly p)) (γ : Ext Fq) : Header p := ⟨none, fun k => total γ fun t => trim r c t k, γ, r⟩
/-- Member `j`'s part of value `v` in the group `G`: its weighted local value `x`, and pads that cancel in the group's sum. -/
def part (sid : Sid p) (V : View p) (G : Finset (Party p)) (j : Party p) (v : ℕ) (x : Fq) : Act p Q R Fq :=
  (G.erase j).toList.foldlM (fun a i => (fun y => if j < i then a + y else a - y) <$> padOf (sid, V, G, v, min i j, max i j))
    (weight G j * x)
/-- What a process releases after its lock, given the state, the batch, the member, the transcript, the note and its own shares.
The real process releases its shares. A reduction puts other values in their place. -/
abbrev Hook (p : Setup) (Q : Type) (R : Q → Type) (σ : Type) :=
  State p → Sid p → Party p → View p → Note → List Fq → σ → Prog Q R (List Fq × σ)
/-- One step of process `n`, which has joined the batch `sid`. A step that the rules refuse changes nothing, but a failed `test` halts the process, also where
the specification only refuses the delivery. -/
def step (hook : Hook p Q R σ) (ω : Coins p) (n : ℕ) (x : Proc p) (sid : Sid p) (mv : Move p) (s : State p) (z : σ) :
    Act p Q R (List Fq × State p × σ) :=
  let M := sid.2; let j := x.party; let V := x.view
  let (c, locked) := node Γ H E ω s sid j V
  let next (e : Event p) : State p := { s with procs := s.procs.set n { x with view := V ++ [e] } }
  let halt : State p := { s with procs := s.procs.set n { x with halted := true } }
  let say (s : State p) (y : Statement p) : State p := { s with said := (j, sid, y) :: s.said }
  let give (v : List Fq) (note : Note) (s' : State p) : Act p Q R (List Fq × State p × σ) :=
    if locked then (fun y => (y.1, say { s' with first := if ∃ k, (sid, V, k) ∈ s.first then s.first else
        (sid, V, note.length) :: s.first } (.shares V y.1), y.2)) <$>
      (hook s sid j V note v z).via fun a => call (R := Two R Ask.Reply) (.inl a)
    else pure (v, say s' (.shares V v), z)
  match mv, c with
  | .vote _, _ => pure ([], if locked then s else say halt .vote, z)
  | .disclose _, _ => pure <| if (j, sid, .vote) ∈ s.said ∧ p.T ≤ s.count sid .vote then
      ((List.ofFn (ω.of n)).flatMap List.ofFn, { s with disclosed := (j, sid) :: s.disclosed }, z) else ([], s, z)
  | .test _ D h, _ => if x.halted ∨ V ≠ [] then pure ([], s, z) else do
      let γ ← each p.N fun i => hashG (sid, .inl (i, (h i).bind (·.points)))
      let fine (i : Party p) (k : Header p) :=
        (if i ∈ p.C then k.points.isSome ∧ k.gamma = γ i else ∃ m ∈ M i, ∃ y ∈ s.procs[m]?, y.members = some M ∧ y.own = some k) ∧
        ∑ e, point j ^ e.val • k.sigma e = total k.gamma (pointsOf ω M h i j)
      pure ([], if j ∈ D ∧ p.T ≤ #D ∧ ∀ i, if i ∈ D then (M i).isSome ∧ ∃ k ∈ h i, fine i k else h i = none
        then next (.dealt D h) else halt, z)
  | mv, c => if x.halted then pure ([], s, z) else match mv, c, V with
    | .parts _ g, .sum v _, .dealt D _ :: _ =>
      if ∀ i < v.length, ∀ G ∈ g i, G ⊆ D ∧ #G = 2 * p.f + 1 then (·, s, z) <$> (List.range v.length).mapM fun i =>
        match g i with | some G => if j ∈ G then part sid V G j i (v.getD i 0) else pure 0 | none => pure 0
      else pure ([], s, z)
    | .sums _ o, .sum v _, _ => pure ([], if o.length = v.length then next (.sums o) else s, z)
    | .coin _, .coin _, _ => (fun r => ([], next (.coin r), z)) <$> hashG (sid, .inr V)
    | .vouch _, .echo _, _ => pure ([], say s (.vouch V), z)
    | .pass _, .echo _, _ => pure ([], if (j, sid, .vouch V) ∈ s.said ∧ p.T ≤ s.count sid (.vouch V) then next .echoed else s, z)
    | .message _ m, .ask _, _ => pure ([], next (.message m), z)
    | .release _, .show v note _, _ => give v note s
    | .release _, .tell v _, _ => give v [] (next .told)
    | .take _ P, .show v _ k, _ =>
      let fits (i : Party p) := s.valid sid (.shares V (P.map (·.at i))) i
      let o := P.map (· 0)
      pure ([], if P.length = v.length ∧ fits j ∧ 2 * p.f + 1 ≤ #{i | fits i} then
        match k o with
        | .store rho t s1 => { next (.shown o) with disk := s.disk ++ [(j, ⟨M, V ++ [.shown o], rho, t⟩, s1)] }
        | _ => next (.shown o)
      else s, z)
    | _, _, _ => pure ([], s, z)
/-- The process that a move drives. -/
def Move.proc : Move p → ℕ
  | .deal n _ | .test n .. | .parts n _ | .sums n _ | .coin n | .vouch n | .pass n | .release n | .take n _ | .message n _
  | .vote n | .disclose n => n
  | _ => 0
/-- The answer to every move. A dealer shows the corrupt parties their points, and everyone its header. -/
def answer (hook : Hook p Q R σ) (ω : Coins p) : Move p → State p × σ → Act p Q R (List Fq × State p × σ)
  | .hash x, (s, z) => (fun r => (List.ofFn r, s, z)) <$> hashG x
  | .pad x, (s, z) =>
    let known (i : Party p) := i ∈ p.C ∨ (i, x.1) ∈ s.disclosed
    if known x.2.2.2.2.1 ∨ known x.2.2.2.2.2 then (fun r => ([r], s, z)) <$> padOf x else pure ([], s, z)
  | .start i task, (s, z) =>
    let holds : Prop := match task with | .keygen => True | .sign name .. => (s.stored i name).isSome
    pure ([], if i ∉ p.C ∧ s.procs.length < p.procs ∧ holds then
      { s with procs := s.procs ++ [⟨i, task, none, [], false, none⟩] } else s, z)
  | mv, (s, z) => match s.procs[mv.proc]?, mv with
    | none, _ => pure ([], s, z)
    | some x, .deal n M =>
      if x.members = none ∧ M x.party = some n ∧ p.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ p.T + p.f ∧
          ∀ i ∉ p.C, ∀ m ∈ M i, ∃ y ∈ s.procs[m]?, y.party = i ∧ y.task = x.task then do
        let r := rowsOf (x.task, M)
        let k := header r (ω.of n) (← hashG ((x.task, M), .inl (x.party, none)))
        pure (p.C.toList.flatMap (fun i => List.ofFn fun t => (trim r (ω.of n) t).at i) ++ (List.ofFn k.sigma).flatMap List.ofFn,
          { s with procs := s.procs.set n { x with members := some M, own := some k } }, z)
      else pure ([], s, z)
    | some x, mv => x.members.elim (pure ([], s, z)) fun M => step Γ H E hook ω mv.proc x (x.task, M) mv s z
/-- Runs the adversary on fresh coins, with `G` and the pads as private random oracles. -/
def play (hook : Coins p → Hook p Q R σ) (z : σ) (𝒜 : Adversary p) : Prog Q R ((Name p × Bytes × Sig) × State p × σ) := do
  let ω ← sample (unif (Coins p))
  aside Ask.law (𝒜.serve (answer Γ H E (hook ω) ω) (⟨[], [], [], [], []⟩, z))
end Host

/-! ## The game -/
/-- The key generations in which an honest share of `ρ` has left, oldest first. -/
def State.born (s : State p) : List (Members p) :=
  (s.first.reverse.filterMap fun x => match x.1.1 with | .keygen => some x.1.2 | _ => none).eraseDups
/-- Enough members vouched for the message at one place of one batch under this name. Corrupt parties count, listed or not. -/
def State.Excused (s : State p) (name : Name p) (m : Bytes) : Prop :=
  ∃ w B M V, p.T ≤ #p.C + #{j | (j, (Task.sign name w B, M), Statement.vouch (V ++ [.message m])) ∈ s.said}
/-- The adversary wins with a signature that the stock verifier accepts, under a key that an honest party stored, on a message
with no excuse, in a run with at most `NG` key generations that opened `ρ` and at most `N` attempts that were opened. -/
def game (NG N : ℕ) (𝒜 : Adversary p) : (World.plain H E).Prog Prop := do
  let ((name, m, σ), s, _) ← play Γ H E (fun _ _ _ _ _ _ v z => pure (v, z)) () 𝒜
  pure ((← accepts (World.plain H E).hash 55 (.of (name.rho, E name.rho) name.t) m σ) ∧ (∃ i, (s.stored i name).isSome) ∧
    ¬ s.Excused name m ∧ s.born.length ≤ NG ∧ (s.first.map (·.2.2)).sum ≤ N)

/-! ## The reduction -/
section Reduction
variable {Q : Type} {R : Q → Type}
/-- Any set of `f` parties that holds `C`. -/
def Setup.padded (p : Setup) : Finset (Party p) := epsilon fun C' => p.C ⊆ C' ∧ #C' = p.f
/-- The shares that member `j` would release after the transcript `V`. -/
def sharesAt (ω : Coins p) (s : State p) (sid : Sid p) (V : View p) (j : Party p) : List Fq :=
  match (node Γ H E ω s sid j V).1 with | .show v .. => v | .tell v _ => v | _ => []
/-- Member `j`'s shares, moved so that they open to `o` and keep their values at the padded corrupt set. The value that they
hold now is interpolated from the honest members that accepted the same dealings. -/
def moved (ω : Coins p) (s : State p) (sid : Sid p) (V : View p) (j : Party p) (o : List Fq) : List Fq :=
  let G : Finset (Party p) := {a | a ∉ p.C ∧ ∃ n ∈ sid.2 a, ∃ y ∈ s.procs[n]?, y.members = some sid.2 ∧ y.view.head? = V.head?}
  (sharesAt Γ H E ω s sid V j).mapIdx fun i x => x + (∏ c ∈ p.padded, (1 - point j * (point c)⁻¹)) *
    (o.getD i 0 - ∑ a ∈ G, weight G a * (sharesAt Γ H E ω s sid V a).getD i 0)
/-- The vectors that a set of attempts opens from the transcript `V` on, given the openings of each attempt. -/
def script (sid : Sid p) (os : List (List (List Fq))) : List (Sid p × View p × List Fq) → ℕ → View p → List (Sid p × View p × List Fq)
  | z, 0, V => (os.find? (Γ.joint < ·.length)).elim z fun o => (sid, V, o.getD Γ.joint []) :: z
  | z, k + 1, V => let o := os.flatMap (·.getD (Γ.joint - (k + 1)) [])
    script sid os ((sid, V, o) :: z) k (V ++ [.shown o])
/-- The hook for key generation number `g`. There it opens `ρ` and `t` of the given key. In batches that sign under that key it asks
`attempt` for the openings of each attempt, at the first release and `N` times at most. A set that would pass `N` opens zeros, in a run past the cap of `game`. All else is real. -/
def planted (g N : ℕ) (rho : Rho) (t : Vec 6 Fq) (attempt : List Fq × Bytes → Prog Q R (List (List Fq))) (ω : Coins p) :
    Hook p Q R (List (Sid p × View p × List Fq) × ℕ) := fun s sid j V note v z =>
  match sid.1 with
  | .keygen => pure (if (s.born ++ [sid.2])[g]? ≠ some sid.2 ∨ sid.2 ∈ s.born.take g then v else moved Γ H E ω s sid V j <|
      if V.getLast? = some .echoed then List.ofFn fun k : Fin 16 => ((nth rho (2 * k)).val + 256 * (nth rho (2 * k + 1)).val : ℕ)
      else List.ofFn t, z)
  | .sign name .. => if s.born[g]? ≠ some name.members then pure (v, z) else do
      let z ← if note = [] ∨ (∃ o, (sid, V, o) ∈ z.1) ∨ N < z.2 + note.length then pure z
        else (fun os => (script Γ sid os z.1 Γ.joint V, z.2 + note.length)) <$> note.mapM attempt
      pure (moved Γ H E ω s sid V j ((z.1.find? fun y => y.1 = sid ∧ y.2.1 = V).elim [] (·.2.2)), z)
end Reduction
/-- The forger of the online game. It runs all steps before a lock as they are, on coins of its own, which it draws for all `p.procs` processes at the start. -/
def toOnline (g N : ℕ) (𝒜 : Adversary p) : Online.Forger (.plain H E) := fun pk =>
  (·.1.2) <$> play gyre H E (planted gyre H E g N pk.1.1 pk.2 fun x =>
    let d : Vec 6 Fq := fun k => x.1.getD k 0
    openings d <$> call (R := Two _ fun _ => Online.Shown) (Sum.inr (d, x.2))) ([], 0) 𝒜

/-! ## The claims -/
/-- The adversary calls `G` at most `qG` times and drives at most `a` steps of processes. -/
def Bounded (𝒜 : Adversary p) (qG a : ℕ) : Prop :=
  𝒜.Calls (· matches .hash _) qG ∧ 𝒜.Calls (fun x => !(x matches .hash _ || x matches .pad _)) a
/-- The chance that one value of `G` lets a false dealing or a false product pass. A set of `f + 2` listed members whose points fit
no polynomial passes at a root of a polynomial of degree `rows`. Joining at most `16^6` claims, or one fold, fails at fewer roots. -/
def luck (p : Setup) : ℝ := ((min (p.T + p.f) p.N).choose (p.f + 2) * p.rows + 16 ^ 6) / (q : ℝ) ^ 16
/-- A forger against the engine gives a forger in the online game, for one of its key generations. -/
def Realizes : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N qG a : ℕ), p.Ok → Bounded 𝒜 qG a →
  let W := World.plain H E
  W.Pr (game gyre H E NG N 𝒜) ≤ ∑ g ∈ range NG, W.Pr (Online.game W false (toOnline H E g N 𝒜)) + (qG + p.N * a) * luck p ∧
  ∀ g, Online.Starts W (toOnline H E g N 𝒜) N
/-- From the engine to the stock signer and ML-DSA-65's own MLWE instance. -/
def Unforgeable : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N qG a L : ℕ), p.Ok → Bounded 𝒜 qG a → 6 ≤ L →
  let W := World.plain H E
  W.Pr (game gyre H E NG N 𝒜) ≤ ∑ g ∈ range NG, (W.euf65 true L (Online.toStock W L (toOnline H E g N 𝒜)) +
      ∑ τ ∈ range N, W.mlwe65 (Online.toMlwe W false L (toOnline H E g N 𝒜) τ)) +
    NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299) + (qG + p.N * a) * luck p
/-- False shares cannot stop an opening. But for luck, the shares that honest members release at one transcript lie on polynomials
of degree `f`. So once `2f + 1` honest members have released, the rule for `take` accepts these polynomials at each of them. -/
def Fits : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (qG a : ℕ), p.Ok → Bounded 𝒜 qG a → (World.plain H E).Pr (do
    let (_, s, _) ← play gyre H E (fun _ _ _ _ _ _ v z => pure (v, z)) () 𝒜
    pure (∃ sid V, ¬ ∃ P : List (Poly p), ∀ j v, (j, sid, .shares V v) ∈ s.said → v = P.map (·.at j))) ≤ (qG + p.N * a) * luck p
/-- With at most `2^20` rows the luck of one query is under `2^-220`, and with at most `2^24` rows under `2^-217`. -/
def Small : Prop := ∀ p : Setup, p.Ok → (p.rows ≤ 2 ^ 20 → luck p ≤ 1 / 2 ^ 220) ∧ (p.rows ≤ 2 ^ 24 → luck p ≤ 1 / 2 ^ 217)
end Gyre.Engine
