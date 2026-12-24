import Gyre.Engine.Statement.Game
/-! # Gyre's engine with many committees and resharing

This is the game of `Gyre.Engine` with three additions. Each task names its committee, with its own points, threshold and bound.
A *resharing* moves a key from the committee that holds it to a new one. The corrupt set is fixed, and a key is protected while
each committee that takes it from a fit one holds at most its bound of corrupt parties. The ideal parts are those of `Gyre.Engine`,
and a share for a newcomer travels on an ideal channel, signed with its batch.

The names with one root form a tree, since a sharing can move more than once. Protection reads the whole tree. It ends when an
honest holder sends shares to an unfit committee, and each fit committee in the tree signs at its own threshold, however low.
So callers must approve each move: a `start` or `receive` stands for that approval. A newcomer that joins under a name with an
unfit committee on its path from the root may store anything, and the claims say nothing of such names. Since the corrupt set is fixed and nothing is erased,
the claims show no gain from refreshing shares, and old committees can sign for as long as they run. As in `Gyre.Engine`, the
target is the stock game with `t` given, and no claim here says that a batch ends. `G` is called classically here, `Quantum.lean`
lifts that, and `Strong.lean` has the strong form. The caps `NG` and `N` count all keys and all committees, fit or not. The mean over
`ρ` is an assumption on a fixed ExpandA. The bounds are void for committees far above 128 members. -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext keygen sign gyre header)
open scoped BigOperators

/-- `N` parties in all, committees of at most `largest` members with bounds up to `degree`, and the corrupt set. So in this file
`p.T` caps the size of a committee and `p.f` its bound. -/
def world (N largest degree rows procs : ℕ) (C : Finset (Fin N)) (used : ℕ → ℕ → ℕ := fun r _ => r) : Setup :=
  ⟨N, largest, degree, rows, procs, C, fun r => used (r.getD 0)⟩
variable {p : Setup}
structure Committee (p : Setup) where (members : Finset (Party p)) (point : Party p → Fq) (T f : ℕ)
/-- What every party of this game checks of a committee. The specification also asks for `1 ≤ f`, which this test leaves out. -/
def Committee.Ok (c : Committee p) : Prop := #c.members ≤ p.T ∧ 2 * c.f + 1 ≤ c.T ∧ c.T ≤ #c.members ∧ c.f ≤ p.f ∧
  Set.InjOn c.point c.members ∧ ∀ j ∈ c.members, c.point j ≠ 0
/-- At most `f` members are corrupt. -/
def Committee.Fit (c : Committee p) : Prop := #(p.C ∩ c.members) ≤ c.f
def Committee.at (c : Committee p) (P : Poly p) (j : Party p) : Fq := ∑ k, P k * c.point j ^ k.val
/-- The coefficients up to degree `f`. -/
def Committee.cut {β : Type} [Zero β] (c : Committee p) (P : Fin (p.f + 1) → β) : Fin (p.f + 1) → β :=
  fun k => if k.val ≤ c.f then P k else 0
def Committee.weight (c : Committee p) (G : Finset (Party p)) (j : Party p) : Fq :=
  ∏ i ∈ G.erase j, c.point i * (c.point i - c.point j)⁻¹

/-! ## Names and tasks -/
/-- A sharing is named by the batch that made it: its committee, rows, members and transcript. -/
inductive Name (p : Setup)
  | born (c : Committee p) (rows : ℕ) (M : Members p) (V : View p) (rho : Rho) (t : Vec 6 Fq)
  | moved (old : Name p) (c : Committee p) (rows : ℕ) (M : Members p) (V : View p)
inductive Kind (p : Setup) | keygen (c : Committee p) | sign (name : Name p) (w B : ℕ) | reshare (old : Name p) (new : Committee p)
structure Task (p : Setup) where (kind : Kind p) (rows : ℕ)
abbrev Sid (p : Setup) := Task p × Members p
def Name.com : Name p → Committee p | .born c .. => c | .moved _ c .. => c
def Name.root : Name p → Name p | .moved old .. => old.root | n => n
def Name.key : Name p → Rho × Vec 6 Fq | .born _ _ _ _ rho t => (rho, t) | .moved old .. => old.key
def Name.sid : Name p → Sid p | .born c r M .. => (⟨.keygen c, r⟩, M) | .moved old c r M _ => (⟨.reshare old c, r⟩, M)
def Name.Fit : Name p → Prop | .born c .. => c.Fit | .moved old c .. => old.Fit ∧ c.Fit
def Task.name (x : Task p) : Option (Name p) := match x.kind with | .keygen _ => none | .sign n .. => some n | .reshare n _ => some n
/-- The committee that runs the task. -/
def Task.com (x : Task p) : Committee p := match x.kind with | .keygen c => c | .sign n .. => n.com | .reshare n _ => n.com
def Task.Ok (x : Task p) : Prop := x.com.Ok ∧ match x.kind with | .reshare _ c => c.Ok | _ => True
/-- The committee that runs the task, and each one before it, is within its bound. -/
def Task.Fit (x : Task p) : Prop := match x.kind with | .keygen c => c.Fit | .sign n .. => n.Fit | .reshare n _ => n.Fit
/-- The rows of a dealing follow from the task's setting `rows` and the number of listed members. -/
def rowsOf (sid : Sid p) : ℕ := min p.rows (p.used (some sid.1.rows) #{i | (sid.2 i).isSome})
def size (sid : Sid p) (D : Finset (Party p)) : ℕ := rowsOf sid * (#D - sid.1.com.f)

/-! ## The state -/
structure Proc (p : Setup) where
  (party : Party p) (task : Task p) (members : Option (Members p)) (view : View p) (halted : Bool) (own : Option (Header p))
structure State (p : Setup) where
  (procs : List (Proc p)) (said : List (Party p × Sid p × Statement p)) (disclosed : List (Party p × Sid p))
  (disk : List (Party p × Name p × Vec 5 Fq)) (first : List (Sid p × View p × ℕ))
def State.stored (s : State p) (i : Party p) (name : Name p) : Option (Vec 5 Fq) :=
  (s.disk.find? fun x => x.1 = i ∧ x.2.1 = name).map (·.2.2)
/-- The polynomials that process `n` deals for the committee `c`. -/
def dealt (ω : Coins p) (c : Committee p) (n : ℕ) : Rows p (Poly p) := fun t => c.cut (ω.of n t)
def pointsOf (ω : Coins p) (sid : Sid p) (h : Party p → Option (Header p)) (i j : Party p) : Rows p Fq :=
  match (h i).bind (·.points) with
  | some v => v j
  | none => fun t => sid.1.com.at (trim (rowsOf sid) (dealt ω sid.1.com ((sid.2 i).getD 0)) t) j
def tape (c : Committee p) (D : Finset (Party p)) (v : Party p → Rows p Fq) (x : ℕ) : Fq :=
  ∑ i ∈ D, c.point i ^ (x % (#D - c.f)) * nth (v i) (x / (#D - c.f))
/-- The share of newcomer `j`: `s₁ + ∑_k j^k v_k`, with the vectors `v_k` from the tape. -/
def gift {S : Type} [CommRing S] [Algebra Fq S] (new : Committee p) (s1 : Vec 5 S) (τ : ℕ → S) (j : Party p) : List S :=
  List.ofFn fun i : Fin (5 * 256) => s1 i + ∑ k ∈ range new.f, new.point j ^ (k + 1) • τ (1280 * k + i)
variable (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- A resharing has no product. It locks on its first echo, and after the second it sends the shares of all parties in order. -/
def program {S : Type} [CommRing S] [Algebra Fq S] (n : ℕ) (s1 : Vec 5 S) (τ : ℕ → S) : Kind p → Plan S
  | .keygen _ => if 2944 + 11544 ≤ n then keygen E τ else .stop
  | .sign name w B =>
    if 2944 ≤ n then sign Γ H (name.key.1, E name.key.1) name.key.2 s1 w (min B ((n - 2944) / Γ.len)) τ else .stop
  | .reshare _ new => if 1280 * new.f ≤ n then
      .echo (.lock (.echo (.tell ((List.finRange p.N).flatMap (gift new s1 τ)) .stop))) else .stop
def node (ω : Coins p) (s : State p) (sid : Sid p) (j : Party p) : View p → Plan Fq × Bool
  | .dealt D h :: V => (program Γ H E (size sid D) ((sid.1.name.bind (s.stored j)).getD 0)
      (tape sid.1.com D fun i => pointsOf ω sid h i j) sid.1.kind).run V
  | _ => (.stop, false)
def State.valid (s : State p) (sid : Sid p) (x : Statement p) (j : Party p) : Prop :=
  (sid.2 j).isSome ∧ (j ∈ p.C ∨ (j, sid, x) ∈ s.said)
def State.count (s : State p) (sid : Sid p) (x : Statement p) : ℕ := #{j | s.valid sid x j}
/-- The shares that a node sends. -/
def _root_.Gyre.Engine.Plan.sent : Plan Fq → List Fq | .show v .. => v | .tell v _ => v | _ => []
/-- The slice of party `j` in the vector of a resharing. -/
def slice (v : List Fq) (j : Party p) : List Fq := (v.drop (1280 * j.val)).take 1280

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
  | receive (j : Party p) (sid : Sid p) (V : View p) (J : Finset (Party p)) (v : Party p → List Fq)
/-- It returns the name of a stored key, a message and a signature. -/
abbrev Adversary (p : Setup) := Prog (Move p) (fun _ => List Fq) (Name p × Bytes × Sig)

section Host
variable {Q σ : Type} {R : Q → Type}
abbrev Act (p : Setup) (Q : Type) (R : Q → Type) := Prog (Q ⊕ Ask p) (Two R Ask.Reply)
def hashG (x : HashIn p) : Act p Q R (Ext Fq) := call (R := Two R Ask.Reply) (.inr (.inl x))
def padOf (x : PadIn p) : Act p Q R Fq := call (R := Two R Ask.Reply) (.inr (.inr x))
/-- Member `j`'s part of value `v` in the group `G`: its weighted local value `x`, and pads that cancel in the group's sum. -/
def part (sid : Sid p) (V : View p) (G : Finset (Party p)) (j : Party p) (v : ℕ) (x : Fq) : Act p Q R Fq :=
  (G.erase j).toList.foldlM (fun a i => (fun y => if j < i then a + y else a - y) <$> padOf (sid, V, G, v, min i j, max i j))
    (sid.1.com.weight G j * x)
/-- What a process releases after its lock, given the state, the batch, the member, the transcript, the note and its own shares.
The real process releases its shares. A reduction puts other values in their place. -/
abbrev Hook (p : Setup) (Q : Type) (R : Q → Type) (σ : Type) :=
  State p → Sid p → Party p → View p → Note → List Fq → σ → Prog Q R (List Fq × σ)
/-- One step of process `n`, which has joined the batch `sid`. A step that the rules refuse changes nothing, but a failed `test` halts the process, also where
the specification only refuses the delivery. -/
def step (hook : Hook p Q R σ) (ω : Coins p) (n : ℕ) (x : Proc p) (sid : Sid p) (mv : Move p) (s : State p) (z : σ) :
    Act p Q R (List Fq × State p × σ) :=
  let M := sid.2; let j := x.party; let V := x.view; let com := sid.1.com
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
  | .disclose _, _ => pure <| if (j, sid, .vote) ∈ s.said ∧ com.T ≤ s.count sid .vote then
      ((List.ofFn (ω.of n)).flatMap List.ofFn, { s with disclosed := (j, sid) :: s.disclosed }, z) else ([], s, z)
  | .test _ D h, _ => if x.halted ∨ V ≠ [] then pure ([], s, z) else do
      let γ ← each p.N fun i => if i ∈ p.C ∩ com.members then hashG (sid, .inl (i, (h i).bind (·.points))) else pure 0
      let fine (i : Party p) (k : Header p) :=
        (if i ∈ p.C then k.points.isSome ∧ k.gamma = γ i ∧ com.cut k.sigma = k.sigma else ∃ m ∈ M i, ∃ y ∈ s.procs[m]?, y.members = some M ∧ y.own = some k) ∧
        ∑ e, com.point j ^ e.val • k.sigma e = total k.gamma (pointsOf ω sid h i j)
      pure ([], if j ∈ D ∧ com.T ≤ #D ∧ ∀ i, if i ∈ D then (M i).isSome ∧ ∃ k ∈ h i, fine i k else h i = none
        then next (.dealt D h) else halt, z)
  | mv, c => if x.halted then pure ([], s, z) else match mv, c, V with
    | .parts _ g, .sum v _, .dealt D _ :: _ =>
      if ∀ i < v.length, ∀ G ∈ g i, G ⊆ D ∧ #G = 2 * com.f + 1 then (·, s, z) <$> (List.range v.length).mapM fun i =>
        match g i with | some G => if j ∈ G then part sid V G j i (v.getD i 0) else pure 0 | none => pure 0
      else pure ([], s, z)
    | .sums _ o, .sum v _, _ => pure ([], if o.length = v.length then next (.sums o) else s, z)
    | .coin _, .coin _, _ => (fun r => ([], next (.coin r), z)) <$> hashG (sid, .inr V)
    | .vouch _, .echo _, _ => pure ([], say s (.vouch V), z)
    | .pass _, .echo _, _ => pure ([], if (j, sid, .vouch V) ∈ s.said ∧ com.T ≤ s.count sid (.vouch V) then next .echoed else s, z)
    | .message _ m, .ask _, _ => pure ([], next (.message m), z)
    | .release _, .show v note _, _ => give v note s
    | .release _, .tell v _, _ => match sid.1.kind with
      | .reshare _ new => pure ((p.C ∩ new.members).toList.flatMap (slice v),
          say { next .told with first := if ∃ k, (sid, V, k) ∈ s.first then s.first else (sid, V, 0) :: s.first } (.shares V []), z)
      | _ => give v [] (next .told)
    | .take _ P, .show v _ k, _ =>
      let fits (i : Party p) := s.valid sid (.shares V (P.map (com.at · i))) i
      let o := P.map (· 0)
      pure ([], if P.length = v.length ∧ (∀ c ∈ P, com.cut c = c) ∧ fits j ∧ 2 * com.f + 1 ≤ #{i | fits i} then
        match k o with
        | .store rho t s1 => { next (.shown o) with disk := s.disk ++ [(j, .born com sid.1.rows M (V ++ [.shown o]) rho t, s1)] }
        | _ => next (.shown o)
      else s, z)
    | _, _, _ => pure ([], s, z)
/-- The process that a move drives. -/
def Move.proc : Move p → ℕ
  | .deal n _ | .test n .. | .parts n _ | .sums n _ | .coin n | .vouch n | .pass n | .release n | .take n _ | .message n _
  | .vote n | .disclose n => n
  | _ => 0
/-- The share that a newcomer takes from the vectors `v` of the givers `J`, by unique decoding. A set of givers fits if their vectors lie
on polynomials of degree `f` at most. The newcomer needs a fitting set of `max (2 f + 1) (#J - f)` givers, so at least `2 f + 1` givers and all
but `f` must fit, and its share is the value at 0. Two such sets have `f + 1` givers in common, so their polynomials are equal and the share
does not depend on the set. The list of subsets only describes the result, and no party or reduction searches it. At most
`(#J - f - 1) / 2` givers are left out, which is within the unique decoding radius of the Reed–Solomon code. So a decoder such as
Berlekamp–Welch finds the polynomials entry by entry in polynomial time, and a count of the givers that lie on all of them decides. -/
def pick (c : Committee p) (J : Finset (Party p)) (v : Party p → List Fq) : Option (Vec 5 Fq) :=
  let fit (G : Finset (Party p)) (P : Fin (5 * 256) → Poly p) :=
    ∀ k, c.cut (P k) = P k ∧ ∀ i ∈ G, c.at (P k) i = (v i).getD k 0
  ((J.powersetCard (max (2 * c.f + 1) (#J - c.f))).filter fun G => ∃ P, fit G P).toList.head?.map fun G k => epsilon (fit G) k 0
/-- The answer to every move. A dealer shows the corrupt parties their points, and everyone its header. In `receive` the adversary
names any set `J` of old members that are corrupt or have sent their shares, and the vectors of the corrupt ones. The reply tells it
whether the newcomer stored a share: `[1]` if so, and `[]` if not. -/
def answer (hook : Hook p Q R σ) (ω : Coins p) : Move p → State p × σ → Act p Q R (List Fq × State p × σ)
  | .hash x, (s, z) => (fun r => (List.ofFn r, s, z)) <$> hashG x
  | .pad x, (s, z) =>
    let known (i : Party p) := i ∈ p.C ∨ (i, x.1) ∈ s.disclosed
    if known x.2.2.2.2.1 ∨ known x.2.2.2.2.2 then (fun r => ([r], s, z)) <$> padOf x else pure ([], s, z)
  | .start i task, (s, z) =>
    pure ([], if i ∉ p.C ∧ s.procs.length < p.procs ∧ task.Ok ∧ i ∈ task.com.members ∧ ∀ n ∈ task.name, (s.stored i n).isSome then
      { s with procs := s.procs ++ [⟨i, task, none, [], false, none⟩] } else s, z)
  | .receive j sid V J v, (s, z) => pure <| match sid.1.kind with
    | .reshare old new =>
      let from' (i : Party p) := if i ∈ p.C then v i else slice (node Γ H E ω s sid i V).1.sent j
      if j ∉ p.C ∧ j ∈ new.members ∧ sid.1.Ok ∧ J ⊆ old.com.members ∧ ∀ i ∈ J, i ∈ p.C ∨ (i, sid, .shares V []) ∈ s.said then
        (pick old.com J from').elim ([], s, z) fun x =>
          ([1], { s with disk := s.disk ++ [(j, .moved old new sid.1.rows sid.2 V, x)] }, z)
      else ([], s, z)
    | _ => ([], s, z)
  | mv, (s, z) => match s.procs[mv.proc]?, mv with
    | none, _ => pure ([], s, z)
    | some x, .deal n M =>
      if x.members = none ∧ M x.party = some n ∧ (∀ i, (M i).isSome → i ∈ x.task.com.members) ∧
          x.task.com.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ x.task.com.T + x.task.com.f ∧
          ∀ i ∉ p.C, ∀ m ∈ M i, ∃ y ∈ s.procs[m]?, y.party = i ∧ y.task = x.task then do
        let r := rowsOf (x.task, M)
        let c := dealt ω x.task.com n
        let k := header r c (← hashG ((x.task, M), .inl (x.party, none)))
        pure ((p.C ∩ x.task.com.members).toList.flatMap (fun i => List.ofFn fun t => x.task.com.at (trim r c t) i) ++ (List.ofFn k.sigma).flatMap List.ofFn,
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
def State.born (s : State p) : List (Sid p) :=
  (s.first.reverse.filterMap fun x => match x.1.1.kind with | .keygen _ => some x.1 | _ => none).eraseDups
/-- The key was made within the bound, and no honest holder has sent shares from a fit committee in its tree to an unfit one. -/
def State.Protects (s : State p) (root : Name p) : Prop :=
  root.Fit ∧ ∀ x ∈ s.first, ∀ old new, x.1.1.kind = .reshare old new → old.root = root → old.Fit → new.Fit
/-- Enough members of one fit committee in the tree vouched for the message at one place of one batch. -/
def State.Excused (s : State p) (root : Name p) (m : Bytes) : Prop := ∃ name w B r M V, name.root = root ∧ name.com.Ok ∧ name.Fit ∧
  name.com.T ≤ #(p.C ∩ name.com.members) + #{j | (j, (⟨.sign name w B, r⟩, M), Statement.vouch (V ++ [.message m])) ∈ s.said}
/-- The adversary wins with a valid signature under a protected key that an honest party holds under a fit name, on a message with no
excuse, within the caps on key generations and attempts. -/
def game (NG N : ℕ) (𝒜 : Adversary p) : (World.plain H E).Prog Prop := do
  let ((name, m, σ), s, _) ← play Γ H E (fun _ _ _ _ _ _ v z => pure (v, z)) () 𝒜
  pure ((← accepts (World.plain H E).hash 55 (.of (name.key.1, E name.key.1) name.key.2) m σ) ∧ (∃ i, (s.stored i name).isSome) ∧
    name.Fit ∧ s.Protects name.root ∧ ¬ s.Excused name.root m ∧ s.born.length ≤ NG ∧ (s.first.map (·.2.2)).sum ≤ N)

/-! ## The reduction -/
section Reduction
variable {Q : Type} {R : Q → Type}
/-- Any set of `f` members that holds the corrupt ones. -/
def Committee.padded (c : Committee p) : Finset (Party p) := epsilon fun C' => p.C ∩ c.members ⊆ C' ∧ C' ⊆ c.members ∧ #C' = c.f
/-- The shares that member `j` would release after the transcript `V`. -/
def sharesAt (ω : Coins p) (s : State p) (sid : Sid p) (V : View p) (j : Party p) : List Fq :=
  (node Γ H E ω s sid j V).1.sent
/-- Member `j`'s shares, moved so that they open to `o` and keep their values at the padded corrupt set. The value that they
hold now is interpolated from the honest members that accepted the same dealings. -/
def moved (ω : Coins p) (s : State p) (sid : Sid p) (V : View p) (j : Party p) (o : List Fq) : List Fq :=
  let G : Finset (Party p) := {a | a ∉ p.C ∧ ∃ n ∈ sid.2 a, ∃ y ∈ s.procs[n]?, y.members = some sid.2 ∧ y.view.head? = V.head?}
  (sharesAt Γ H E ω s sid V j).mapIdx fun i x => x + (∏ c ∈ sid.1.com.padded, (1 - sid.1.com.point j * (sid.1.com.point c)⁻¹)) *
    (o.getD i 0 - ∑ a ∈ G, sid.1.com.weight G a * (sharesAt Γ H E ω s sid V a).getD i 0)
/-- The vectors that a set of attempts opens from the transcript `V` on, given the openings of each attempt. -/
def script (sid : Sid p) (os : List (List (List Fq))) : List (Sid p × View p × List Fq) → ℕ → View p → List (Sid p × View p × List Fq)
  | z, 0, V => (os.find? (Γ.joint < ·.length)).elim z fun o => (sid, V, o.getD Γ.joint []) :: z
  | z, k + 1, V => let o := os.flatMap (·.getD (Γ.joint - (k + 1)) [])
    script sid os ((sid, V, o) :: z) k (V ++ [.shown o])
/-- The hook for key generation number `g`. There it opens `ρ` and `t` of the given key. In batches that sign under a fit name of that key it asks
`attempt` for the openings of each attempt, at the first release and `N` times at most. A set that would pass `N` opens zeros, in a run past the cap of `game`. All else is real. -/
def planted (g N : ℕ) (rho : Rho) (t : Vec 6 Fq) (attempt : List Fq × Bytes → Prog Q R (List (List Fq))) (ω : Coins p) :
    Hook p Q R (List (Sid p × View p × List Fq) × ℕ) := fun s sid j V note v z =>
  match sid.1.kind with
  | .keygen _ => pure (if (s.born ++ [sid])[g]? ≠ some sid ∨ sid ∈ s.born.take g then v else moved Γ H E ω s sid V j <|
      if V.getLast? = some .echoed then List.ofFn fun k : Fin 16 => ((nth rho (2 * k)).val + 256 * (nth rho (2 * k + 1)).val : ℕ)
      else List.ofFn t, z)
  | .reshare .. => pure (v, z)
  | .sign name .. => if s.born[g]? ≠ some name.root.sid ∨ ¬ name.Fit then pure (v, z) else do
      let z ← if note = [] ∨ (∃ o, (sid, V, o) ∈ z.1) ∨ N < z.2 + note.length then pure z
        else (fun os => (script Γ sid os z.1 Γ.joint V, z.2 + note.length)) <$> note.mapM attempt
      pure (moved Γ H E ω s sid V j ((z.1.find? fun y => y.1 = sid ∧ y.2.1 = V).elim [] (·.2.2)), z)
end Reduction
/-- The forger of the online game. It runs all steps before a lock as they are, on coins of its own. -/
def toOnline (g N : ℕ) (𝒜 : Adversary p) : Online.Forger (.plain H E) := fun pk =>
  (·.1.2) <$> play gyre H E (planted gyre H E g N pk.1.1 pk.2 fun x =>
    let d : Vec 6 Fq := fun k => x.1.getD k 0
    openings d <$> call (R := Two _ fun _ => Online.Shown) (Sum.inr (d, x.2))) ([], 0) 𝒜

/-! ## The claims -/
/-- The adversary calls `G` at most `qG` times and drives at most `a` other steps. -/
def Bounded (𝒜 : Adversary p) (qG a : ℕ) : Prop :=
  𝒜.Calls (· matches .hash _) qG ∧ 𝒜.Calls (fun x => !(x matches .hash _ || x matches .pad _)) a
/-- As in `Gyre.Engine`, for the largest committee and the largest bound. -/
def luck (p : Setup) : ℝ := (p.T.choose (min (p.f + 2) (p.T / 2)) * p.rows + 16 ^ 6) / (q : ℝ) ^ 16
/-- A forger against the engine with resharing gives a forger in the online game, for one of its key generations. -/
def Realizes : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N qG a : ℕ), Bounded 𝒜 qG a →
  let W := World.plain H E
  W.Pr (game gyre H E NG N 𝒜) ≤ ∑ g ∈ range NG, W.Pr (Online.game W false (toOnline H E g N 𝒜)) + (qG + p.T * a) * luck p ∧
  ∀ g, Online.Starts W (toOnline H E g N 𝒜) N
/-- Down to the stock signer, one term of ML-DSA-65's own MLWE instance for each attempt, and the statistical term of ExpandA. -/
def Unforgeable : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N qG a L : ℕ), Bounded 𝒜 qG a → 6 ≤ L →
  let W := World.plain H E
  W.Pr (game gyre H E NG N 𝒜) ≤ ∑ g ∈ range NG, (W.euf65 true L (Online.toStock W L (toOnline H E g N 𝒜)) +
      ∑ τ ∈ range N, W.mlwe65 (Online.toMlwe W false L (toOnline H E g N 𝒜) τ)) +
    NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299) + (qG + p.T * a) * luck p
/-- Both parts have coefficients in `[-4, 4]`. -/
def Short (key : Pair) : Prop := Common.size key.1 ≤ 4 ∧ Common.size key.2 ≤ 4
/-- In key generation and signing, but for luck, the shares that honest members of a fit batch open at one transcript lie on polynomials of the committee's degree. -/
def Fits : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (qG a : ℕ), Bounded 𝒜 qG a → (World.plain H E).Pr (do
    let (_, s, _) ← play gyre H E (fun _ _ _ _ _ _ v z => pure (v, z)) () 𝒜
    pure (∃ sid : Sid p, ∃ V, sid.1.Fit ∧ ¬ ∃ P : List (Poly p), (∀ c ∈ P, sid.1.com.cut c = c) ∧
      ∀ j v, (j, sid, .shares V v) ∈ s.said → v = P.map (sid.1.com.at · j))) ≤ (qG + p.T * a) * luck p
/-- A resharing keeps the key. But for luck, the shares stored under all fit names with one root lie on polynomials whose secret is
the short `s₁` of the root's public key. A name binds its secret once `f + 1` honest parties store it. -/
def Keeps : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (qG a : ℕ), Bounded 𝒜 qG a → (World.plain H E).Pr (do
    let (_, s, _) ← play gyre H E (fun _ _ _ _ _ _ v z => pure (v, z)) () 𝒜
    pure (∃ x ∈ s.disk, x.2.1.Fit ∧ ¬ ∃ key : Pair, Short key ∧ x.2.1.key.2 = image (E x.2.1.key.1) key ∧
      ∀ name : Name p, name.Fit → name.root = x.2.1.root → ∃ P : Fin (5 * 256) → Poly p, ∀ k,
      name.com.cut (P k) = P k ∧ ((∃ j, (s.stored j name).isSome) → P k 0 = modq key.1 k) ∧ ∀ j v, (j, name, v) ∈ s.disk → v k = name.com.at (P k) j)) ≤ (qG + p.T * a) * luck p
/-- With committees of at most 128 members the luck of one query is under `2^-220` for `2^20` rows, and under `2^-217` for `2^24`. -/
def Small : Prop := ∀ p : Setup, p.T ≤ 128 → (p.rows ≤ 2 ^ 20 → luck p ≤ 1 / 2 ^ 220) ∧ (p.rows ≤ 2 ^ 24 → luck p ≤ 1 / 2 ^ 217)
end Gyre.Reshare
