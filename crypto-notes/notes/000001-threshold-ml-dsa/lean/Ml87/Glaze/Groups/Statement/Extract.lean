import Ml87.Glaze.Groups.Statement.Ahead
-- A copy of `Ml87.Glaze.Joined.Statement.Extract` for keys on small groups.
/-! # The joined form with its pool and its argument: the board is realized

The parties run the steps of `Statement/Pool` and answer each call of the board by the argument (`argue`). The replies to Link and Prove carry a proof, and Check and Answer take the proofs of other members.
`extracting` turns an adversary of this protocol into one over the board with real trials, and runs it once (`Argues`). This holds over each session that deals at List and keeps one order under a name.

What stays ideal: the session, the dealer, the uniform matrix, typed random oracles with classical calls, exact private draws with no seeds, and whole steps. The view on which a session passes holds no proof on a key block,
where the digest of the specification holds them. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {S : Session Γ}

/-! ## The protocol -/
abbrev Typed₃ (Γ : Setting) : (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ → Type := Two (Typed Γ) Ora₃.Ans
abbrev world₃ (Γ : Setting) : World := .romWith (V := Typed₃ Γ) fun | .inl (.inl z) => z.law | .inl (.inr z) => z.law | .inr z => z.law
abbrev Hashes₃ (Γ : Setting) : Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ → Type := Two (fun _ => Out) (Typed₃ Γ)
abbrev Calls₃ (Γ : Setting) := Prog ((Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Run Γ) (Two (Hashes₃ Γ) Run.Ans)
def proving {α : Type} (p : Code₃ Γ α) : Calls₃ Γ α := p.via fun z => call (R := Two (Hashes₃ Γ) Run.Ans) (.inl (.inr (.inr z)))
/-- A proof on a block or on a key block. -/
abbrev Evidence := Opening ⊕ Proof .key
/-- A request with the proofs of the other members, and a reply with the own proof. -/
abbrev In₃ (Γ : Setting) := In₂ Γ × (Party Γ.ρ → Option Evidence)
abbrev Said₃ (Γ : Setting) := Said₂ Γ × Option Evidence
/-- What a party keeps for the argument: the length of blocks in each pool and what it committed. -/
abbrev Kept := (Sid → ℕ) × (Sid → Option Made)
/-- How party `i` answers the calls of a step over the board. `os` holds the proofs that came, and the state the proof that it sends. -/
def argue (i : Party Γ.ρ) (os : Party Γ.ρ → Option Evidence) : (y : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) → Kept × Option Evidence →
    Calls₃ Γ (Two (Hashes₂ Γ) Ask₂.Ans y × Kept × Option Evidence)
  | .inl (.inl x), s => (·, s) <$> call (R := Two (Hashes₃ Γ) Run.Ans) (.inl (.inl x))
  | .inl (.inr z), s => (·, s) <$> call (R := Two (Hashes₃ Γ) Run.Ans) (.inl (.inr (.inl z)))
  | .inr (.inl (.take id T B)), s => (fun r => (r, (if r = none then s.1.1 else update s.1.1 id B.K, s.1.2), s.2)) <$> call (R := Two (Hashes₃ Γ) Run.Ans) (.inr (.take id T B))
  | .inr (.inl x), s => (·, s) <$> call (R := Two (Hashes₃ Γ) Run.Ans) (.inr x)
  | .inr (.inr (.commit id B κ ν e)), s => (fun m => (m.listed, (s.1.1, update s.1.2 id (some m)), s.2)) <$> proving (commitPool id i (s.1.1 id) B (κ, ν) e)
  | .inr (.inr (.prove r c radius _)), s => (fun o => (o.map (·.1), s.1, o.map fun o => .inl o.2)) <$>
      (s.1.2 r.1).elim (pure none) fun m => proving (m.prove r.1 i c radius)
  | .inr (.inr (.verify r c)), s => ((os r.2.1).bind Sum.getLeft?).elim (pure (false, s)) fun o => (fun ok => (decide ok, s)) <$> proving (o.check r (s.1.1 r.1) c.shown)
  | .inr (.inr (.proveKey r c)), s => (fun π => (π.isSome, s.1, π.map .inr)) <$> (s.1.2 r.1).elim (pure none) fun m => proving (m.proveKey r.1 i c)
  | .inr (.inr (.verifyKey r c)), s => ((os r.2.1).bind Sum.getRight?).elim (pure (false, s)) fun π => (fun ok => (decide ok, s)) <$> proving (π.checkKey r c)
  | .inr (.inr (.bind ..)), s | .inr (.inr (.accept ..)), s => pure ((), s)
/-- A step of party `i`. -/
def step₃ (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ In₃ Γ) (s : State₂ Γ × Kept) : Calls₃ Γ (Said₃ Γ × State₂ Γ × Kept) :=
  (fun r => ((r.1.1, r.2.2), r.1.2, r.2.1)) <$> (step₂ false i run (x.map id (·.1)) s.1).serve (argue i (x.elim (fun _ _ => none) (·.2))) (s.2, none)
abbrev Session.Ans₃ (S : Session Γ) : S.Net ⊕ Run Γ → Type := Two S.Reply Run.Ans
/-- The calls of a session alone. -/
def ideal₃ (S : Session Γ) (bad : Party Γ.ρ → Prop) (c : Option (Party Γ.ρ)) : (x : S.Net ⊕ Run Γ) → S.State → PMF (S.Ans₃ x × S.State)
  | .inl x, z => S.net bad x z
  | .inr x, z => c.elim (pure (x.refuse, z)) fun i => S.own bad i x z
/-- The joined form over the session `S`. -/
abbrev scheme₃ (Γ : Setting) (S : Session Γ) : Scheme (types Γ) (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) (Hashes₃ Γ) where
  In := In₃ Γ
  Out := Said₃ Γ
  State := State₂ Γ × Kept
  Shared := S.State
  Ask := S.Net ⊕ Run Γ
  Ans := S.Ans₃
  setup := do let r ← dealing; pure (r.1, fun i => ((r.2 i, fun _ => none), 0, fun _ => none), ← sample S.start)
  card _ i := i
  given pub h := h = holding pub.1
  coins := pure ()
  step i run x _ s := (fun r => ((r.1, []), r.2)) <$> (step₃ i run x s).via fun
    | .inl y => call (R := Two (Hashes₃ Γ) S.Ans₃) (.inl y) | .inr y => call (R := Two (Hashes₃ Γ) S.Ans₃) (.inr (.inr y))
  ideal bad c x z := sample (ideal₃ S bad c x z)
  verify _ key M σ := accepts (world₃ Γ).hash 75 key M σ
/-- The log without the proofs. -/
def plainLog (w : Log (scheme₃ Γ S)) : Log (scheme₂ Γ realTest S) :=
  ⟨w.pub, w.events.map fun | .step i run x y n => .step i run (x.map id (·.1)) y.1 n | .corrupt i => .corrupt i⟩
/-- The caps of `model₂`. -/
def model₃ (Γ : Setting) (S : Session Γ) (Qa Qs : ℕ) : Model (scheme₃ Γ S) :=
  { Model.static fun c => c.T - 1 with allows w i run x := (model₂ Γ realTest S Qa Qs).allows (plainLog w) i run (x.map id (·.1)) }

/-! ## The reduction to the board -/
abbrev OnBoard (S : Session Γ) := Prog (Move (scheme₂ Γ realTest S)) Move.Reply
def move₂ (x : Move (scheme₂ Γ realTest S)) : OnBoard S x.Reply := call x
/-- An oracle of the pool, and a call of the board in the name of the network. -/
def onPool (z : Ora₂ Γ) : OnBoard S z.Ans := move₂ (.oracle (.inr (.inr z)))
def onBoard (x : Post Γ) : OnBoard S Unit := (fun _ => ()) <$> move₂ (.ideal none (.inr (.inr x)))
/-- The step over the check inside a step over the board, if there is one. -/
def In₂.inner : In₂ Γ → Option (In Γ)
  | list id T B => some (.join id T B) | ready id => some (.ready id) | commit id b => some (.commit id b) | reveal id b e => some (.reveal id b e)
  | score id b picks => some (.score id b picks) | prove id b k sum path seeds os => some (.prove id b k sum path seeds os) | answer id b ls _ => some (.answer id b ls) | _ => none
/-- Answers the operations of a step from what the party said, so that `control` gives the party's public state. -/
def echo (rounds : Rounds Γ) (y : Said₂ Γ) : (x : Op Γ) → OnBoard S x.Ans
  | .hash x => move₂ (.oracle (.inl x))
  | .ora z => move₂ (.oracle (.inr (.inl z)))
  | .join .. => pure (y matches .listed _)
  | .tag id => pure (if y = .inner .done then (rounds id).map (·.seed) else none)
  | .commit .. | .respond .. => pure 0
  | .«open» .. => pure (match y with | .inner (.seed sd) => sd | _ => 0)
  | .score _ _ B n _ => pure (match y with | .inner (.scores o) => o (n % B.K) | _ => 0)
  | .prove .. => pure (match y with | .proved ℓ _ => some ℓ | _ => none)
  | .link .. => pure none
  | .check .. => pure false
/-- The public part of a pool at a party, after a step with input `x` and reply `y`. -/
def follow (k : Public) (rounds : Rounds Γ) : In₂ Γ → Said₂ Γ → OnBoard S (Rounds Γ) :=
  let change (id : Sid) (f : Round Γ → Round Γ) := update rounds id ((rounds id).map f)
  fun
  | .list id T B, .listed own => pure (update rounds id (some { set := T, order := B, coins := 0, step := 1, own }))
  | .toss id lines, .secret _ => pure (change id fun p => { p with step := 2, lines })
  | .link id secrets, .links _ tie => (rounds id).elim (pure rounds) fun p => do
    let tr := take 64 (← move₂ (.oracle (.inl k.pk.encode)))
    let seed ← onPool (.toss tr p.order.sn id (onSet p.set p.lines) (onSet p.set secrets)); let lam ← onPool (.link seed)
    pure (change id fun p => { p with step := 3, seed, lam, tie })
  | .check id _ ties _, .inner .done => pure (change id fun p => { p with step := 4, ties })
  | _, _ => pure rounds
/-- Runs `f` on the members of `T` whose proofs are not marked, in order, and marks those on which it fails. -/
def marking (T : Finset (Party Γ.ρ)) (marked : Party Γ.ρ → Bool) (f : Party Γ.ρ → Desk Γ → OnBoard S (Bool × Desk Γ)) (g : Desk Γ) : OnBoard S ((Party Γ.ρ → Bool) × Desk Γ) :=
  (List.finRange Γ.ρ.N).foldlM (fun (m, g) l => if l ∈ T ∧ ¬ marked l then (fun r => (update m l (!r.1), r.2)) <$> f l g else pure (m, g)) (marked, g)
/-- Before a step: binds the values behind a list that the party accepts, and checks the proofs for Check and Answer. A checked statement is proved on the board, and a proof that fails is marked. -/
def beforeStep (i : Party Γ.ρ) (s : State₂ Γ) (os : Party Γ.ρ → Option Evidence) (g : Desk Γ) : In₂ Γ → OnBoard S (In₂ Γ × Desk Γ)
  | .toss id lines => (.toss id lines, ·) <$> (s.2 id).elim (pure g) fun p =>
      if p.step = 1 ∧ lines i = p.own ∧ ∀ l ∈ p.set, (lines l).nodes.length = p.order.blocks then
        (List.finRange Γ.ρ.N).foldlM (fun g l => if l ∈ p.set then do
          let (y, g) ← g.look id l p.order.K (lines l); onBoard (.bind id l (lines l) y.1 y.2); pure g
        else pure g) g
      else pure g
  | .check id links ties marked => (fun r => (.check id links ties r.1, r.2)) <$> (s.2 id).elim (pure (marked, g)) fun p =>
      if p.step = 3 ∧ ties i = p.tie ∧ links.length = p.order.quartets then marking (before p.set i) marked (fun l g => do
        let c : KeyClaim := ⟨p.seed, ← onPool (.tie p.seed l), ties l⟩
        let some π := (os l).bind Sum.getRight? | pure (false, g)
        let (ok, g) ← g.pen (reading (π.checkKey (id, l, (p.lines l).key) c))
        if ok then onBoard (.proveKey (id, l, (p.lines l).key) c)
        pure (decide ok, g)) g
      else pure (marked, g)
  | .answer id b ls marked => (fun r => (.answer id b ls r.1, r.2)) <$> match s.2 id, (s.1.2.1.pools id).map fun h : Held Γ => h.stage b with
    | some p, some (Stage.proved ct k x scores _) => marking (before p.set i) marked (fun l g => do
        let n := p.order.number b k; let c ← p.claim onPool ⟨n, l, ct, x, scores l, ls l⟩
        let some o := (os l).bind Sum.getLeft? | pure (false, g)
        let r := p.node id l n; let (ok, g) ← g.pen (reading (o.check r p.order.K c.shown))
        if ok then onBoard (.prove r c (radiusFor (g.found r).join c) none)
        pure (decide ok, g)) g
    | _, _ => pure (marked, g)
  | x => pure (x, g)
/-- After a step: makes the trees below an honest list, and the proofs that the party sends. -/
def afterStep (i : Party Γ.ρ) (s : State₂ Γ) (g : Desk Γ) : In₂ Γ → Said₂ Γ → OnBoard S (Option Evidence × Desk Γ)
  | .list id _ B, .listed own => (none, ·) <$> g.made id i B.K (own.nodes, own.key)
  | .link id _, .links _ tie => (s.2 id).elim (pure (none, g)) fun p => do
    (fun r => (r.1.map .inr, r.2)) <$> g.tying id i ⟨p.seed, ← onPool (.tie p.seed i), tie⟩
  | .prove id b .., .proved _ τ => match s.2 id, (s.1.2.1.pools id).map fun h : Held Γ => h.stage b with
    | some p, some (Stage.proved ct k x scores ℓ) => do
      (fun r => (r.1.map .inl, r.2)) <$> g.opening id i (← p.claim onPool ⟨p.order.number b k, i, ct, x, scores i, ℓ⟩).shown τ
    | _, _ => pure (none, g)
  | _, _ => pure (none, g)
variable (C : Finset (Party Γ.ρ))
/-- How the reduction answers the moves of the adversary. It keeps the log and the public state of each honest party. -/
def extractor (Qa Qs : ℕ) (k : Public) : (x : Move (scheme₃ Γ S)) → Log (scheme₂ Γ realTest S) × (Party Γ.ρ → State₂ Γ) × Desk Γ →
    OnBoard S (x.Reply × Log (scheme₂ Γ realTest S) × (Party Γ.ρ → State₂ Γ) × Desk Γ)
  | .oracle (.inl x), g => (·, g) <$> move₂ (.oracle (.inl x))
  | .oracle (.inr (.inl z)), g => (·, g) <$> move₂ (.oracle (.inr z))
  | .oracle (.inr (.inr z)), g => (fun r => (r.1, g.1, g.2.1, r.2)) <$> g.2.2.pen (reading (ora₃ z))
  | .corrupt _, g => pure (none, g)
  | .ideal c (.inl x), g => (·, g) <$> move₂ (.ideal c (.inl x))
  | .ideal c (.inr x), g => (·, g) <$> move₂ (.ideal c (.inr (.inl x)))
  | .step i run (.inl t), (w, st, g) => do
    let some y ← move₂ (.step i run (.inl t)) | pure (none, w, st, g)
    let s := st i; let l ← (control k i run (.inl t) s.1.2.1).via (echo s.2 y.1)
    pure (some ((y.1, none), y.2), w, update st i ((s.1.1, l.2, s.1.2.2), s.2), g)
  | .step i run (.inr (x, os)), (w, st, g) => if i ∉ C ∧ (model₂ Γ realTest S Qa Qs).allows w i run (.inr x) then do
      let s := st i
      let (x, g) ← beforeStep i s os g x
      let y := (← move₂ (.step i run (.inr x))).elim (.inner .refused) (·.1)
      let l ← x.inner.elim (pure s.1.2.1) fun x => (·.2) <$> (control k i run (.inr x) s.1.2.1).via (echo s.2 y)
      let s : State₂ Γ := ((s.1.1, l, s.1.2.2), ← follow k s.2 x y)
      let (o, g) ← afterStep i s g x y
      pure (some ((y, o), []), w.add (.step i run (.inr x) y []), update st i s, g)
    else pure (none, w, st, g)
/-- The adversary of the game over the board. -/
def extracting {α : Type} (Qa Qs : ℕ) (A : Adversary (scheme₃ Γ S) α) : Adversary (scheme₂ Γ realTest S) α := fun (pub, st) =>
  Prod.fst <$> (A (pub, fun i => (st i).map (·, 0, fun _ => none))).serve (extractor C Qa Qs pub.1)
    (⟨pub, []⟩, fun _ => ((pub.1, {}, { key := ⟨0, 0, 0⟩, pair := 0 }), fun _ => none), {})

/-! ## The claim -/
variable (n : Numbers)
/-- The chance of a forgery over the session `S`, with at most `q` oracle calls and `qM` other moves. -/
def advantage₃ (C : Finset (Party Γ.ρ)) (A : Adversary (scheme₃ Γ S) (Forgery (types Γ))) : ℝ := let M := model₃ Γ S n.Qa n.Qs; M.adv (world₃ Γ).env C (M.unapproved 0) A
def Counted₃ {α : Type} (A : Adversary (scheme₃ Γ S) α) : Prop := ∀ x, Law.Calls Move.isOracle (A x) n.q ∧ Law.Calls (!·.isOracle) (A x) n.qM
/-- The counts of the adversary over the board. -/
def Numbers.extracted : Numbers := { n with q := n.q + 2 ^ 12 * n.qM, qM := 2 ^ 5 * n.qM }
/-- `ε_P`, where a step uses the argument at most 32 times and each party commits to at most `Qa` blocks. -/
def proofLoss (N : ℕ) : ℝ := argumentLoss (argumentCalls n.q (2 ^ 5 * n.qM) (N * n.Qa))
/-- All honest members that take shares under one name take them on one order. -/
def Session.OneOrder (S : Session Γ) : Prop := ∃ f : S.State → Sid → Option (Order Γ),
  (∀ bad x z, ∀ r ∈ (S.net bad x z).support, ∀ id, ∀ B ∈ f z id, f r.2 id = some B) ∧ (∀ bad i x z, ∀ r ∈ (S.own bad i x z).support, ∀ id, ∀ B ∈ f z id, f r.2 id = some B) ∧
  ∀ bad i id T B z, ¬ bad i → ∀ r ∈ (S.own bad i (.take id T B) z).support, r.1 ≠ none → f r.2 id = some B
/-- **The argument realizes the board** with real trials. -/
def Argues : Prop := ∀ (Γ : Setting) (S : Session Γ) (C : Finset (Party Γ.ρ)) (n : Numbers) (A : Adversary (scheme₃ Γ S) (Forgery (types Γ))),
  Γ.OnLines → Γ.Sound n.R → Tamed Γ.R → S.late = false → S.OneOrder → Counted₃ n A →
  advantage₃ n C A ≤ advantage₂ n C (extracting C n.Qa n.Qs A) + proofLoss n Γ.ρ.N ∧ Counted₂ n.extracted (extracting C n.Qa n.Qs A)
/-- **The session that deals at List keeps one order.** -/
def EarlyOrder : Prop := ∀ Γ, (early Γ).OneOrder

end Glaze.Game.Joined
