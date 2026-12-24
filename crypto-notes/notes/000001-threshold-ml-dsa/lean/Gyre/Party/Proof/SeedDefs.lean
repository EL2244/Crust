import Gyre.Party.Proof.SeedStep
import Common.Tools.Coupled
import Common.Tools.Law
/-! # Seeds: the games between the code's game and the game with drawn secrets -/
noncomputable section
namespace Gyre.Party.Seeds
open Common Classical Finset
open Gyre.Engine (Setup)
open Gyre.Party.Bridge Gyre.Party.Drawn
open scoped ENNReal

/-! ## The part of the table that is read under secret seeds, in halves of 32 bytes -/
inductive Tag | kem | link | batch | nonce | spare | hedgeSeed | hedge | sign | session | key | coin
  deriving DecidableEq
instance : Fintype Tag := ⟨{.kem, .link, .batch, .nonce, .spare, .hedgeSeed, .hedge, .sign, .session, .key, .coin}, fun l => by cases l <;> simp⟩
def tagOf : Label → Option Tag
  | .linkKemSeed => some .kem | .linkCoins => some .link | .batchSeed => some .batch | .nonce => some .nonce | .spareSeed => some .spare
  | .hedgeSeed => some .hedgeSeed | .hedge => some .hedge | .signCoins => some .sign | .sessionSeed => some .session
  | .dealtKey => some .key | .spareCoins => some .coin | _ => none
abbrev Pt := Tag × Input × Bool
def glue (a b : Seed32) : Seed := fun k => if h : k.val < 32 then a ⟨k, h⟩ else b ⟨k - 32, by omega⟩
def lo (v : Seed) : Seed32 := fun k => v ⟨k, by omega⟩
def hi (v : Seed) : Seed32 := fun k => v ⟨32 + k, by omega⟩
def whole (s : Pt → Seed32) (t : Tag) (b : Input) : Seed := glue (s (t, b, false)) (s (t, b, true))
def merge (g : Table) (s : Pt → Seed32) : Table
  | (.linkKemSeed, b) => whole s .kem b | (.linkCoins, b) => whole s .link b | (.batchSeed, b) => whole s .batch b
  | (.nonce, b) => whole s .nonce b | (.spareSeed, b) => whole s .spare b | (.hedgeSeed, b) => whole s .hedgeSeed b
  | (.hedge, b) => whole s .hedge b | (.signCoins, b) => whole s .sign b | (.sessionSeed, b) => whole s .session b
  | (.dealtKey, b) => whole s .key b | (.spareCoins, b) => whole s .coin b | x => g x
def inp (b : Bytes) : Input := if h : b.length < 2 ^ 64 then ⟨b, h⟩ else ⟨[], by simp⟩
abbrev Tab := Pt → Option Seed32
def fill (τ : Tab) (s : Pt → Seed32) : Pt → Seed32 := fun q => (τ q).getD (s q)
def keep (τ : Tab) (s : Pt → Seed32) (A : Set Pt) : Tab := fun q => if q ∈ A then some (s q) else τ q

/-! ## One move of the game with drawn secrets, on given draws -/
inductive Slot (n : ℕ)
  | link (i l : Fin n) | spare (b : Bool) | nonce (b : Bool) | key (l : Fin n) | coin (l : Fin n) | sign (y : Seed)
  | batch (b : Bool) | hedgeSeed (b : Bool) | hedge (b : Bool) | session
  deriving DecidableEq
instance (n : ℕ) : Fintype (Slot n) := by
  refine .ofSurjective (fun x : (Fin n × Fin n ⊕ Bool ⊕ Bool ⊕ Fin n ⊕ Fin n) ⊕ Seed ⊕ Bool × Fin 3 ⊕ Unit => match x with
    | .inl (.inl x) => .link x.1 x.2 | .inl (.inr (.inl b)) => .spare b | .inl (.inr (.inr (.inl b))) => .nonce b
    | .inl (.inr (.inr (.inr (.inl l)))) => .key l | .inl (.inr (.inr (.inr (.inr l)))) => .coin l | .inr (.inl y) => .sign y
    | .inr (.inr (.inl (b, 0))) => .batch b | .inr (.inr (.inl (b, 1))) => .hedgeSeed b | .inr (.inr (.inl (b, 2))) => .hedge b
    | .inr (.inr (.inr _)) => .session) fun x => ?_
  cases x
  exacts [⟨.inl (.inl (_, _)), rfl⟩, ⟨.inl (.inr (.inl _)), rfl⟩, ⟨.inl (.inr (.inr (.inl _))), rfl⟩, ⟨.inl (.inr (.inr (.inr (.inl _)))), rfl⟩,
    ⟨.inl (.inr (.inr (.inr (.inr _)))), rfl⟩, ⟨.inr (.inl _), rfl⟩, ⟨.inr (.inr (.inl (_, 0))), rfl⟩, ⟨.inr (.inr (.inl (_, 1))), rfl⟩,
    ⟨.inr (.inr (.inl (_, 2))), rfl⟩, ⟨.inr (.inr (.inr ())), rfl⟩]
abbrev Draw (p : Setup) := Slot p.N → Seed32
/-- The hedge seed and the hedge of a draw. -/
def hsd {p : Setup} (d : Draw p) : Seed := glue (d (.hedgeSeed false)) (d (.hedgeSeed true))
def hdg {p : Setup} (d : Draw p) : Seed := glue (d (.hedge false)) (d (.hedge true))
def Waits (x : Member) : Prop := ∃ b, x.phase = .hello b
variable {p : Setup} (κ : Fixed) (g : Table) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (wide : Bool) (ids links : Fin p.N → Seed)
def mine (i : ℕ) : Identity := { identity p κ ids i [] with coins := [] }
def heldBy (s : Drawn.State p) (i : ℕ) : Job → Option Share
  | .keygen => (s.disk.find? (·.1 = i)).map (·.2) | .sign name .. => s.stored i name
def Records (s : Drawn.State p) (c : Committee) : Prop := s.record = none ∧ c.keys.length = p.N ∧ c.T = p.T ∧ c.f = p.f ∧
  c.label.length = 32 ∧ (c.origin.length = 64 ∧ c.parent.length = 64) ∧ ∀ i, Honest p i → i ∈ s.linked ∧ c.keys.getD (i - 1) [] = (mine κ ids i).vk
/-- `Drawn.answer` as a function of its draws. All coins of links are drawn at the record. -/
def apply (x : Move) (s : Drawn.State p) (e : Draw p) : Except Abort Bytes × Drawn.State p :=
  let me := mine κ ids; let R (y : Seed) := e (.sign y)
  let no : Except Abort Bytes × Drawn.State p := (throw .outOfTurn, s)
  let anyC : Committee := s.record.getD ⟨0, 0, [], [], [], [], []⟩
  let O (c : Committee) (i : ℕ) (w : Wallet p) := Drawn.oracles κ g c s.vault i w R
  match x with
  | .hash _ => no
  | .link i purpose => if Honest p i ∧ i ∉ s.linked ∧ purpose.length < 2 ^ 62 then
      (pure (linkRecord (O anyC i ⟨0, 0, 0, 0, 0⟩) (me i) [] purpose), { s with linked := i :: s.linked }) else no
  | .record c => if Records κ ids s c then (pure [], { s with record := some c, vault.coins := fun i l => e (.link i l) }) else no
  | .join i job => s.record.elim no fun c => if Honest p i ∧ s.procs.length < p.procs then
      let w : Wallet p := ⟨glue (e (.spare false)) (e (.spare true)), glue (e (.nonce false)) (e (.nonce true)), 0, 0, 0⟩
      (Party.join (O c i w) (me i) (job.task c wide ((heldBy s i job).map (·.sharing))) i [] (heldBy s i job) []).elim no fun y =>
        (pure y.2, { s with procs := s.procs ++ [⟨i, job, y.1, w⟩] }) else no
  | .deliver n b => if 2 ^ 62 ≤ b.length then no else (s.procs[n]?).elim no fun x =>
      let w := if Waits x.member then { x.wallet with keys := fun l => e (.key l), coins := fun l => e (.coin l), seed := e .session } else x.wallet
      let y := x.member.step (O x.member.task.who x.party w) H E Ends (some (me x.party)) b
      let z := y.2.takeShare ((s.disk.find? (·.1 = x.party)).map (·.2))
      (z.1.elim (patch (List.ofFn w.seed) y.1) (pure ·.2),
        { s with procs := s.procs.set n ⟨x.party, x.job, z.2, w⟩, disk := s.disk ++ z.1.toList.map (x.party, ·.1) })
  | .approve n ctx m => if 2 ^ 62 ≤ ctx.length + m.length then no else match s.procs[n]? with
    | some ⟨i, .sign name B w, x, wal⟩ => (s.stored i name).elim no fun h => (pure [],
      { s with procs := s.procs.set n ⟨i, .sign name B w, x.approve (O anyC i wal) ctx m, wal⟩
               approved := if ctx.length ≤ 255 then (i, (h.sharing.rho, h.sharing.t), formatted ctx m) :: s.approved else s.approved })
    | _ => no
  | .endorse i name m => if 2 ^ 62 ≤ m.length then no else (s.stored i name).elim no fun h => let k := h.sharing; let O := O anyC i ⟨0, 0, 0, 0, 0⟩
      (pure ((me i).sign O "gyre/approval" (O.digest 21 ((s.record.map (·.name O)).getD [] ++ keyName O k.rho k.t ++ m))), { s with approved := (i, (k.rho, k.t), m) :: s.approved })
def Won (NG N : ℕ) (y : Bytes × Bytes × Sig) (s : Drawn.State p) : Prop := ∃ h ∈ s.disk.find? fun x => x.2.sharing.name = y.1,
  let k := h.2.sharing
  Env.closed.law (accepts (fun x => pure (H x)) 55 (.of (k.rho, E k.rho) k.t) y.2.1 y.2.2) = .pure True ∧
    #p.C + #{j : Fin p.N | (j.val + 1, (k.rho, k.t), y.2.1) ∈ s.approved} < p.T ∧ s.born.length ≤ NG ∧ (s.opens.map (·.2.2.2)).sum ≤ N
def keysOf : List Bytes := (upTo p.N).map fun i => if Honest p i then (identity p κ ids i []).vk else []

/-! ## The left side: the draws are read from the table, where the code reads them -/
def lk (i : ℕ) : Bytes := List.ofFn (Circuit.nth links (i - 1))
def ck (i : ℕ) : Bytes := (identity p κ ids i []).coins ++ (Party.oracles κ g).digest 10 (identity p κ ids i []).vk
/-- The batch seed, the hedge seed of each process. -/
abbrev Ghost := List (Bytes × Bytes)
/-- The place of the table at which the code reads a slot in this move. `v` holds the move's fresh bytes, and `e` the values of
the slots on which the places of other slots depend. -/
def place (x : Move) (s : Drawn.State p) (gh : Ghost) (v : Seed) (e : Draw p) : Slot p.N → Option Pt :=
  let O := Party.oracles κ g
  let signs (i : ℕ) (h : Bytes) (y : Seed) : Option Pt := some (.sign, inp (ck κ g ids i ++ h ++ List.ofFn y), false)
  match x with
  | .link i _ => fun | .sign y => if Honest p i ∧ i ∉ s.linked then signs i (List.ofFn v) y else none | _ => none
  | .endorse i name _ => fun | .sign y => if (s.stored i name).isSome then signs i (List.ofFn v) y else none | _ => none
  | .record c => fun
    | .link i l => if Records κ ids s c ∧ (List.finRange p.N).find? (fun k => O.digest 9 (c.linkKey (l.val + 1)) = O.digest 9 (c.linkKey (k.val + 1))) = some l
      then some (.link, inp (lk links (i.val + 1) ++ O.digest 9 (c.linkKey (l.val + 1))), false) else none
    | _ => none
  | .join i job => fun j => s.record.bind fun c => if Honest p i ∧ s.procs.length < p.procs then
      let b := inp (lk links i ++ List.ofFn v ++ (job.task c wide ((heldBy s i job).map (·.sharing))).name O)
      match j with
      | .spare u => some (.spare, b, u) | .nonce u => some (.nonce, b, u) | .batch u => some (.batch, b, u) | .hedgeSeed u => some (.hedgeSeed, b, u)
      | .hedge u => some (.hedge, inp (List.ofFn (hsd e) ++ word 0 ++ word 0), u)
      | .sign y => signs i (List.ofFn (hdg e)) y
      | _ => none
    else none
  | .deliver n b => fun j => if 2 ^ 62 ≤ b.length then none else (s.procs[n]?).bind fun x =>
      let c := (x.member.calls + 1) % 2 ^ 64; let cell (B : Batch) := B.sid ++ word x.party
      match j with
      | .hedge u => some (.hedge, inp ((gh.getD n ([], [])).2 ++ word c ++ word (c / 2 ^ 32)), u)
      | .sign y => signs x.party (List.ofFn (hdg e)) y
      | .session => (opens O x.member b).map fun B => (.session, inp ((gh.getD n ([], [])).1 ++ cell B), false)
      | .key l => (opens O x.member b).map fun B => (.key, inp (List.ofFn (e .session) ++ cell B ++ word (l.val + 1)), false)
      | .coin l => (opens O x.member b).map fun B => (.coin, inp (List.ofFn (e .session) ++ cell B ++ word (l.val + 1)), false)
      | _ => none
  | _ => fun _ => none
/-- The draws with each placed slot read from the table: first the hedge seed, then the hedge and the session seed, then all. -/
def taken (s : Pt → Seed32) (x : Move) (st : Drawn.State p) (gh : Ghost) (v : Seed) (e : Draw p) : Draw p :=
  let rd (d : Draw p) : Draw p := fun j => (place κ g wide ids links x st gh v d j).elim (e j) s
  rd (rd (rd e))
def ghost (st st' : Drawn.State p) (gh : Ghost) (d : Draw p) : Ghost := if st.procs.length < st'.procs.length then
  gh ++ [(List.ofFn (glue (d (.batch false)) (d (.batch true))), List.ofFn (hsd d))] else gh
/-- A host from its answers to the hash and to the other moves. -/
def both {σ : Type} (f : (x : Label × Input) → σ → PMF (x.1.Out × σ)) (h : Move → σ → PMF (Except Abort Bytes × σ)) :
    (x : Move) → σ → PMF (x.Reply × σ)
  | .hash x => f x | .link a b => h (.link a b) | .record a => h (.record a) | .join a b => h (.join a b)
  | .deliver a b => h (.deliver a b) | .approve a b c => h (.approve a b c) | .endorse a b c => h (.endorse a b c)
def blank (kem : Fin p.N → Seed) : Drawn.State p := ⟨[], none, [], [], [], ⟨kem, 0⟩⟩
/-- The left host on a whole table `s`. -/
def left (s : Pt → Seed32) := both (σ := Drawn.State p × Ghost) (fun x u => .pure (merge g s x, u)) fun x u =>
  (unif (Seed × Draw p)).map fun w => let d := taken κ g wide ids links s x u.1 u.2 w.1 w.2
    let y := apply κ g H E Ends wide ids x u.1 d; (y.1, y.2, ghost u.1 y.2 u.2 d)

/-! ## The same with the table read lazily, and the secrets of move `m` drawn at the start -/
/-- The draws of the first `a` moves, drawn at the start. -/
abbrev Early (p : Setup) (a : ℕ) := Fin a → Seed × Draw p
/-- The draws of move `m`. -/
def timed {a : ℕ} (k : Early p a) (m : ℕ) (w : Seed × Draw p) : Seed × Draw p := if h : m < a then k ⟨m, h⟩ else w
/-- The places are new and distinct. -/
def Fresh (τ : Tab) (q : Slot p.N → Option Pt) : Prop := (∀ j, ∀ y ∈ q j, τ y = none) ∧ ∀ j j', ∀ y ∈ q j, y ∈ q j' → j = j'
def laid (q : Slot p.N → Option Pt) (e : Draw p) (τ : Tab) : Tab := fun y => if h : ∃ j, y ∈ q j then some (e h.choose) else τ y
/-- `dead` tells that a move read a place that was not new. -/
structure Lazy (p : Setup) where (st : Drawn.State p) (gh : Ghost) (τ : Tab) (m : ℕ) (dead : Prop)
def touch (τ : Tab) (s : Pt → Seed32) (x : Label × Input) : Tab := (tagOf x.1).elim τ fun t => keep τ s {(t, x.2, false), (t, x.2, true)}
/-- A read of the lazy table by the adversary. -/
def hashStep (x : Label × Input) (u : Lazy p) : PMF (x.1.Out × Lazy p) :=
  (unif (Pt → Seed32)).map fun s => (merge g (fill u.τ s) x, { u with τ := touch u.τ (fill u.τ s) x })
def lazyLeft {a : ℕ} (k : Early p a) := both (σ := Lazy p) (hashStep g) fun x u =>
  (unif (Seed × Draw p)).map fun w => let v := timed k u.m w
    let q := place κ g wide ids links x u.st u.gh v.1 v.2
    let y := apply κ g H E Ends wide ids x u.st v.2
    (y.1, ⟨y.2, ghost u.st y.2 u.gh v.2, laid q v.2 u.τ, u.m + 1, u.dead ∨ ¬ Fresh u.τ q⟩)
def kemTab (kem : Fin p.N → Seed) : Tab := fun y => if h : ∃ i, y.1 = .kem ∧ y.2.1 = inp (List.ofFn (links i)) then
  some (if y.2.2 then hi (kem h.choose) else lo (kem h.choose)) else none

/-! ## The right side: drawn secrets, none of which the state holds -/
/-- `dealt n` is the move in which process `n` last drew its keys, and `log` lists the reads of the table, each with the processes
that had disclosed. -/
structure Right (p : Setup) where (st : Drawn.State p) (τ : Tab) (m : ℕ) (dealt : ℕ → ℕ) (log : List (Label × Input × Set ℕ))
def reseed (f : ℕ → Seed32) (s : Drawn.State p) : Drawn.State p := { s with procs := s.procs.mapIdx fun n x => { x with wallet.seed := f n } }
def Right.shown (u : Right p) : Set ℕ := {n | ∃ x ∈ u.st.procs[n]?, Shown x.member}
def Right.full {a : ℕ} (k : Early p a) (u : Right p) : Drawn.State p := reseed (fun n => (timed k (u.dealt n) 0).2 .session) u.st
def right {a : ℕ} (k : Early p a) := both (σ := Right p)
  (fun x u => (unif (Pt → Seed32)).map fun s => (reply (merge g (fill u.τ s)) (u.full k) x,
    { u with τ := touch u.τ (fill u.τ s) x, log := (x.1, x.2, u.shown) :: u.log })) fun x u =>
  (unif (Seed × Draw p)).map fun w => ((apply κ g H E Ends wide ids x (u.full k) (timed k u.m w).2).1,
    { u with st := reseed 0 (apply κ g H E Ends wide ids x u.st (timed k u.m w).2).2, m := u.m + 1, dealt := match x with
      | .deliver n _ => if ∃ y ∈ u.st.procs[n]?, Waits y.member then Function.update u.dealt n u.m else u.dealt | _ => u.dealt })
def Right.start (kem : Fin p.N → Seed) : Right p := ⟨blank kem, fun _ => none, 0, 0, []⟩
/-- A read at a secret that is never shown. -/
def Hit {a : ℕ} (k : Early p a) (l : Label) (b : Bytes) : Prop := match tagOf l with
  | some .sign => ∃ i, b.take 32 = List.ofFn (hi (ids i))
  | some .hedge => ∃ m, b.take 64 = List.ofFn (hsd (k m).2)
  | some .session => ∃ m, b.take 64 = List.ofFn (glue ((k m).2 (.batch false)) ((k m).2 (.batch true)))
  | some .key | some .coin | none => False
  | some _ => ∃ i, b.take 64 = List.ofFn (links i)
/-- A read under the session seed of a process that had not disclosed. -/
def Peek {a : ℕ} (k : Early p a) (u : Right p) : Prop := ∃ y ∈ u.log, (y.1 = .dealtKey ∨ y.1 = .spareCoins) ∧ ∃ n ∉ y.2.2, ∃ x ∈ u.st.procs[n]?,
  ¬ Waits x.member ∧ y.2.1.1.take 100 = List.ofFn ((timed k (u.dealt n) 0).2 .session) ++ x.member.batch.sid ++ word x.party
/-- Two secrets of the first `a` moves meet: fresh bytes, batch seeds, hedge seeds or hedges. -/
def Twice {a : ℕ} (k : Early p a) : Prop := ¬ Function.Injective links ∨ ¬ Function.Injective (fun i => hi (ids i)) ∨
  ∃ m m', m ≠ m' ∧ ((k m).1 = (k m').1 ∨ ((k m).2 (.batch false), (k m).2 (.batch true)) = ((k m').2 (.batch false), (k m').2 (.batch true)) ∨
    hsd (k m).2 = hsd (k m').2 ∨ hdg (k m).2 = hdg (k m').2 ∨ hdg (k m).2 = (k m').1)
def Bad {a : ℕ} (k : Early p a) (u : Right p) : Prop := Twice ids links k ∨ (∃ y ∈ u.log, Hit ids links k y.1 y.2.1.1) ∨ Peek k u

/-! ## The steps -/
def Each (P : (p : Setup) → Fixed → (Bytes → Out) → (Rho → Mat) → (Rho → Prop) → Bool → ℕ → ℕ → Adversary → ℕ → ℕ → Table → Prop) : Prop :=
  ∀ p κ H E Ends wide NG N (𝒜 : Adversary) (Q a : ℕ) g, p.N ≤ 128 → a < 2 ^ 64 →
    (∀ k, (𝒜 k).Calls (· matches .hash _) Q ∧ (𝒜 k).Calls (fun x => !(x matches .hash _)) a) → P p κ H E Ends wide NG N 𝒜 Q a g
/-- The win of the code's game, on its last state. -/
def Wins {M : Machine} (NG N : ℕ) (y : Bytes × Bytes × Sig) (s : Party.State M) : Prop := ∃ h ∈ s.disk.find? fun x => (M.sharing x.2).name = y.1,
  let k := M.sharing h.2
  Env.closed.law (accepts (fun x => pure (H x)) 55 (.of (k.rho, E k.rho) k.t) y.2.1 y.2.2) = .pure True ∧
    #p.C + #{j : Fin p.N | (j.val + 1, (k.rho, k.t), y.2.1) ∈ s.approved} < p.T ∧ s.born.length ≤ NG ∧ (s.opened.map (·.2.2.2)).sum ≤ N
/-- On a whole table, the code's game is the left game. -/
def Exact : Prop := Each fun p κ H E Ends wide NG N 𝒜 _ _ g => ∀ (ids links : Fin p.N → Seed) s,
  mean (lawWith (fun x u => Env.closed.law (Party.answer p κ (merge g s) (machine (Party.oracles κ (merge g s)) H E Ends wide) ids links x u))
      (𝒜 (keysOf κ ids)) ⟨[], none, [], [], []⟩) (fun r => ind (Wins (p := p) H E NG N r.1 r.2)) ≤
    mean (lawWith (left κ g H E Ends wide ids links s) (𝒜 (keysOf κ ids)) (blank fun i => whole s .kem (inp (List.ofFn (links i))), []))
      fun r => ind (Won H E NG N r.1 r.2.1)
def Lazily : Prop := Each fun p κ H E Ends wide NG N 𝒜 _ a g => ∀ (ids links : Fin p.N → Seed), Function.Injective links →
  mean (unif _) (fun s => mean (lawWith (left κ g H E Ends wide ids links s) (𝒜 (keysOf κ ids))
      (blank fun i => whole s .kem (inp (List.ofFn (links i))), [])) fun r => ind (Won H E NG N r.1 r.2.1)) ≤
    mean (unif _) fun kem => mean (unif (Early p a)) fun k => mean (lawWith (lazyLeft κ g H E Ends wide ids links k) (𝒜 (keysOf κ ids))
      ⟨blank kem, [], kemTab links kem, 0, False⟩) fun r => ind (Won H E NG N r.1 r.2.st ∨ r.2.dead)
def Couple : Prop := Each fun p κ H E Ends wide NG N 𝒜 _ a g => ∀ (ids links kem : Fin p.N → Seed) (k : Early p a),
  mean (lawWith (lazyLeft κ g H E Ends wide ids links k) (𝒜 (keysOf κ ids)) ⟨blank kem, [], kemTab links kem, 0, False⟩)
      (fun r => ind (Won H E NG N r.1 r.2.st ∨ r.2.dead)) ≤
    mean (lawWith (right κ g H E Ends wide ids k) (𝒜 (keysOf κ ids)) (.start kem))
      fun r => ind (Won H E NG N r.1 r.2.st ∨ r.2.st.Clash ∨ Bad ids links k r.2)
def Project : Prop := Each fun p κ H E Ends wide NG N 𝒜 _ a g => ∀ (ids kem : Fin p.N → Seed),
  mean (unif (Early p a)) (fun k => mean (lawWith (right κ g H E Ends wide ids k) (𝒜 (keysOf κ ids)) (.start kem))
      fun r => ind (Won H E NG N r.1 r.2.st ∨ r.2.st.Clash)) ≤
    mean (unif _) fun s => mean (unif _) fun coins => mean (lawWith (fun x u => Env.closed.law (Drawn.answer κ (merge g s) H E Ends wide ids x u))
      (𝒜 (keysOf κ ids)) ⟨[], none, [], [], [], ⟨kem, coins⟩⟩) fun r => ind (Won H E NG N r.1 r.2 ∨ r.2.Clash)
end Gyre.Party.Seeds
