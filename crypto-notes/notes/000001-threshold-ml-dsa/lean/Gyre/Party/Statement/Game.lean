import Gyre.Party.Statement.Member
/-! # The forgery game on bytes

The adversary is the coordinator, the network and the corrupt parties `C`. It fixes one record, starts processes of the honest
parties, delivers any bytes to them, and has their callers approve messages. Each label of cSHAKE256 is a random function on
the bytes that the code absorbs. ML-KEM and the identity signatures are fixed functions. A `Machine` runs the members: this
file plays the game on the specification, and the tie to Rust plays it on the translated code. A claim has content only at a
machine that it names, since a machine also reports its stored keys and its openings.

The game has one record, with key generation and signing, and a fixed corrupt set. A task of key generation sets both counts of attempts to 0, though the code
takes any values there. Resharing, erasure and adaptive corruption
are not played. Link seeds are drawn, and not derived by `Identity::link_seed`. A caller stores a new share before its certificate leaves, and holds one share under its link seed. A message is excused once
`T - |C|` honest parties have approved it, in any batches. The bound for this game is in `Gyre.Party.Statement.Claim`. -/
noncomputable section
namespace Gyre.Party
open Common Classical Finset
open Gyre.Engine (Setup)

/-! ## The random functions -/
inductive Label
  | digest | view | linkKemSeed | linkCoins | batchSeed | nonce | spareSeed | hedgeSeed | hedge | signCoins | sessionSeed | dealtKey
  | keyName | keyMask | spareMask | spareCoins | padHalf | tagKey | tag | challenge | points | pads | give
  deriving DecidableEq
instance : Fintype Label := ⟨{.digest, .view, .linkKemSeed, .linkCoins, .batchSeed, .nonce, .spareSeed, .hedgeSeed, .hedge, .signCoins,
  .sessionSeed, .dealtKey, .keyName, .keyMask, .spareMask, .spareCoins, .padHalf, .tagKey, .tag, .challenge, .points, .pads, .give},
  fun l => by cases l <;> simp⟩
/-- Four labels give streams of values, and the others give 64 bytes, of which session seeds, keys, masks, coins and tags take the first 32. -/
abbrev Label.Out : Label → Type
  | .challenge | .points | .pads | .give => Fin (2 ^ 25) → Fq
  | _ => Fin 64 → Fin 256
abbrev Input := {b : Bytes // b.length < 2 ^ 64}
instance : Fintype Input := have : Finite Input := (List.finite_length_lt _ _).to_subtype; .ofFinite _
instance (l : Label) : Fintype l.Out := by cases l <;> infer_instance
instance (l : Label) : Inhabited l.Out := by cases l <;> infer_instance
abbrev Table := (x : Label × Input) → x.1.Out
def Table.at (g : Table) (l : Label) (b : Bytes) : l.Out := if h : b.length < 2 ^ 64 then g (l, ⟨b, h⟩) else default
/-- ML-KEM, and a signature scheme on formatted messages with its key generation from a seed. -/
structure Fixed where
  (kemKey : Bytes → Bytes) (validKey : Bytes → Prop) (encapsulate : Bytes → Bytes → Option (Bytes × Bytes))
  (decapsulate : Bytes → Bytes → Option Bytes)
  (keygen : Bytes → Bytes × Bytes) (sign : Bytes → Bytes → Bytes → Bytes) (verify : Bytes → Bytes → Bytes → Prop)
/-- The message that FIPS 204 signs for a context string. -/
def formatted (ctx m : Bytes) : Bytes := 0 :: byte ctx.length :: ctx ++ m
/-- The oracles, with the inputs as hash.rs absorbs them. -/
def oracles (κ : Fixed) (g : Table) : Oracles :=
  let pair (k sid : Bytes) (i l : ℕ) := k ++ sid ++ word i ++ word l
  let half (v : Fin 64 → Fin 256) := (List.ofFn v).take 32
  { digest kind b := .ofFn (g.at .digest (byte kind :: b)), view V k b := .ofFn (g.at .view (V ++ byte k :: b))
    linkKemSeed l := .ofFn (g.at .linkKemSeed l), linkCoins l d := half (g.at .linkCoins (l ++ d))
    batchSeed l v t := .ofFn (g.at .batchSeed (l ++ v ++ t)), nonce l v t := .ofFn (g.at .nonce (l ++ v ++ t))
    spareSeed l v t := .ofFn (g.at .spareSeed (l ++ v ++ t)), hedgeSeed l v t := .ofFn (g.at .hedgeSeed (l ++ v ++ t))
    hedge s n := .ofFn (g.at .hedge (s ++ word n ++ word (n / 2 ^ 32)))
    signCoins k d h y := half (g.at .signCoins (k ++ d ++ h ++ y))
    sessionSeed s sid i := half (g.at .sessionSeed (s ++ sid ++ word i))
    dealtKey k sid i l := half (g.at .dealtKey (pair k sid i l)), keyName k sid i l := .ofFn (g.at .keyName (pair k sid i l))
    keyMask spare k sid i l y ct := half (if spare then g.at .spareMask (pair k sid i l ++ y ++ ct) else g.at .keyMask (pair k sid i l ++ y ++ ct))
    spareCoins k sid i l := half (g.at .spareCoins (pair k sid i l)), padHalf k sid i l := half (g.at .padHalf (pair k sid i l))
    tagKey k sid i l := half (g.at .tagKey (pair k sid i l)), tag k sid i l y := half (g.at .tag (pair k sid i l ++ y))
    challenge V k := Circuit.nth (g.at .challenge V) k, points k sid i l := Circuit.nth (g.at .points (pair k sid i l))
    pads k sid i l y b := Circuit.nth (g.at .pads (pair k sid i l ++ y ++ word b))
    givePad k sid i l V ct := Circuit.nth (g.at .give (pair k sid i l ++ V ++ ct))
    kemKey := κ.kemKey, validKey := κ.validKey, encapsulate := κ.encapsulate, decapsulate := κ.decapsulate
    sign sk ctx m rnd := if ctx.length ≤ 255 then κ.sign sk (formatted ctx m) rnd else zeros sigBytes
    verify vk ctx m σ := ctx.length ≤ 255 ∧ κ.verify vk (formatted ctx m) σ }

/-! ## Machines -/
inductive Job | keygen | sign (name : Bytes) (attempts atOnce : ℕ)
/-- What runs the members: their states, the shares that they store, and the public calls. -/
structure Machine where
  (σ Held : Type) (sharing : Held → Sharing) (log : σ → List (Bytes × Bytes × ℕ))
  (join : Identity → Committee → Job → ℕ → Bytes → Option Held → Bytes → Option (σ × Bytes))
  (step : σ → Identity → Bytes → Except Abort Bytes × σ) (approve : σ → Bytes → Bytes → σ) 
  (take : σ → Option Held → Option (Held × Bytes) × σ)
def Job.task (c : Committee) (wide : Bool) (held : Option Sharing) : Job → Task
  | .keygen => ⟨.keygen, c, none, 0, 0, wide, none⟩
  | .sign _ B w => ⟨.sign, c, held, B, w, wide, none⟩
/-- The specification as a machine. Its log gives the batch, the view and the count. -/
def machine (O : Oracles) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (wide : Bool) : Machine where
  σ := Member
  Held := Share
  sharing := (·.sharing)
  log x := x.log.map (x.batch.sid, ·)
  join me c job i link held := join O me (job.task c wide (held.map (·.sharing))) i link held
  step x me := x.step O H E Ends (some me)
  approve x := x.approve O
  take x := x.takeShare

/-! ## The game -/
abbrev Seed := Fin 64 → Fin 256
/-- `link` gives a party's signed link key, once. `record` fixes the committee, once. `endorse` gives the signed approval of a party that stores the key, where
the code needs no share for one. -/
inductive Move
  | hash (x : Label × Input) | link (i : ℕ) (purpose : Bytes) | record (c : Committee) | join (i : ℕ) (job : Job)
  | deliver (n : ℕ) (b : Bytes) | approve (n : ℕ) (context message : Bytes) | endorse (i : ℕ) (name m : Bytes)
abbrev Move.Reply : Move → Type | .hash x => x.1.Out | _ => Except Abort Bytes
/-- It gets the identity keys, and returns the name of a stored sharing, a formatted message and a signature. -/
abbrev Adversary := List Bytes → Prog Move Move.Reply (Bytes × Bytes × Sig)
/-- `approved` lists each party with a key and a message that its caller approved. -/
structure State (M : Machine) where
  (linked : List ℕ) (record : Option Committee) (procs : List (ℕ × Job × M.σ)) (disk : List (ℕ × M.Held))
  (approved : List (ℕ × (Rho × Vec 6 Fq) × Bytes))
variable (p : Setup) (κ : Fixed) (g : Table) (M : Machine) (ids links : Fin p.N → Seed)
def Honest (i : ℕ) : Prop := ∃ j ∉ p.C, i = j.val + 1
def identity (i : ℕ) (fresh : Bytes) : Identity :=
  let s := List.ofFn (Circuit.nth ids (i - 1)); let k := κ.keygen (s.take 32)
  ⟨k.1, k.2, s.drop 32, fresh⟩
def State.stored {M : Machine} (s : State M) (i : ℕ) (name : Bytes) : Option M.Held :=
  (s.disk.find? fun x => x.1 = i ∧ (M.sharing x.2).name = name).map (·.2)
/-- The answer to a move. A purpose, a delivery or a message with its context is refused at `2^62` bytes or more, since no machine holds so many. Fresh bytes
are drawn for each process and each signature of a caller. -/
def answer : (x : Move) → State M → Prog Empty (fun _ => Unit) (x.Reply × State M) := fun x s =>
  let O := oracles κ g; let me := identity p κ ids; let link (i : ℕ) := List.ofFn (Circuit.nth links (i - 1))
  let no : Except Abort Bytes × State M := (throw .outOfTurn, s)
  match x with
  | .hash x => pure (g x, s)
  | .link i purpose => if Honest p i ∧ i ∉ s.linked ∧ purpose.length < 2 ^ 62 then (fun v => (pure (linkRecord O (me i (List.ofFn v)) (link i) purpose),
      { s with linked := i :: s.linked })) <$> sample (unif Seed) else pure no
  | .record c => pure <| if s.record = none ∧ c.keys.length = p.N ∧ c.T = p.T ∧ c.f = p.f ∧ c.label.length = 32 ∧ (c.origin.length = 64 ∧ c.parent.length = 64) ∧
      ∀ i, Honest p i → i ∈ s.linked ∧ c.keys.getD (i - 1) [] = (me i []).vk then (pure [], { s with record := some c }) else no
  | .join i job => match s.record with
    | some c => if Honest p i ∧ s.procs.length < p.procs then (fun v =>
        let held := match job with | .keygen => (s.disk.find? (·.1 = i)).map (·.2) | .sign name .. => s.stored i name
        (M.join (me i []) c job i (link i) held (List.ofFn v)).elim no fun y => (pure y.2, { s with procs := s.procs ++ [(i, job, y.1)] }))
        <$> sample (unif Seed) else pure no
    | none => pure no
  | .deliver n b => pure <| if 2 ^ 62 ≤ b.length then no else (s.procs[n]?).elim no fun x =>
      let y := M.step x.2.2 (me x.1 []) b; let z := M.take y.2 ((s.disk.find? (·.1 = x.1)).map (·.2))
      (z.1.elim y.1 (pure ·.2), { s with procs := s.procs.set n (x.1, x.2.1, z.2), disk := s.disk ++ z.1.toList.map (x.1, ·.1) })
  | .approve n ctx m => pure <| if 2 ^ 62 ≤ ctx.length + m.length then no else match s.procs[n]? with
    | some (i, .sign name B w, x) => (s.stored i name).elim no fun h => (pure [],
      { s with procs := s.procs.set n (i, .sign name B w, M.approve x ctx m)
               approved := if ctx.length ≤ 255 then (i, ((M.sharing h).rho, (M.sharing h).t), formatted ctx m) :: s.approved
                 else s.approved })
    | _ => no
  | .endorse i name m => if 2 ^ 62 ≤ m.length then pure no else (s.stored i name).elim (pure no) fun h => let k := M.sharing h
      (fun v => (pure ((me i (List.ofFn v)).sign O "gyre/approval" (O.digest 21 ((s.record.map (·.name O)).getD [] ++ keyName O k.rho k.t ++ m))),
        { s with approved := (i, (k.rho, k.t), m) :: s.approved })) <$> sample (unif Seed)
/-- The openings after a lock, once for each job, batch and view, and the batches of key generation among them. -/
def State.opened {M : Machine} (s : State M) : List (Job × Bytes × Bytes × ℕ) :=
  (s.procs.flatMap fun x => (M.log x.2.2).map (x.2.1, ·)).dedup
def State.born {M : Machine} (s : State M) : List Bytes :=
  (s.opened.filterMap fun x => match x.1 with | .keygen => some x.2.1 | _ => none).dedup
/-- The adversary wins with a signature that the stock verifier accepts under a stored key, on a message that fewer than
`T - |C|` honest parties approved, in a run with at most `NG` key generations and `N` attempts that opened. -/
def game (machine : Table → Machine) (H : Bytes → Out) (E : Rho → Mat) (NG N : ℕ) (𝒜 : Adversary) : ℝ := Env.closed.Pr do
  let g ← sample (unif Table); let ids ← sample (unif (Fin p.N → Seed)); let links ← sample (unif (Fin p.N → Seed))
  let ((name, m, σ), s) ← (𝒜 ((upTo p.N).map fun i => if Honest p i then (identity p κ ids i []).vk else [])).serve
    (answer p κ g (machine g) ids links) ⟨[], none, [], [], []⟩
  let some h := s.disk.find? fun x => ((machine g).sharing x.2).name = name | pure False
  let k := (machine g).sharing h.2
  pure ((← accepts (fun x => pure (H x)) 55 (.of (k.rho, E k.rho) k.t) m σ) ∧
    #p.C + #{j : Fin p.N | (j.val + 1, (k.rho, k.t), m) ∈ s.approved} < p.T ∧ s.born.length ≤ NG ∧ (s.opened.map (·.2.2.2)).sum ≤ N)
end Gyre.Party
