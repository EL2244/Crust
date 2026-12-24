import Pingo.Statement.Claim
import Pingo.Engine.Statement.Coin

/-! # Pingo: the protocol with its engine

`Statement/Protocol` takes the coins from a functionality. Here `whole` is the same scheme with the engine of
`Engine/Statement` in step 2: the signer forms the name, answers the coordinator's replies round by round, sends Verdict, and goes
on to its roots if the reply to Verdict is right. All other steps and the vault are those of `scheme`. `relay` turns an adversary
of `whole` into an adversary of `scheme`, and `WithEngine` bounds what is lost.

**Model.** Seeds, hashes, keys and draws are ideal as in `Statement/Protocol`.
* The field is any field with `2^256` elements, with any points, fifteen distinct nodes and any linear map to bits that fixes 1
  (`Arith`). The specification fixes one such choice. Points of bits lie in this field, not in its subfield of bytes.
* The four streams of the engine under one name or digest form one further cell on the tape of a group (`Page`). The bits `b_U`
  are the cells that the later steps read.
* The name is the oracle of `scheme` under the label pool, and the chain is one more random oracle.
* A reply is a decoded message, and the test that it is zero at unused positions stands for the test of length and fill.
* Messages, pages and answers of the chain have positions for all `2^32` names of attempts. A run reads those of its pool alone.
* A signer keeps no record of its bytes of step 1. A reply that fails or comes out of turn ends the pool.

**The reduction** runs the adversary once. It keeps the chain and the pages as tables of its own, of which it reads only the
entries that are asked for. At each start of a signer it reads the bits of the pool on the tapes of groups with a corrupt member, up
to `2^{38.4}` at 17 signers. These reads call no oracle, and no count holds them. -/
noncomputable section
namespace Pingo
open Classical Finset Function
open Common Common.Threshold
open Engine (Setting)
open Engine.Setting
variable {Γ : Family} {Q α β : Type} {R : Q → Type}

/-! ## The setting -/
/-- The field of the engine, the points of the signers, the nodes of the check and the map to bits. -/
structure Arith (Γ : Family) where
  K : Type
  [field : Field K] [fin : Fintype K] [char : CharP K 2]
  (place : Places Γ.row.T K) (node : ℕ → K) (bit : K →+ Engine.Bit)
  le : Γ.row.active ≤ Γ.row.T
attribute [instance] Arith.field Arith.fin Arith.char
/-- The field has `2^256` elements, the map to bits fixes 1, and the first fifteen nodes differ. -/
def Arith.Fit (κ : Arith Γ) : Prop := Fintype.card κ.K = 2 ^ 256 ∧ κ.bit 1 = 1 ∧ Set.InjOn κ.node (Set.Iio 15)
variable (κ : Arith Γ)

/-- The place in slot `s` of block `b`. -/
def Arith.seat (b : Serial) : Slot Γ ↪ Place Γ := ⟨fun s => Γ.seat (s.castLE κ.le) b s, fun s t e => Fin.ext <| by
  have := Nat.ModEq.add_left_cancel' _ (congrArg Fin.val e)
  rwa [Nat.ModEq, Nat.mod_eq_of_lt (s.2.trans_le κ.le), Nat.mod_eq_of_lt (t.2.trans_le κ.le)] at this⟩
/-- The numbers below `n`, rising. -/
def upTo (n : Serial) : List Serial := (List.finRange _).filter (· < n)
/-- A layout as the engine reads it. Attempts are ordered by block and then by number. -/
def Arith.lay (L : Layout Γ) : Engine.Layout (Party Γ) (Serial × Serial) Γ.row.T Γ.row.active :=
  ⟨L.S.toEmbedding, upTo L.blocks ×ˢ upTo L.size,
    ((List.nodup_finRange _).filter _).product ((List.nodup_finRange _).filter _), fun a => κ.seat a.1⟩
/-- The circuit of the row. -/
abbrev Family.circuit (Γ : Family) := Engine.coinCircuit Γ.row.active Γ.row.nE Γ.row.far
/-- A message of a round, or a reply. -/
abbrev Arith.Msg := Engine.Message Γ.circuit.P (Serial × Serial) κ.K
/-- The types and public maps, with no test on replies. -/
abbrev Arith.bare : Setting where
  Party := Party Γ
  Att := Serial × Serial
  Nonce := Salt
  Dg := Dig
  Name := Layout Γ × (Place Γ → Salt)
  Str := κ.Msg
  Pos := Option (Γ.circuit.P × Serial × Serial)
  F := κ.K
  T := Γ.row.T
  f := Γ.row.f
  T' := Γ.row.active
  place := κ.place
  node := κ.node
  bit := κ.bit
  circ := Γ.circuit
  corrupt := ∅
  parse x := some (κ.lay x.1, x.2)
  read _ _ e := some e
  spot _ p a := some (p, a)
  first := none
/-- The setting of the engine, where the parties in `C` are corrupt. Honest code runs at the empty set. -/
abbrev Arith.setting (C : Finset (Party Γ)) : Setting :=
  { κ.bare with corrupt := C, read L r e := if keep (G := κ.bare) L r e = e then some e else none }
/-- The setting in which honest code runs. -/
abbrev Arith.own : Setting := κ.setting ∅

/-! ## Oracles, pages and code -/
/-- An input of the chain: the round, the digest before it and the reply. -/
abbrev Arith.Chain := ℕ × Dig × κ.Msg
/-- The oracles of `scheme`, and the chain. -/
abbrev Arith.Ora := Pingo.Ora Γ ⊕ κ.Chain
abbrev Arith.Ans : κ.Ora → Type := Two Ora.Ans fun _ => Dig × κ.bare.Coins
/-- The random oracle model. -/
def Arith.rom : Env κ.Ora κ.Ans := .random fun
  | .inl z => Folding.answers (unif Dig) (unif F) Other.law z
  | .inr _ => unif (Dig × κ.bare.Coins)
/-- The streams of one group under one name or digest: draws, blinds, the pads of each round and those of Verdict. -/
abbrev Arith.Page :=
  κ.bare.Draw × (Place Γ → κ.K) × (Fin (Γ.circuit.depth + κ.bare.top + 2) → κ.Msg) × (Place Γ → κ.K)
abbrev Arith.Pages := Finset (Party Γ) → Dig → κ.Page
instance : Inhabited κ.Page := ⟨⟨0, 0, 0, 0⟩, 0, 0, 0⟩
instance : Fintype κ.Page := inferInstance
instance : Fintype κ.Pages := @Pi.instFintype _ _ _ _ fun _ => inferInstanceAs (Fintype (Dig → _))
/-- The table of the engine from pages and bits. -/
def Arith.table (C : Finset (Party Γ)) (S : κ.Pages) (B : Dig → Finset (Party Γ) → κ.bare.Bits) : (κ.setting C).Table where
  draw n A := ⟨(S A n).1.fair, (S A n).1.mask, (S A n).1.level, (S A n).1.last⟩
  bits := B
  blind g A := (S A g).2.1
  pad r g A := (S A g).2.2.1 r
  verdict g A := (S A g).2.2.2
/-- A read on the tape of a group: a cell of `scheme`, or a page. -/
inductive Read (κ : Arith Γ) | cell (A : Finset (Party Γ)) (c : Cell Γ) | page (A : Finset (Party Γ)) (g : Dig)
abbrev Read.Ans {κ : Arith Γ} : Read κ → Type | cell _ c => c.Ans | page .. => κ.Page
/-- A member reads the tape of its group, and others get a fixed value. -/
def Read.answer {κ : Arith Γ} (who : Option (Party Γ)) (z : Tapes Γ × κ.Pages) : (x : Read κ) → x.Ans
  | cell A c => if ∃ i ∈ who, i ∈ A then z.1 A c else default
  | page A g => if ∃ i ∈ who, i ∈ A then z.2 A g else default
abbrev Arith.Code := Prog (κ.Ora ⊕ Read κ) (Two κ.Ans Read.Ans)

/-- One read for each group in a list, as a table over all groups. -/
def gather {ι : Type} [Fintype ι] [Inhabited β] (G : ι → Finset (Party Γ)) (f : Finset (Party Γ) → Prog Q R β) :
    Prog Q R (Finset (Party Γ) → β) := (extend G · default) <$> every fun u => f (G u)
/-- The bits of the sets of a pool, by a program for one bit. -/
def Arith.bitsOf (L : Layout Γ) (read : Finset (Party Γ) → Serial → Serial → Place Γ → Fin 13 → Prog Q R Bool) :
    Prog Q R (Finset (Party Γ) → κ.bare.Bits) :=
  gather L.group fun A => uncurry <$> below L.blocks default fun b => below L.size default fun k =>
    every fun s => every fun l => read A b k (κ.seat b s) l

/-! ## The signer -/
/-- What the coordinator sends: a message of `scheme`, the reply to a round, or the reply to Verdict, which asks for the roots. -/
inductive Inbound (κ : Arith Γ) | old (x : In Γ) | reply (e : κ.Msg) | verdict (y : κ.K)
/-- What the engine sends: nothing, the message of a round, or the messages of Verdict. -/
abbrev Arith.Sent := Option (κ.Msg ⊕ (Place Γ → κ.K))
def Arith.sent {C : Finset (Party Γ)} : (κ.setting C).Out → κ.Sent
  | .stop => none | .round m => some (.inl m) | .verdict m => some (.inr m)
/-- The state of a party: that of `scheme`, and the view of the engine in each run. -/
structure Signer (κ : Arith Γ) where (state : State Γ) (view : ℕ → κ.own.View := fun _ => ⟨0, []⟩)
variable {κ}

/-- How the calls of a step of `scheme` are answered, where `out` is the output of the engine. -/
def inward (out : Option (Coins × Dig)) : (x : Ora Γ ⊕ Ask Γ) → κ.Code (Two Ora.Ans Ask.Ans x)
  | .inl z => call (R := Two κ.Ans Read.Ans) (.inl (.inl z))
  | .inr (.read A c) => call (R := Two κ.Ans Read.Ans) (.inr (.cell A c))
  | .inr (.result ..) => pure out
  | .inr (.peek ..) => pure none
  | .inr (.start ..) | .inr (.pass ..) => pure ()
/-- The hash of the engine. -/
def hashing : (z : κ.own.Hash) → κ.Code (Hash.Ans _ z)
  | .name x => call (R := Two κ.Ans Read.Ans) (.inl (.inl (.other (.digest (.pool x.1 x.2)))))
  | .chain r g e => call (R := Two κ.Ans Read.Ans) (.inl (.inr (r, g, e)))
/-- The streams that the signer at place `j` reads on the view `v`: the pages of all sets and of its pairs under the name and under
the newest digest, and the bits under the name. -/
def streams (L : Layout Γ) (j : Place Γ) (v : κ.own.View) : κ.Code κ.own.Table := do
  let pages (g : Dig) : κ.Code _ := gather (Sum.elim L.group fun l => {L.S j, L.S l}) fun A =>
    call (R := Two κ.Ans Read.Ans) (.inr (.page A g))
  let x ← pages v.pid; let y ← pages v.now
  let b ← κ.bitsOf L fun A b k p l => call (R := Two κ.Ans Read.Ans) (.inr (.cell A (.bit v.pid b k p l)))
  pure (κ.table ∅ (fun A g => if g = v.pid then x A else y A) fun _ => b)

namespace Signer
variable (i : Party Γ) (n : ℕ) (s : Signer κ)
/-- A step of `scheme`. -/
def old (x : Command (types Γ) ⊕ In Γ) (out : Option (Coins × Dig)) : κ.Code ((Option (Said Γ) × κ.Sent) × Signer κ) :=
  (fun a => ((a.1, none), { s with state := a.2 })) <$> (s.state.step i n x).via (inward out)
/-- The layout, the place and the name of a run whose engine is running. -/
def running : Option (Layout Γ × Place Γ × Dig) := match s.state.desk.pool n with
  | some ⟨L, j, .started pid⟩ => some (L, j, pid)
  | _ => none
/-- The signer takes the view `v` and sends on it. -/
def sends (o : Option (Said Γ)) (L : Layout Γ) (j : Place Γ) (v : κ.own.View) : κ.Code ((Option (Said Γ) × κ.Sent) × Signer κ) :=
  (fun t => ((o, κ.sent (send (κ.lay L) j v t)), { s with view := update s.view n v })) <$> streams L j v
/-- A step. The step Roots with no output of the engine ends the pool. -/
def step : Command (types Γ) ⊕ Inbound κ → κ.Code ((Option (Said Γ) × κ.Sent) × Signer κ)
  | .inl t => s.old i n (.inl t) none
  | .inr (.old (.coins list)) => do
    let a ← s.old i n (.inr (.coins list)) none
    (a.2.running n).elim (pure a) fun (L, j, pid) => a.2.sends n a.1.1 L j ⟨pid, []⟩
  | .inr (.old x) => s.old i n (.inr x) none
  | .inr (.reply e) => (s.running n).elim (s.old i n (.inr .roots) none) fun (L, j, _) =>
    if (s.view n).len < last (G := κ.own) (κ.lay L) then do
      (← advance hashing (κ.lay L) (s.view n) e).elim (s.old i n (.inr .roots) none) (s.sends n none L j)
    else s.old i n (.inr .roots) none
  | .inr (.verdict y) => (s.running n).elim (s.old i n (.inr .roots) none) fun (L, j, _) => do
    let v := s.view n; let t ← streams L j v
    s.old i n (.inr .roots) (if ¬ v.len < last (G := κ.own) (κ.lay L) ∧ y = toward (κ.lay L) v t j j then
      some (curry (shownCoins v.seen), v.now) else none)
end Signer

/-- The scheme with its engine. -/
abbrev whole (κ : Arith Γ) : Scheme (types Γ) κ.Ora κ.Ans where
  In := Inbound κ
  Out := Option (Said Γ) × κ.Sent
  State := Signer κ
  Shared := Tapes Γ × κ.Pages
  Ask := Read κ
  Ans := Read.Ans
  setup := do
    let (p, s, z) ← onOracles (scheme Γ).setup
    pure (p, fun i => { state := s i }, z.tapes, ← sample (unif _))
  card _ i := i
  given p h := h = holding p
  coins := .pure ()
  step i n x _ s := (fun a => ((a.1, []), a.2)) <$> s.step i n x
  ideal _ who x z := pure (x.answer who z, z)
  verify p k m s := onOracles ((scheme Γ).verify p k m s)

/-! ## The reduction -/
/-- What the reduction knows of a run: the layout, the bytes of step 1, and the name while the engine is running. -/
structure Seen (Γ : Family) where (L : Layout Γ) (ν : Salt) (pid : Option Dig := none)
/-- The state of the reduction: the simulator, the table of the chain, the bits that were read, the runs, and for each name the
signers that have started and the digest once it is named. -/
structure Relay (κ : Arith Γ) (C : Finset (Party Γ)) where
  sim : (κ.setting C).Sim := ⟨none, fun _ _ => .unused, fun _ _ => 0, ⟨fun _ _ _ => none, fun _ _ => none, fun _ _ => none⟩⟩
  chain : κ.Chain → Option (Dig × κ.bare.Coins) := fun _ => none
  bits : Dig → Finset (Party Γ) → κ.bare.Bits := default
  run : Party Γ → ℕ → Option (Seen Γ) := fun _ _ => none
  started : Dig → Finset (Party Γ) := fun _ => ∅
  named : Dig → Option Dig := fun _ => none
/-- Programs that make the moves of `scheme`. -/
abbrev Moves (Γ : Family) := Prog (Move (scheme Γ)) Move.Reply
/-- One move. -/
def makes (x : Move (scheme Γ)) : Moves Γ x.Reply := call x
/-- The message of `scheme` that stands for a message of `whole`. -/
def Inbound.plain : Inbound κ → In Γ | old x => x | _ => .roots

namespace Relay
variable {C : Finset (Party Γ)} (S : κ.Pages)
/-- The state with a new record of run `n` of party `i`. -/
def note (s : Relay κ C) (i : Party Γ) (n : ℕ) (r : Option (Seen Γ)) : Relay κ C :=
  { s with run := update s.run i (update (s.run i) n r) }
/-- The name of a pool. -/
def name (x : Layout Γ × (Place Γ → Salt)) : Moves Γ Dig := makes (.oracle (.other (.digest (.pool x.1 x.2))))
/-- The chain, from the own table. -/
def link (z : κ.Chain) (s : Relay κ C) : Moves Γ ((Dig × κ.bare.Coins) × Relay κ C) := (s.chain z).elim
  ((fun a => (a, { s with chain := update s.chain z (some a) })) <$> sample (unif _)) fun a => pure (a, s)
/-- The simulator's calls in a run on the name `pid` with the layout `L`, where `d` are the masked coins. A signer passes if all
honest signers have started and no other digest is named. -/
def side (L : Layout Γ) (pid : Dig) (d : Coins) : (c : (κ.setting C).FCall) → Relay κ C → Moves Γ (FCall.Ans _ c × Relay κ C)
  | .hash (.chain r g e), s => s.link (r, g, e)
  | .hash (.name _), s => pure (pid, s)
  | .start i .., s => pure (some (pid, uncurry d), { s with started := update s.started pid (insert i (s.started pid)) })
  | .judge i _ (some g), s =>
    if (∀ j, L.S j ∉ C → L.S j ∈ s.started pid) ∧ (s.named pid = none ∨ s.named pid = some g) then
      (fun _ => ((), { s with named := update s.named pid (some g) })) <$> makes (.ideal none (.pass pid L i g))
    else pure ((), s)
  | .judge _ _ none, s | .fix _, s => pure ((), s)
  | .draw _, s | .result .., s | .bits .., s => pure (none, s)
/-- One call of the simulator, on the own pages and the bits that were read. -/
def simulate (L : Layout Γ) (pid : Dig) (d : Coins) (c : (κ.setting C).Call) (s : Relay κ C) :
    Moves Γ (Call.Ans _ c × Relay κ C) :=
  (fun a => (a.1.1, { a.2 with sim := a.1.2 })) <$>
    (simulator c { s.sim with known := some (κ.table C S s.bits) }).serve (side L pid d) s
/-- A step is handed on. -/
def hand (i : Party Γ) (n : ℕ) (x : Command (types Γ) ⊕ In Γ) :
    Moves Γ (Option ((Option (Said Γ) × κ.Sent) × List (Note (types Γ)))) :=
  Option.map (fun y => ((y.1, none), y.2)) <$> makes (.step i n x)
/-- A bit on the tape of a group, read in the name of a corrupt member if there is one. -/
def known (C : Finset (Party Γ)) (pid : Dig) (A : Finset (Party Γ)) (b k : Serial) (p : Place Γ) (l : Fin 13) : Moves Γ Bool :=
  if h : ∃ c ∈ C, c ∈ A then (·.getD false) <$> makes (.ideal (some h.choose) (.read A (.bit pid b k p l)))
  else pure false
/-- The answer to a move of the adversary. -/
def move : (x : Move (whole κ)) → Relay κ C → Moves Γ (x.Reply × Relay κ C)
  | .oracle (.inl z), s => (·, s) <$> makes (.oracle z)
  | .oracle (.inr z), s => s.link z
  | .corrupt i, s => (fun r => (r.map fun x => { state := x }, s)) <$> makes (.corrupt i)
  | .ideal c (.cell A x), s => (·, s) <$> makes (.ideal c (.read A x))
  | .ideal c (.page A g), s => pure (if ∀ i ∈ c, i ∈ C then some (if ∃ i ∈ c, i ∈ A then S A g else default) else none, s)
  | .step i n (.inl t), s => do
    let r ← hand i n (.inl t)
    pure (r, match t, r with
      | .other (some L), some ((some (.fresh ν), _), _) => s.note i n (some { L, ν })
      | _, _ => s)
  | .step i n (.inr y), s => match y, s.run i n with
    | .old (.coins list), some ⟨L, ν, none⟩ => do
      match ← hand i n (.inr (.coins list)) with
      | some ((some .done, _), _) =>
        let pid ← name (L, list)
        let b ← κ.bitsOf L (known C pid)
        let d ← makes (.ideal none (.peek pid L))
        let a ← simulate S L pid (d.join.getD 0) (.start i ν (L, list)) { s with bits := update s.bits pid b }
        pure (some ((some .done, a.1.bind fun o => κ.sent o.2), []), a.2.note i n (some ⟨L, ν, some pid⟩))
      | r => pure (r, s.note i n none)
    | .reply e, some ⟨L, ν, some pid⟩ => do
      let a ← simulate S L pid 0 (.reply i ν e) s
      if κ.sent a.1 = none then (·, a.2.note i n none) <$> hand i n (.inr .roots) else pure (some ((none, κ.sent a.1), []), a.2)
    | .verdict y, some ⟨L, ν, some pid⟩ => do
      let a ← simulate S L pid 0 (.verdict i ν y) s
      (·, a.2.note i n none) <$> hand i n (.inr .roots)
    | y, _ => (·, if y.plain.block = none then s.note i n none else s) <$> hand i n (.inr y.plain)
end Relay

/-- The adversary of `scheme` that runs the adversary `A` of `whole`. -/
def relay (C : Finset (Party Γ)) (A : Adversary (whole κ) α) : Adversary (scheme Γ) α := fun v => do
  let S ← sample (unif κ.Pages)
  Prod.fst <$> (A (v.1, fun i => (v.2 i).map fun x => { state := x })).serve (Relay.move (C := C) S) {}

/-! ## The claim -/
/-- The chance of a forgery, as in `forgery`. -/
def Arith.forgery (κ : Arith Γ) (C : Finset (Party Γ)) (A : Adversary (whole κ) (Forgery (types Γ))) : ℝ :=
  let M : Model (whole κ) := .static fun _ => Γ.row.f
  M.adv κ.rom C (M.unapproved 4) A
/-- A step of `whole` as a step of `scheme`. -/
def plainStep : Move (whole κ) → Option (Move (scheme Γ)) | .step i n x => some (.step i n (x.map id (·.plain))) | _ => none
/-- The counts of `Budget.Holds` on an adversary of `whole`. Calls of the chain count in `q`, and the engine's replies in `m`. -/
def Budget.Covers (N : Budget) (A : Adversary (whole κ) α) : Prop := ∀ v,
  Law.Calls Move.isOracle (A v) N.q ∧ Law.Calls (fun | .step .. => true | _ => false) (A v) N.m ∧
  Law.Calls (fun | .step _ _ (.inl (.other _)) => true | _ => false) (A v) N.n ∧
  Weighs (fun | .step _ _ (.inl (.other (some L))) => L.blocks * L.size | _ => 0) (A v) N.w ∧
  Tallies (fun x s => (plainStep x).elim (0, s) (naming · s)) (A v) (fun _ _ => none, ∅) N.a ∧
  Law.Calls (fun | .step _ _ (.inr (.old (.prove ..))) => true | _ => false) (A v) N.s ∧
  Law.Calls (fun | .step _ _ (.inr (.old (.answer ..))) => true | _ => false) (A v) N.r
/-- The counts of the reduction: one more call of an oracle for each step. -/
def Budget.relayed (N : Budget) : Budget := { N with q := N.q + N.m }
/-- The loss: the bound of Theorem C, bytes of step 1 that repeat at a signer, and two inputs with one name. -/
def Budget.engine (N : Budget) (κ : Arith Γ) (C : Finset (Party Γ)) : ℝ :=
  (κ.setting C).bound (N.q + N.m) N.n + N.n ^ 2 / 2 ^ 256 + (N.q + N.m) ^ 2 / 2 ^ 512

/-- **The engine can stand in for the functionality.** A forger against the protocol with its engine gives one against the
protocol with ideal coins. -/
def WithEngine : Prop := ∀ (Γ : Family) (κ : Arith Γ) (C : Finset (Party Γ)) (A : Adversary (whole κ) (Forgery (types Γ)))
  (N : Budget), Γ.row ∈ Coin.rows → #C ≤ Γ.row.f → κ.Fit → N.Covers A →
  κ.forgery C A ≤ forgery Γ C (relay C A) + N.engine κ C
/-- **The counts of the reduction.** -/
def RelayCounts : Prop := ∀ (Γ : Family) (κ : Arith Γ) (C : Finset (Party Γ)) (A : Adversary (whole κ) (Forgery (types Γ)))
  (N : Budget), N.Covers A → N.relayed.Holds (relay C A)
/-- **The figure.** For at most `2^128` starts the loss is at most `Q 2^-252 + 2 Q² 2^-512 + n² 2^-256`, for `Q = q + m`. -/
def EngineFigure : Prop := ∀ (Γ : Family) (κ : Arith Γ) (C : Finset (Party Γ)) (N : Budget), κ.Fit → N.n ≤ 2 ^ 128 →
  N.engine κ C ≤ (N.q + N.m) / 2 ^ 252 + 2 * (N.q + N.m) ^ 2 / 2 ^ 512 + N.n ^ 2 / 2 ^ 256
end Pingo
