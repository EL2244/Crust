import StagedHelpers.Statement.Values
/-! # Staged openings on three helpers: the honest parties and the game on messages

The adversary plays one helper, the corrupt signers, the coordinator and the network. If no helper is corrupt, it may follow the protocol as that helper. The
*book* holds the memory of the honest helpers and signers, and a history. With all rules kept, parties test it only for the cap, which is the count `Q_s` of
proofs/nunatak.md and no rule of theirs. The code `parties` tests requests and moves marks. It takes
the values of messages from a *source*, which is `real` in the game and a simulator in `Translator`.

**Ideal here:** key generation (one run, one key), registration, and batches.
* A signer is a registration, and the set of corrupt ones is fixed. Since the adversary says whom a helper lists, it chooses at each registration whether the signer is
  corrupt. A helper lists at most `T - 1` corrupt signers at a time. Both holders of a piece use the signer's own seed.
* Seeds and pair keys that the adversary lacks are random functions. It names the streams of all other seeds when it names a request, also those of honest
  signers for the two pieces that the corrupt helper holds.
* The adversary chooses names and fresh values. A name serves one request, and a party takes no fresh value twice. A MAC is a random function of all that it covers.
  A verdict covers the list itself, with no hash. The hash of views is a random oracle, where proofs/nunatak-helpers.md asks for collision resistance alone.
* A batch gives the true roundings and the true list of `w~₁`. The adversary may see them as soon as a request with an honest signer has a name, and an evaluator
  that has begun is delivered when the adversary says. A token that passes on a value which its evaluator did not give counts as a win.

Streams are named with the batch, so a premise on the order of pieces and coins has no place in this game. ML-KEM, PRFs,
links, fingerprints, names, fresh values, key generation and the engine are not priced in this file.

**The game follows the specification (specs/stored-value.md) where proofs/nunatak-helpers.md is wider.** A party keeps one waiting fresh value, bound to pool
and plan, and an evaluator runs one exchange at a
time. A batch has at most 64 new nonces and 64 attempts, as in both. The dealer sends no `M`. Step 3 needs a held nonce. All parties refuse a form outside `forms`. In one
place it follows proofs/nunatak-helpers.md where the specification is wider: a named nonce comes with its old request, so the dealer answers on no old name that a request of the pool lacks.

**The adversary gets more than in proofs/stored-value.md.** A signer sends all of `ψ'_j` when it fixes `c`, and all of `ψ_j` when it spends the nonce, so bits on request and
repeats are left out. Each message that is handed to a signer counts as approved, and no approval ends. Both evaluators send the corrections of piece `C`, the
roundings and the list, and each sends `M` of both its pieces. A refusal closes nothing but in a release, and the adversary may close any attempt.

**Not covered:** the plain form of proofs/nunatak-helpers.md with `e` modulo 64, four helpers, packed helpers, several runs of key generation,
copied or restored memory, adaptive corruption and quantum calls. -/
noncomputable section
namespace StagedHelpers
open Classical Finset Function Common Nunatak
open Nunatak.Protocol (Party Role Roles ModPair lackedBy roleOf)

/-- The threshold, the forms that the key serves, the corrupt helper and signers, and a cap on the attempts that take a message. -/
structure Setting where (T : ℕ) (forms : Set Form) (corrupt : Party) (bad : Set ℕ) (cap : ℕ)
/-- The rules of use. The game keeps all of them, and the control `Witness.threshold` drops the first. -/
inductive Rule | threshold | covered | marked | byMaker | closed | ownMark | ordered | once | fixedOnce
variable (L : Lock)
/-- A request with the streams and the values of pair keys that the adversary names. -/
structure Batch where (rq : Request) (streams : Seeds L) (short : Piece → Short)
inductive Stage | unused | started | fixed | spent | closed
/-- The record of an attempt at a signer: the last step, `M'`, `R'`, `w₁` and `c`. -/
structure Record where (stage : Stage := .unused) (msg : Bytes := []) (told : Piece → L.F := 0) (w1 : High := 0) (c : Chal := 0)
/-- A pool and a plan with the fresh value that waits for their request. -/
abbrev Waiting := Option (Pool × Plan × ℕ)
/-- The memory of a signer: the lists of its batches, its records, the nonces that it holds, and their marks. -/
structure Memory where
  (waiting : Waiting := none) (lists : ℕ → Option (Ix → High) := fun _ => none) (records : Item → Record L := fun _ => {})
  (held : Set Item := ∅) (mark : Item → Option Item := fun _ => none)
/-- The memory of a helper: its list of signers, and the batch that it has begun. -/
structure Desk where (listed : Finset ℕ := ∅) (waiting : Waiting := none) (work : Option ℕ := none)
structure Book where
  batches : List (ℕ × Batch L) := []
  (helper : Party → Desk := fun _ => {}) (signer : ℕ → Memory L := fun _ => {})
  /-- The fresh values that each party has used. -/
  drawn : Party ⊕ ℕ → Set ℕ := fun _ => ∅
  /-- The history: what a signer took, fixed, spent a nonce on and answered, the MACs that helpers gave, the attempts with a message, and a false token. -/
  (took : Item → ℕ → Option Bytes := fun _ _ => none) (fixed : Item → ℕ → Option ((Piece → L.F) × Chal) := fun _ _ => none)
  (spent : Item → ℕ → Option Item := fun _ _ => none) (answered : Item → ℕ → Option (ModPair × L.F × L.F) := fun _ _ => none)
  (given : Set Mac := ∅) (tries : Finset Item := ∅) (slip : Prop := False)
/-- The roundings of the new nonces of a batch, and its list. -/
abbrev Outputs := (Ix → Top) × (Ix → High)

/-- The moves of the adversary. An evaluator is named by `e`, and is the helper that has this role in the pool. -/
inductive Move
  | hash (z : Hash L) | list (h : Party) (j : ℕ) | remove (h : Party) (j : ℕ) | name (b : ℕ) (x : Batch L) | look (b : ℕ)
  | deal (b : ℕ) | ready (e : Fin 2) (pool : Pool) (plan : Plan) (n : ℕ) | begin (e : Fin 2) (b : ℕ) (olds : Item → Top × Word) | deliver (e : Fin 2) (b : ℕ)
  | abandon (h : Party)
  | «open» (j : ℕ) (pool : Pool) (plan : Plan) (n : ℕ) | accept (j b : ℕ) (list : Ix → High) (verdicts : Fin 2 → Word)
  | start (j : ℕ) (α : Item) (msg : Bytes) | fix (j : ℕ) (α : Item) (told : Piece → L.F) | spend (j : ℕ) (α : Item)
  | release (j : ℕ) (α : Item) (v : ModPair) | close (j : ℕ) (α : Item) | drop (j : ℕ) (ν : Item) | restart (j : ℕ)
variable {L}
/-- A refused move gets `none`. A delivery gives rows, outputs, tokens and verdicts. A fix gives `ψ_j` (early) or `ψ'_j` (late and bare), a spend gives `ψ_j` with the
subkeys (late) or the shares of `R^V` (seeds), and a release gives six values if the test passes. -/
abbrev Move.Reply : Move L → Type
  | hash z => z.Val | look _ => Option Outputs | deal _ => Option (Rows L) | ready .. | «open» .. | begin .. | accept .. => Prop
  | deliver .. => Option (Rows L × Outputs × (Ix → Word) × (ℕ → Word))
  | start .. => Option (Piece → L.F) | fix .. => Option ModPair | spend .. => Option (Vec 5 Fq × (Piece → Word) × (Piece → L.F))
  | release .. => Option (Option (Piece → L.F × L.F)) | _ => Unit
variable (L) in
/-- Where values come from. Each step of a signer reads the book after its marks have moved. `test` says whether a MAC holds. -/
structure Source (Q : Type) (R : Q → Type) (σ : Type) where
  hash : (z : Hash L) → σ → Prog Q R (z.Val × σ)
  (mac : Mac → Prog Q R Word) (test : Book L → Mac → Word → Prog Q R Prop)
  (outputs : Book L → ℕ → σ → Prog Q R (Outputs × σ)) (rows : Book L → ℕ → Role → σ → Prog Q R (Rows L × σ))
  start : Book L → ℕ → Item → σ → Prog Q R ((Piece → L.F) × σ)
  fix : Book L → ℕ → Item → σ → Prog Q R (ModPair × σ)
  spend : Book L → ℕ → Item → σ → Prog Q R ((Vec 5 Fq × (Piece → Word) × (Piece → L.F)) × σ)
  release : Book L → ℕ → Item → σ → Prog Q R ((Piece → L.F × L.F) × σ)

variable (Γ : Setting) (keep : Rule → Prop)
/-- The tests on pool and plan that all parties make. An early plan has new nonces alone, one for each attempt. -/
def Fits (pool : Pool) (plan : Plan) : Prop := pool.form ∈ Γ.forms ∧ pool.signers.Nonempty ∧ plan.fresh ≤ 64 ∧ plan.attempts.length ≤ 64 ∧
  (∀ x ∈ plan.attempts, x.1 = none → x.2.val < plan.fresh) ∧ (pool.form = .early → keep .once → plan.old = [] ∧ plan.attempts.Nodup)
/-- The honest signers `h(S)`. -/
def Setting.honest (S : Finset ℕ) : Finset ℕ := {j ∈ S | j ∉ Γ.bad}
/-- The piece that the corrupt helper lacks. -/
def Setting.hidden (pool : Pool) : Piece := lackedBy (pool.roles.symm Γ.corrupt)
/-- `μ`. -/
def muOf (H : Bytes → Out) (pk : Key) (msg : Bytes) : Bytes := take 64 (H (take 64 (H (PK.of pk.1 pk.2).encode) ++ msg))
namespace Book
variable (B : Book L)
/-- The batch with the name `b`. A name that was not given reads as an empty batch. -/
def batch (b : ℕ) : Batch L := (B.batches.lookup b).getD ⟨⟨⟨.late, 1, ∅⟩, ⟨0, []⟩, 0, 0⟩, default, 0⟩
def Named (b : ℕ) : Prop := (B.batches.lookup b).isSome
def pool (b : ℕ) : Pool := (B.batch b).rq.pool
def plan (b : ℕ) : Plan := (B.batch b).rq.plan
def nonce (α : Item) : Item := (B.plan α.1).nonce α.1 α.2
/-- A name has one request, and a named nonce lies in a batch of the same pool. -/
def name (b : ℕ) (x : Batch L) : Book L :=
  if ¬ B.Named b ∧ ∀ ν ∈ x.rq.plan.old, B.Named ν.1 ∧ B.pool ν.1 = x.rq.pool then { B with batches := B.batches ++ [(b, x)] } else B
/-- Helper `h` is honest and serves this pool: it has `T` or more signers, all on the helper's list. -/
def Serves (h : Party) (pool : Pool) (plan : Plan) : Prop :=
  h ≠ Γ.corrupt ∧ Fits Γ keep pool plan ∧ (keep .threshold → Γ.T ≤ #pool.signers) ∧ pool.signers ⊆ (B.helper h).listed
def setDesk (h : Party) (d : Desk) : Book L := { B with helper := update B.helper h d }
def setMemory (j : ℕ) (m : Memory L) : Book L := { B with signer := update B.signer j m }
/-- A party uses a fresh value. -/
def draw (p : Party ⊕ ℕ) (n : ℕ) : Book L := { B with drawn := update B.drawn p (insert n (B.drawn p)) }
/-- The name under which the mark for attempt `α` is kept: that of its nonce. -/
def markAt (α : Item) : Item := if keep .byMaker then B.nonce α else (α.1, (B.nonce α).2)
/-- Signer `j` marks the nonce spent for `α`. -/
def spendOn (j : ℕ) (α : Item) : Book L := let m := B.signer j
  { B.setMemory j { m with mark := update m.mark (B.markAt keep α) (some α) } with spent := update B.spent (B.nonce α) (update (B.spent (B.nonce α)) j (some α)) }
def setRecord (j : ℕ) (α : Item) (r : Record L) : Book L := B.setMemory j { B.signer j with records := update (B.signer j).records α r }
/-- All honest signers of the batch `b` meet `P`. -/
def All (b : ℕ) (P : ℕ → Prop) : Prop := ∀ j ∈ Γ.honest (B.pool b).signers, P j
/-- A message is *signed* once all honest signers of an attempt have taken it. -/
def Signed (msg : Bytes) : Prop := ∃ α ∈ B.tries, B.All Γ α.1 fun j => B.took α j = some msg
/-- All honest signers took `msg` and fixed their challenge on the seeds `R`. -/
def Agreed (α : Item) (msg : Bytes) (R : Piece → L.F) : Prop := B.All Γ α.1 fun j => B.took α j = some msg ∧ (B.fixed α j).map (·.1) = some R
/-- All honest signers spent the nonce on this attempt. -/
def SpentOn (α : Item) : Prop := B.All Γ α.1 fun j => B.spent (B.nonce α) j = some α
end Book
def Stage.Open (s : Stage) : Prop := s = .started ∨ s = .fixed ∨ s = .spent
/-- The verdict covers the list. -/
def verdictOn (b : ℕ) (e : Fin 2) (j : ℕ) (list : Ix → High) : Mac := .verdict b e j (if keep .covered then list else 0)

section Parties
variable {Q σ : Type} {R : Q → Type} (H : Bytes → Out) (pk : Key) (V : Source L Q R σ)
/-- All these MACs hold. -/
def Source.hold (B : Book L) (l : List (Mac × Word)) : Prog Q R Prop := (fun r => ∀ p ∈ r, p) <$> l.mapM fun x => V.test B x.1 x.2
/-- The honest helpers and signers. -/
def parties : (x : Move L) → Book L × σ → Prog Q R (x.Reply × Book L × σ)
  | .hash z, (B, s) => (fun r => (r.1, B, r.2)) <$> V.hash z s
  | .list h j, (B, s) => let l := insert j (B.helper h).listed
    pure ((), if #{i ∈ l | i ∈ Γ.bad} < Γ.T then B.setDesk h { B.helper h with listed := l } else B, s)
  | .remove h j, (B, s) => pure ((), B.setDesk h { B.helper h with listed := (B.helper h).listed.erase j }, s)
  | .name b x, (B, s) => pure ((), B.name b x, s)
  | .look b, (B, s) => if (Γ.honest (B.pool b).signers).Nonempty then (fun r => (some r.1, B, r.2)) <$> V.outputs B b s else pure (none, B, s)
  -- The dealer keeps nothing.
  | .deal b, (B, s) => if B.Named b ∧ B.Serves Γ keep ((B.pool b).roles 0) (B.pool b) (B.plan b) then
      (fun r => (some r.1, B, r.2)) <$> V.rows B b 0 s else pure (none, B, s)
  | .ready e pool plan n, (B, s) => let h := pool.roles (roleOf e)
    pure (if n ∉ B.drawn (.inl h) ∧ (B.helper h).work = none ∧ B.Serves Γ keep h pool plan then
      (True, (B.setDesk h { B.helper h with waiting := some (pool, plan, n) }).draw (.inl h) n, s) else (False, B, s))
  | .begin e b olds, (B, s) => let rq := (B.batch b).rq; let h := rq.pool.roles (roleOf e); let d := B.helper h
    let tokens := rq.plan.old.map fun ν => (Mac.token h ν (olds ν).1, (olds ν).2)
    let B' := B.setDesk h { d with waiting := none }
    if B.Named b ∧ d.waiting = some (rq.pool, rq.plan, rq.fresh e) ∧ B.Serves Γ keep h rq.pool rq.plan then do
      if ← V.hold B tokens then
        pure (True, { B.setDesk h { d with waiting := none, work := some b } with slip := B.slip ∨ ∃ x ∈ tokens, x.1 ∉ B.given }, s)
      else pure (False, B', s)
    else pure (False, B', s)
  | .deliver e b, (B, s) => let h := (B.pool b).roles (roleOf e); let S := (B.pool b).signers
    if (B.helper h).work = some b then do
      let (out, s) ← V.outputs B b s; let (rows, s) ← V.rows B b (roleOf e) s
      let token (n : Ix) := Mac.token h (b, n) (out.1 n); let verdict (j : ℕ) := verdictOn keep b e j out.2
      let tokens ← each 64 fun n => if n.val < (B.plan b).fresh then V.mac (token n) else pure 0
      let verdicts ← S.toList.mapM fun j => (j, ·) <$> V.mac (verdict j)
      pure (some (rows, out, tokens, fun j => (verdicts.lookup j).getD 0), { B.setDesk h { B.helper h with work := none } with
        given := B.given ∪ token '' {n | n.val < (B.plan b).fresh} ∪ verdict '' S }, s)
    else pure (none, B, s)
  | .abandon h, (B, s) => pure ((), B.setDesk h { B.helper h with waiting := none, work := none }, s)
  | .open j pool plan n, (B, s) => let m := B.signer j
    pure (if n ∉ B.drawn (.inr j) ∧ j ∈ Γ.honest pool.signers ∧ Fits Γ keep pool plan ∧ ∀ ν ∈ plan.old, ν ∈ m.held ∧ m.mark ν = none then
      (True, (B.setMemory j { m with waiting := some (pool, plan, n) }).draw (.inr j) n, s) else (False, B, s))
  -- The verdict of a corrupt evaluator tests nothing.
  | .accept j b list v, (B, s) => let rq := (B.batch b).rq; let m := { B.signer j with waiting := none }
    if B.Named b ∧ (B.signer j).waiting = some (rq.pool, rq.plan, rq.salt j) then do
      if ← V.hold B (([0, 1].filter fun e => rq.pool.roles (roleOf e) ≠ Γ.corrupt).map fun e => (verdictOn keep b e j list, v e)) then
        pure (True, B.setMemory j { m with lists := update m.lists b (some list), held := m.held ∪ {ν | ν.1 = b ∧ ν.2.val < rq.plan.fresh} }, s)
      else pure (False, B.setMemory j m, s)
    else pure (False, B.setMemory j m, s)
  -- Step 1. It closes each open attempt on the nonce. In the early form it marks the nonce.
  | .start j α msg, (B, s) => let m := B.signer j; let ν := B.nonce α
    if m.lists α.1 ≠ none ∧ α.2.val < (B.plan α.1).attempts.length ∧ (m.records α).stage = .unused ∧ ν ∈ m.held ∧ m.mark (B.markAt keep α) = none ∧
        #(insert α B.tries) ≤ Γ.cap then
      let shut (β : Item) : Record L := if B.nonce β = ν ∧ (m.records β).stage.Open then { m.records β with stage := .closed } else m.records β
      let B : Book L := { B.setMemory j { m with records := update shut α { stage := .started, msg } } with
        took := update B.took α (update (B.took α) j (some msg)), tries := insert α B.tries }
      let B : Book L := if (B.pool α.1).form = .early ∧ keep .once then B.spendOn keep j α else B
      (fun r => (some r.1, B, r.2)) <$> V.start B j α s
    else pure (none, B, s)
  -- Step 2.
  | .fix j α told, (B, s) => let m := B.signer j; let r := m.records α
    if r.stage = .started ∨ (r.stage = .fixed ∧ ¬ keep .fixedOnce) then do
      let (η₀, s) ← V.hash (.eta α 0 (told 0)) s; let (η₁, s) ← V.hash (.eta α 1 (told 1)) s; let (η₂, s) ← V.hash (.eta α 2 (told 2)) s
      let w1 := (m.lists α.1).getD 0 α.2 - (η₀ + η₁ + η₂ : High); let c := cOf H (muOf H pk r.msg) w1
      let B := { B.setRecord j α { r with stage := .fixed, told, w1, c } with fixed := update B.fixed α (update (B.fixed α) j (some (told, c))) }
      (fun r => (some r.1, B, r.2)) <$> V.fix B j α s
    else pure (none, B, s)
  -- Step 3.
  | .spend j α, (B, s) => let m := B.signer j; let r := m.records α
    if (B.pool α.1).form ≠ .early ∧ (r.stage = .fixed ∨ (r.stage = .closed ∧ B.fixed α j ≠ none ∧ ¬ keep .closed)) ∧ B.nonce α ∈ m.held ∧
        (keep .ownMark → m.mark (B.markAt keep α) = none) then
      let B := B.setRecord j α { r with stage := .spent }
      let B := if keep .marked then B.spendOn keep j α else B
      (fun r => (some r.1, B, r.2)) <$> V.spend B j α s
    else pure (none, B, s)
  -- Step 4. It closes the attempt in all cases.
  | .release j α v, (B, s) => let r := (B.signer j).records α; let B := B.setRecord j α { r with stage := .closed }
    if r.stage = .spent ∨ (r.stage = .fixed ∧ ((B.pool α.1).form = .early ∨ ¬ keep .ordered)) then
      if Passes pk.2 r.c (r.w1, v.2, v.1) then do
        let (δ, s) ← V.hash (.view α r.msg r.told v) s
        let B := { B with answered := update B.answered α (update (B.answered α) j (some (v, δ))) }
        (fun r => (some (some r.1), B, r.2)) <$> V.release B j α s
      else pure (some none, B, s)
    else pure (none, B, s)
  | .close j α, (B, s) => pure ((), B.setRecord j α { (B.signer j).records α with stage := .closed }, s)
  | .drop j ν, (B, s) => pure ((), B.setMemory j { B.signer j with held := (B.signer j).held \ {ν} }, s)
  | .restart j, (B, s) => pure ((), B.setMemory j {}, s)
end Parties

/-! ## The values, read from the random functions -/
section Read
variable {Q : Type} {R : Q → Type} (look : (z : Table L) → Prog Q R z.Val) (B : Book L)
/-- The streams and the values of pair keys in the batch `b`. -/
def seedsOf (b : ℕ) : Prog Q R (Seeds L × (Piece → Short)) := do
  let x := B.batch b; let S := x.rq.pool.signers; let J := Γ.hidden x.rq.pool
  let y : (S → Streams L) × Short ← look (.hidden b S)
  pure (fun K j => if h : K = J ∧ j ∈ S ∧ j ∉ Γ.bad then y.1 ⟨j, h.2.1⟩ else x.streams K j, update x.short J y.2)
/-- A value for each piece in `I`, and zero for the others. -/
def onPieces {M : Type} [Zero M] (I : Finset Piece) (f : Piece → Prog Q R M) : Prog Q R (Piece → M) := each 3 fun K => if K ∈ I then f K else pure 0
/-- The pieces in `I` of a nonce. -/
def pointsOf (I : Finset Piece) (ν : Item) : Prog Q R (Piece → NoncePiece) := do
  let (σ, _) ← seedsOf Γ look B ν.1; let S := (B.pool ν.1).signers
  onPieces I fun K => point (σ.total S K (·.xi ν.2)) <$> look (.hash (.digit ν K (σ.total S K (·.ru ν.2))))
/-- `∑ V_{j,K}` over the pieces in `I`, from the subkeys of signer `j`. -/
def padShare (I : Finset Piece) (σ : Seeds L) (α : Item) (j : ℕ) : Prog Q R (Vec 6 Fq) :=
  (∑ K, · K) <$> onPieces I fun K => look (.hash (.sub α K j ((σ K j).sub α.2)))
/-- The pieces in `I` of an attempt, with the rounding that `g` gives. -/
def partsOf (I : Finset Piece) (g : (Piece → NoncePiece) → Top) (α : Item) : Prog Q R Parts := do
  let (σ, short) ← seedsOf Γ look B α.1; let S := (B.pool α.1).signers; let t := α.2
  let X ← pointsOf Γ look B I (B.nonce α)
  let m ← onPieces I fun K => look (.hash (.mask α K (σ.total S K (·.rm t))))
  let eta ← onPieces I fun K => look (.hash (.eta α K (σ.total S K (·.reta t))))
  let pad ← onPieces I fun K => match (B.pool α.1).form with
    | .late => List.sum <$> S.toList.mapM (padShare look {K} σ α)
    | .bare => pure (σ.total S K (·.low t))
    | .seeds => look (.hash (.pad α K (σ.total S K (·.rv t))))
    | .early => look (.hash (.pad α K (σ.total S K (·.reta t))))
  pure ⟨X, g X, fun K => (m K, short K t), eta, pad⟩
/-- A value for each number below `n`. -/
def below {M : Type} (n : ℕ) (zero : M) (f : Ix → Prog Q R M) : Prog Q R (Ix → M) := each 64 fun t => if t.val < n then f t else pure zero
end Read

/-! ## The game -/
section Game
variable (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (piece : Party → Vec 5 Fq)
/-- Code that calls the random functions alone. -/
abbrev Code (L : Lock) := Prog (Table L) Table.Val
def ask (z : Table L) : Code L z.Val := call z
/-- An attempt *opens truly* once all honest signers took one message, fixed on the true seeds and spent the nonce on it. It then *gives* its signature, if its true values
pass the test. -/
def gives (B : Book L) (α : Item) (msg : Bytes) (log : Log) : Code L Log := do
  let (σ, _) ← seedsOf Γ ask B α.1
  if B.Agreed Γ α msg (fun K => σ.total (B.pool α.1).signers K (·.reta α.2)) ∧ B.SpentOn Γ α then do
    let v ← partsOf Γ ask B univ gOf α
    let r ← settle (fun x => pure (H x)) a.2 s 0 v.X v.P (muOf H (a, image a.2 s) msg)
    pure ((r.2.map fun x => (msg, some x)).toList ++ log)
  else pure log
/-- The true values, under the key `s` with the pieces `piece` of `s₁`, listed by the helper that lacks them. The state is the log of given signatures. -/
def real : Source L (Table L) Table.Val Log where
  hash z log := (·, log) <$> ask (.hash z)
  mac z := ask (.mac z)
  test _ z v := (v = ·) <$> ask (.mac z)
  outputs B b log := do
    let g ← below (B.plan b).fresh 0 fun n => gOf <$> pointsOf Γ ask B univ (b, n)
    pure ((g, ← below (B.plan b).attempts.length 0 fun t => (·.masked a.2) <$> partsOf Γ ask B univ gOf (b, t)), log)
  rows B b r log := do
    let (σ, _) ← seedsOf Γ ask B b; let v ← below (B.plan b).attempts.length {} fun t => partsOf Γ ask B univ gOf (b, t)
    pure (rowsOf (a, image a.2 s) (B.batch b).rq σ (fun K => piece ((B.pool b).roles (Protocol.lacking K))) v r, log)
  start B j α log := (fun σ => (fun K => (σ.1 K j).reta α.2, log)) <$> seedsOf Γ ask B α.1
  fix B j α log := do
    let (σ, _) ← seedsOf Γ ask B α.1; let ν := B.nonce α; let (σ', _) ← seedsOf Γ ask B ν.1; let r := (B.signer j).records α
    let ψ := response σ j σ' ν.2 r.c
    match (B.pool α.1).form with
    | .late => pure ((0, 2 • a.2.app ψ + (← padShare ask univ σ α j)), log)
    | .bare => pure ((0, σ.share j (·.low α.2) + 16 • a.2.app (scale r.c (σ.share j (·.s)))), log)
    | .seeds => pure (0, log)
    | .early => pure ((ψ, 0), ← gives Γ H a s B α r.msg log)
  spend B j α log := do
    let (σ, _) ← seedsOf Γ ask B α.1; let ν := B.nonce α; let (σ', _) ← seedsOf Γ ask B ν.1; let r := (B.signer j).records α
    let form := (B.pool α.1).form
    pure ((response σ j σ' ν.2 r.c, fun K => if form = .late then (σ K j).sub α.2 else 0, fun K => if form = .seeds then (σ K j).rv α.2 else 0),
      ← gives Γ H a s B α r.msg log)
  release B j α log := do
    let (σ, _) ← seedsOf Γ ask B α.1; let ν := B.nonce α; let (σ', _) ← seedsOf Γ ask B ν.1; let r := (B.signer j).records α
    let y := (B.answered α j).getD 0
    pure (fun K => locked σ j σ' α.2 ν.2 K (tagShare σ j α.2 r.c K - toldShare σ j y.1 r.told y.2 K), log)

variable (L) in
/-- A forger in two stages. Having seen `ρ`, `A` and `t`, it names the two pieces of `s₁` that the corrupt helper holds. Both stages may call `G`. -/
structure Forger where (σ : Type) (first : Key → Prog (Hash L) Hash.Val ((Party → Vec 5 Fq) × σ)) (rest : σ → Prog (Move L) Move.Reply (Bytes × Sig))
/-- A run under the key `s`, with its last book and log. -/
def run {α τ : Type} (first : Key → Prog (Hash L) Hash.Val ((Party → Vec 5 Fq) × τ)) (rest : τ → Prog (Move L) Move.Reply α) : Code L (α × Book L × Log) := do
  let pk := (a, image a.2 s)
  let (named, x) ← (first pk).via fun z => ask (.hash z)
  let piece := update named Γ.corrupt (modq s.1 - ∑ p ∈ univ.erase Γ.corrupt, named p)
  (rest x).serve (parties Γ keep H pk (real Γ H a s piece)) ({}, [])
/-- The chance of a win, for fixed functions in place of the hash and of ExpandA. A win is a signature that the stock verifier accepts, on a message that is not signed
(ordinary), or a pair that no attempt gave (strong). -/
def wins (expandA : Rho → Mat) (strong : Bool) (A : Forger L) : ℝ := (Env.random Table.law).Pr do
  let rho ← sample (unif Rho); let a := (rho, expandA rho); let s ← sample Stock.key
  let ((m, σ), B, log) ← run Γ keep H a s A.first A.rest
  pure ((← accepts (fun x => pure (H x)) 55 (.of a (image a.2 s)) m σ) ∧ (if strong then (m, some σ) ∉ log else ¬ B.Signed Γ m) ∨ B.slip)
end Game

end StagedHelpers
