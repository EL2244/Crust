import Refine.Nunatak.Statement.Whole
import Refine.Nunatak.Statement.Dealer
import Refine.Nunatak.Proof.Game.State
/-! # The game on the code with real batches against the byte game -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Call Plan Request Sid B32 PairKey hiddenKey RState RandState Seed Part toCap verifierPiece)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Honest Sim Listed Alive)

abbrev ERun := Nunatak.Engine.Run gfField etaMac
abbrev Z := RState gfField etaMac
/-- The state of the byte game's parties. -/
abbrev U := (Z × RandState gfField etaMac) × Prop
/-- What stays through a run: the outside calls, the tables, the corruption, the key and the pair keys. -/
structure Scene where
  (C : Outside) (T : Tables) (c : Corruption) (K : Keys) (k keys : Party → PairKey) (h : Coded)
namespace Scene
variable (Y : Scene)
def key (p : Party) : PairKey := if hiddenKey Y.c p then Y.k p else Y.keys p
def Fair : Prop := (∀ p, Y.K.pair p = b32Bytes (Y.key p)) ∧
  Y.K.a.2 = Fips204.toMat (Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used (.ofFn Y.K.a.1))
def tr : Bytes := trOf Y.K.a (image Y.K.a.2 Y.K.s)
/-- The seeds of piece J under these roles, at all names. -/
def seed (ρ : Roles) (J : Piece) : Sid → Seed gfField etaMac := fun s => (Y.C.Fw (Y.key (ρ (lacking J))) s).1
def inputs (r : ERun) (rq : Request) (sid : Sid) : In :=
  ⟨Y.K.a.2, rq, sid, r.me, Y.seed rq.plan.roles (pieceOf r.me), Y.seed rq.plan.roles 2, r.gOld⟩
def setup (rq : Request) (me : Signer) : Setup :=
  let common := b32Bytes (Y.key (rq.plan.roles 0))
  ⟨Y.tr, b32Bytes (Y.key (rq.plan.roles (lacking (pieceOf me)))), common, Y.C.mac Y.tr Y.T rq.plan,
    fun s x => b64Bytes (Y.T.2 (.name (toB64 s) x)), Y.C.pad common, Y.T.1⟩
/-- The outside calls of the game, in the terms of Statement.Total. -/
def calling : Calling := ⟨Y.C.sign, fun r => Y.C.batch Y.tr Y.T ((the (IsPlan r)).getD noPlan) []⟩
/-- The byte game's parties on the tables. -/
abbrev host := parties Y.C Y.c Y.K Y.h (Q := world.Q) (R := world.R)
  (fun | .inl y => call y | .inr z => pure (Y.T.1 z)) (fun y => pure (Y.T.2 y)) Y.k Y.keys
/-- A move against the byte game. -/
abbrev above (m : Move) (B : Books) (u : U) : world.Prog ((m.Reply × Books) × U) :=
  (relay Y.c Y.C.O.mac (Y.K.a, image Y.K.a.2 Y.K.s) m B).serve Y.host u
end Scene
/-- A MAC of signing was forged, or the byte game noted a slip or a forged body. -/
def Lost (B : Books) (u : U) : Prop := B.notes.forged = true ∨ Nunatak.Engine.Bad u.1.1 ∨ u.2

variable (Y : Scene)
/-- The model's records of the batch named sid hold the values of the seeds. -/
structure Seeds (M : Names) (link : Bytes → Bytes) (st : MState) (rq : Request) (sid : Sid) : Prop where
  plan : ∃ y ∈ M.plans[M.batch (b64Bytes sid)]?, y.1 = rq.plan.roles ∧ IsPlan y.2 rq.plan
  link : link (b64Bytes sid) = b32Bytes (Y.seed rq.plan.roles 2 sid).onlineMac
  batch : ∃ B ∈ st.batches[M.batch (b64Bytes sid)]?, ∀ i, B.key i = (Y.seed rq.plan.roles (verifierPiece i) sid).batchKey
  nonces : ∀ j < rq.plan.fresh, ∃ n ∈ st.nonces[M.nonce (b64Bytes sid, j)]?,
    ∀ J, n.X J = (Y.seed rq.plan.roles J sid).nonce (toCap j)
  attempts : ∀ t < rq.plan.attempts.length, ∃ r ∈ st.attempts[M.attempt (b64Bytes sid, t)]?,
    (∀ J, r.P J = (Y.seed rq.plan.roles J sid).attempt (toCap t)) ∧
    ∀ i, r.eta i = (Y.seed rq.plan.roles (pieceOf i) sid).eta (toCap t) ∧
      r.key i = (Y.seed rq.plan.roles (verifierPiece i) sid).attemptKey (toCap t)
/-- The records hold what the run r computed and took. -/
structure Agrees (M : Names) (st : MState) (r : ERun) (rq : Request) (sid : Sid) : Prop where
  ended : r.st.mine.filterMap (·.fin) ≠ []
  tags : ∃ P ∈ r.st.part, ∃ τ ∈ Part.tags gfField etaMac P, (∀ B ∈ st.batches[M.batch (b64Bytes sid)]?, B.keyTag r.me = τ.1) ∧
    ∀ t < rq.plan.attempts.length, ∀ a ∈ st.attempts[M.attempt (b64Bytes sid, t)]?, a.tag r.me = τ.2 (toCap t)
  rounding : ∀ j < rq.plan.fresh, ∀ n ∈ st.nonces[M.nonce (b64Bytes sid, j)]?, n.g = (Y.inputs r rq sid).gFresh r.st (toCap j)
  masked : ∀ t < rq.plan.attempts.length, ∀ a ∈ st.attempts[M.attempt (b64Bytes sid, t)]?,
    a.maskedW1 = (Y.inputs r rq sid).w1Hat r.st (toCap t)
/-- What the engine's state and the names say of the records. It reads no mark. -/
structure Ground (z : Z) (M : Names) (link : Bytes → Bytes) (st : MState) : Prop where
  listed : Listed M link st
  settled : M.batches = z.settled.map b64Bytes
  index : ∀ (sid : Sid) (j : ℕ), z.indexOf (sid, j) =
    if (b64Bytes sid, j) ∈ M.nonces.map (·.1) then some (M.nonce (b64Bytes sid, j)) else none
  seeds : ∀ sid ∈ z.settled, ∃ rq, (rq, sid) ∈ z.names ∧ Seeds Y M link st rq sid
  agrees : ∀ r ∈ z.runs, ∀ rq ∈ r.request, ∀ sid ∈ r.sid, sid ∈ z.settled → r.st.part.isSome → Agrees Y M st r rq sid
  kept : ∀ y ∈ z.kept, y.2.1 ∈ z.settled ∧ ∃ n ∈ st.nonces[M.nonce (b64Bytes y.2.1, y.2.2.1)]?, n.roles = y.2.2.2.1 ∧ n.g = y.2.2.2.2
  old : ∀ r ∈ z.runs, ∀ i, ∀ o ∈ r.plan.old[i]?, o.1 ∈ z.settled ∧ ∃ n ∈ st.nonces[M.nonce (b64Bytes o.1, o.2.val)]?,
    n.roles = r.plan.roles ∧ n.g = r.gOld (r.plan.fresh + i)
/-- Party p has delivered the batch named sid. -/
def Done (z : Z) (p : Party) (sid : Sid) : Prop := ∃ r ∈ z.runs, r.party = p ∧ r.sid = some sid ∧ r.done = true
/-- The count of openings of a plan. -/
def totalOf (p : Plan) : ℕ := (if 0 < p.fresh then 16 else 0) + 15
/-- A run holds at most all halves, and all of them once it has sent its end. -/
def Full (r : ERun) : Prop := mineN r.st ≤ totalOf r.plan ∧ theirsN r.st ≤ totalOf r.plan ∧
  (Ended r.st.mine → mineN r.st = totalOf r.plan ∧ theirsN r.st = totalOf r.plan)
/-- What the engine keeps of its own runs while no slip comes. -/
structure Runs (z : Z) : Prop where
  honest : ∀ r ∈ z.runs, r.party = r.plan.roles (roleOf r.me) ∧ Honest Y.c r.party ∧ r.plan.Ok
  own : (z.runs.map (·.own)).Nodup
  named : ∀ r ∈ z.runs, ∀ sid ∈ r.sid, ∃ rq ∈ r.request, (rq, sid) ∈ z.names
  names : (∀ x ∈ z.names, x.2 = Y.T.1 (.sid x.1)) ∧ ∀ x ∈ z.names, ∀ y ∈ z.names, x.2 = y.2 → x.1 = y.1
  /-- What an honest signer took from an honest one, the other sent. -/
  faithful : ∀ r ∈ z.runs, ∀ sid ∈ r.sid, ¬ Y.c.At r.plan.roles (roleOf (1 - r.me)) → r.st.theirs ≠ [] →
    ∃ r' ∈ z.runs, r'.sid = some sid ∧ r'.me = 1 - r.me ∧ r'.st.part.isSome ∧ r.st.theirs <+: r'.st.mine
  done : ∀ r ∈ z.runs, r.done = true → r.st.delivered ∧ ∃ sid ∈ r.sid, sid ∈ z.settled
  /-- Each honest signer of a batch that joined signing has a run with its part. -/
  served : ∀ x ∈ z.names, x.2 ∈ z.settled → ∀ i, ¬ Y.c.At x.1.plan.roles (roleOf i) →
    ∃ r ∈ z.runs, r.me = i ∧ r.sid = some x.2 ∧ r.st.part.isSome
  parts : ∀ r ∈ z.runs, ∀ P ∈ r.st.part, (Part.tags gfField etaMac P).isSome
  /-- What a party kept, named as old or dropped comes from a batch that it delivered. -/
  delivered : (∀ y ∈ z.kept, Done z y.1 y.2.1) ∧ (∀ r ∈ z.runs, ∀ o ∈ r.plan.old, Done z r.party o.1) ∧
    ∀ y ∈ z.dropped, Done z y.1 y.2.1
  parted : ∀ r ∈ z.runs, r.st.mine ≠ [] → r.st.part.isSome
/-- A run that has not taken its part. -/
def Waits (r : ERun) : Prop := r.st = ⟨none, [], [], false⟩ ∧ r.done = false ∧ r.gs = none
/-- The batch in work of the party x, its stage in the books and its run. -/
def AtStage (p : Party) (x : nunatak.party.Party) (z : Z) : Option nunatak.party.Preparing → Option Batch.Stage → Prop
  | none, none => True
  | some (.Begun plan n), some (.begun run plan' m n₁) => plan = plan' ∧ IsPlan plan m ∧ bytes n.val = b32Bytes n₁ ∧
      ∃ r ∈ z.runs[run]?, r.party = p ∧ r.me = 0 ∧ r.plan = m ∧ r.own = n₁ ∧ r.other = none ∧ r.sid = none ∧ Waits r
  | some (.Asked plan y), some (.asked run plan' rq) => plan = plan' ∧ IsPlan plan rq.plan ∧ bytes y.val = requestBytes Y.tr rq ∧
      ∃ r ∈ z.runs[run]?, r.party = p ∧ r.me = 0 ∧ r.request = some rq ∧ r.sid = some (Y.T.1 (.sid rq)) ∧ Waits r
  | some (.Joined plan n₁ n₂), some (.joined run plan' rq) => plan = plan' ∧ IsPlan plan rq.plan ∧
      bytes n₁.val = b32Bytes rq.n₁ ∧ bytes n₂.val = b32Bytes rq.n₂ ∧
      ∃ r ∈ z.runs[run]?, r.party = p ∧ r.me = 1 ∧ r.request = some rq ∧ r.sid = some (Y.T.1 (.sid rq)) ∧ Waits r
  | some (.Running plan e), some (.running run plan' rq sid) => plan = plan' ∧ IsPlan plan rq.plan ∧ e.plan = plan ∧
      ∃ r ∈ z.runs[run]?, r.party = p ∧ r.request = some rq ∧ r.sid = some sid ∧ r.done = false ∧ ¬ r.st.delivered ∧
        ∃ P, SignerAt (Y.setup rq r.me) (Y.inputs r rq sid) P r.st e ∧ HoldsTags (Y.inputs r rq sid) P (bytes e.tags.val) ∧
          r.gs = some (val Y.T.1 ((Y.inputs r rq sid).digests P)) ∧ r.st.mine ≠ []
  | _, _ => False
/-- The party against the books and the engine's state. -/
structure Placed (p : Party) (x : nunatak.party.Party) (B : Books) (z : Z) : Prop where
  stage : AtStage Y p x z x.preparing (B.stage p)
  seen : x.seen.val.map (bytes ·.val) = (B.seen p).map b64Bytes
  /-- A run that took its part has a name that its party has seen, and the party keeps a batch when its run is delivered. -/
  runs : ∀ r ∈ z.runs, r.party = p → ∀ sid ∈ r.sid, (r.st.mine ≠ [] → sid ∈ B.seen p) ∧
    ((b64Bytes sid, p) ∈ B.notes.kept ↔ ∃ r' ∈ z.runs, r'.party = p ∧ r'.sid = some sid ∧ r'.done = true)
  kept : ∀ y ∈ B.notes.kept, y.2 = p → ∃ sid ∈ B.seen p, y.1 = b64Bytes sid ∧ Done z p sid
  takes : ∀ m ∈ (B.notes.party p).nonces, m.spent = false → ∃ sid ρ g, m.id.1 = b64Bytes sid ∧ IsRoles m.roles ρ ∧
    (p, sid, m.id.2, ρ, g) ∈ z.kept ∧ (p, sid, m.id.2) ∉ z.dropped
/-- **The two runs, while nothing is lost**, after n calls of the parties. -/
structure Joint (n : ℕ) (s : Code.State) (B : Books) (u : U) : Prop where
  signing : Code.Inv Y.C.O Y.c Y.K (Ground Y u.1.1 s.names s.link) s B.notes u.1.2.proto
  runs : Runs Y u.1.1 ∧ B.runs = u.1.1.runs.length
  placed : ∀ p, Honest Y.c p → match s.party p with
    | some x => Placed Y p x B u.1.1
    | none => B.stage p = none
  full : ∀ r ∈ u.1.1.runs, Full r
  count : s.names.batches.length ≤ n ∧ ∀ p, (B.seen p).length ≤ n
  reached : ∀ p, ∀ x ∈ s.party p, Reached Y.calling x
/-- The first states of the two runs. -/
def Scene.first : Code.State :=
  let made (p : Party) := Code.value (@Code.party Y.C.sign Y.K p)
  ⟨fun p => (made p).join, fun _ => [], fun _ => [], ⟨[], [], [], []⟩, ⟨[], [], [], []⟩, fun _ => [], [], [], [],
    decide (∃ p, made p = none)⟩
def firstU : U := ((.init gfField etaMac, .init), False)
/-- A move on the code and the same move against the byte game give the same reply and keep Joint, or something is lost. -/
def Matched (m : Move) : Prop := ∀ n s B u, n < 2 ^ 20 - 1 ∨ m.calls = false → Joint Y n s B u →
  Sim (fun r r' => r.1 = r'.1.1 ∧ Joint Y (n + m.calls.toNat) r.2 r'.1.2 r'.2) (fun r' => Lost r'.1.2 r'.2)
    (host Y.C Y.T Y.c Y.K m s) (Y.above m B u)
/-- The claims on the parts that the proofs of the moves call. -/
structure Parts : Prop where
  (parties : Parties) (dealt : Engine.Dealt) (signs : Exchange.Signs) (stays : Exchange.Stays) (begun : Begun) (wired : Wired) (totals : Totals)

end Refine.Nunatak.Whole
