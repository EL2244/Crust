import Refine.Nunatak.Proof.Game.Call
/-! # The state of the game on the code against the notes and the model's state -/
noncomputable section
namespace Refine.Nunatak.Code
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function
open nunatak (Abort)

/-- The records hold the same values, whatever their marks. -/
structure Alike (s st : MState) : Prop where
  batches : st.batches = s.batches
  nonces : List.Forall₂ SameN s.nonces st.nonces
  attempts : List.Forall₂ SameR s.attempts st.attempts
/-- The records agree on what Given reads. -/
structure Near (s st : MState) : Prop where
  nonces : List.Forall₂ (fun k k' => k'.roles = k.roles ∧ k'.X = k.X) s.nonces st.nonces
  attempts : List.Forall₂ (fun r r' => r'.nonce = r.nonce ∧ r'.P = r.P) s.attempts st.attempts
/-- G reads no mark of the model's state. -/
def Firm (G : MState → Prop) : Prop := ∀ st st', G st → Alike st st' → G st'
/-- ExpandA ends within its bound, so that the parties exist. -/
def Alive (K : Keys) : Prop := (Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (.ofFn K.a.1)).isSome
/-- The key of a run of the game. -/
def Fair (K : Keys) : Prop := PairKeys K.pair ∧ K.a.2 = Fips204.toMat (Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used (.ofFn K.a.1))
/-- The names, plans and links of the batches that have run. -/
structure Listed (M : Names) (link : Bytes → Bytes) (st : MState) : Prop where
  names : M.batches.Nodup ∧ (M.nonces.map (·.1)).Nodup ∧ M.attempts.Nodup ∧ M.batches.length = st.batches.length ∧
    M.nonces.map (·.2) = st.nonces.map (·.roles) ∧ M.attempts.length = st.attempts.length
  count : M.plans.length = M.batches.length ∧ M.batches.length ≤ 2 ^ 20
  batch : ∀ sid ∈ M.batches, sid.length = 64 ∧ (link sid).length = 32 ∧ ∃ roles plan B, M.plans[M.batch sid]? = some (roles, plan) ∧
    st.batches[M.batch sid]? = some B ∧ B.roles = roles ∧ nunatak.engine.Plan.valid plan = ok true ∧ IsRoles plan.roles roles ∧
    (∀ j < plan.fresh.val, ((sid, j), roles) ∈ M.nonces) ∧ (∀ o ∈ plan.old.val, (oldName o, roles) ∈ M.nonces) ∧
    ∀ t : ℕ, ∀ a ∈ plan.attempts.val[t]?, ∃ r ∈ st.attempts[M.attempt (sid, t)]?, r.batch = B ∧
      r.nonce = M.nonce (((List.range plan.fresh.val).map (sid, ·) ++ plan.old.val.map oldName)[a.val]!)
  origin : (∀ y ∈ M.nonces, y.1.1 ∈ M.batches) ∧ ∀ id ∈ M.attempts, id.1 ∈ M.batches ∧ id.2 < 64
  roles : ∀ j, ∀ r ∈ st.find j, r.1.batch.roles = r.2.roles
  found : ∀ r ∈ st.attempts, r.nonce < st.nonces.length
  sizes : M.nonces.length ≤ 64 * M.batches.length ∧ M.attempts.length ≤ 64 * M.batches.length
/-- The approvals of a party against their notes. -/
def Approved (K : Keys) (p : Party) (l : List nunatak.party.Approval) (n : List ((Bytes × nunatak.Roles) × Bool)) : Prop :=
  l.map (fun y => ((bytes y.formatted.val, y.roles), y.released)) = n ∧ ∀ y ∈ l, y.formatted.val.length < 2 ^ 30 ∧
    y.formatted.val ≠ [] ∧ bytes y.tr.val = Fips204.real.h (PK.of K.a (image K.a.2 K.s)).encode 64 ∧
    ∀ J : Party, J ≠ p → bytes (y.maker.pair.val[J.val]!).val = K.pair J
section
variable (O : Oracles) (c : Corruption) (K : Keys) (G : MState → Prop)
/-- Party p of the game against the notes and a state of the model that meets G. -/
structure Holds (s : State) (N : Notes) (st : MState) (p : Party) : Prop where
  names : N.names = s.names ∧ N.link = s.link
  kept : N.kept = s.kept
  ground : G st
  near : Near s.records st
  roles : ∀ j, ∀ r ∈ st.find j, r.1.batch.roles = r.2.roles
  approvals : Approved K p (s.approvals p) (N.approvals p)
  party : match s.party p with
    | none => ¬ Alive K ∧ N.party p = ⟨[], [], [], none, 0, none⟩ ∧ ∀ k ∈ st.nonces, ∀ i, k.live i = none
    | some x => Alive K ∧ Tracks O K p x N st
  known : (∀ b ∈ (N.party p).batches, (b.1, p) ∈ s.kept) ∧ ∀ m ∈ (N.party p).nonces, (m.id.1, p) ∈ s.kept
  /-- The party has taken no step in a batch that it has not kept. -/
  pristine : ∀ id : Name, (id.1, p) ∉ s.kept →
    (∀ k ∈ st.nonces[s.names.nonce id]?, ∀ i, k.roles (roleOf i) = p → k.spent i = false ∧ k.live i = none) ∧
    ∀ r ∈ st.attempts[s.names.attempt id]?, ∀ i, r.batch.roles (roleOf i) = p → r.message i = none
/-- The attempts on which a signer spent its nonce, by the game's record. -/
def Spent' (s : State) (j : ℕ) (i : Signer) : Prop :=
  ∃ r ∈ s.records.find j, (s.names.attempts[j]!, r.2.roles (roleOf i)) ∈ s.spent
/-- The two runs, while no MAC is forged. -/
structure Inv (s : State) (N : Notes) (st : MState) : Prop where
  whole : s.broke = false
  holds : ∀ p, Honest c p → Holds O K G s N st p
  corrupt : ∀ p, ¬ Honest c p → N.party p = ⟨[], [], [], none, 0, none⟩ ∧ N.approvals p = [] ∧ s.approvals p = []
  links : Links c K (Spent' s) N st
  took : ∀ j, ∀ r ∈ st.find j, ∀ i m, ¬ c.At r.2.roles (roleOf i) → r.1.message i = some m →
    (s.names.attempts[j]!, r.2.roles (roleOf i), m) ∈ s.took
  signs : ∀ p, ∀ z ∈ (N.party p).session, z.width ≠ 0 → z.msg = s.signs p ∧ z.msg ≠ []
/-- The game on the code alone: each honest party has notes and a state of the model of its own. -/
def Sane (s : State) : Prop := s.broke = false ∧ ∀ p, Honest c p → ∃ N st, Holds O K G s N st p
/-- The calls of the parties are as Statement.Party states them. -/
def Called [nunatak.Ext] : Prop := ∀ p c x N st, Tracks O K p x N st → Calls O K p c x N st
/-- A call of signing and the same call against the model give the same reply and keep Inv, or a forgery is noted. -/
def StepMatched [nunatak.Ext] (m : Step) : Prop := ∀ s N st, Inv O c K G s N st →
  Sim (fun r r' => r.1 = r'.1.1 ∧ Inv O c K G r.2 r'.1.2 r'.2) (·.1.2.forged = true) (pure (steps c m s))
    ((relayStep O.mac c K.a.1 m N).serve (model c K) st)
/-- A call of signing keeps the game sane. -/
def StepSafe [nunatak.Ext] (m : Step) : Prop := ∀ s, Sane O c K G s → Sane O c K G (steps c m s).2
end

/-! ## The game with the ideal preparation -/

variable (mac : Mac) (c : Corruption) (K : Keys)
abbrev State.oracles (s : State) : Oracles := Code.oracles mac K.pair s.names s.link s.records
/-- The model's state holds the game's records, and the names list them. -/
def State.ground (s : State) (st : MState) : Prop := Alike s.records st ∧ Listed s.names s.link st
abbrev Held (s : State) (N : Notes) (st : MState) (p : Party) : Prop := Holds (s.oracles mac K) K s.ground s N st p
abbrev Joint (s : State) (N : Notes) (st : MState) : Prop := Inv (s.oracles mac K) c K s.ground s N st
abbrev Steady (s : State) : Prop := Sane (s.oracles mac K) c K s.ground s
/-- The first state of the game. -/
def start (C : Outside) : State :=
  let made (p : Party) := value (@party (C.X (oracles mac K.pair ⟨[], [], [], []⟩ (fun _ => []) ⟨[], [], [], []⟩)) K p)
  ⟨fun p => (made p).join, fun _ => [], fun _ => [], ⟨[], [], [], []⟩, ⟨[], [], [], []⟩, fun _ => [], [], [], [],
    decide (∃ p, made p = none)⟩
/-- The run of a move against the model's parties. -/
abbrev below (m : Move) (N : Notes) (st : MState) : world.Prog ((m.Reply × Notes) × MState) :=
  (relay mac c K.a.1 m N).serve (model c K) st
/-- A move of the game and the same move against the model give the same reply and keep Joint, or a forgery is noted. -/
def Matched (C : Outside) (m : Move) : Prop := ∀ s N st, Joint mac c K s N st →
  Sim (fun r r' => r.1 = r'.1.1 ∧ Joint mac c K r.2 r'.1.2 r'.2) (·.1.2.forged = true) (host C mac c K m s) (below mac c K m N st)
/-- A move keeps the game sane. -/
def Safe (C : Outside) (m : Move) : Prop := ∀ s, Steady mac c K s → Leaves (fun r => Steady mac c K r.2) (host C mac c K m s)
variable {mac K} {g : State} {N : Notes} {st : MState} {p : Party} {O : Oracles}
theorem Holds.alike (h : Holds O K g.ground g N st p) : Alike g.records st := h.ground.1
theorem Holds.named (h : Holds O K g.ground g N st p) : Listed g.names g.link st := h.ground.2

end Refine.Nunatak.Code
