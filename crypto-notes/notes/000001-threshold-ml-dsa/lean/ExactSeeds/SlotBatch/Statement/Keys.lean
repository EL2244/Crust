import ExactSeeds.SlotBatch.Statement.Claims
import ExactSeeds.SlotBatch.Statement.KeyEngine
/-! # Key generation on slots, and many keys

This is the game of `Joined.Statement.Keys`, whose header describes it with its reduction. Its limits hold here too, but for packing,
and with `2⁻⁸⁶` for `2⁻¹²⁰` under short verdicts. Key generation runs on the programs of
`Statement.KeyProgram`. Each of them gives out the sharings of the key that the set-ups of batches name, and a party that passes stores
its points on these sharings. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined
open Classical Finset Function Common
open SlotRuns (Rg Wire Engine)
open SlotRuns.Engine (Seen front message toward)
open Protocol (Local challenges topsIn)
open SeedEngine.Setting (Call User Hash real user)
open scoped BigOperators

/-! ## The parties on points that they have stored -/

/-- A public pair with the image `t`. The rules on items read no more of a key. -/
def standIn (t : Vec 6 Fq) : Pair := (0, fun k => (t k).val)

namespace Setup
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {Q : Type} {R : Q → Type}
  (lift : (y : J.E.Call ⊕ G.Hash) → Prog Q R (Two (Call.Ans J.E) Engine.Hash.Ans y)) (H : Bytes → Out) (C : Finset G.H)
  (pk : Online.Key) (key : G.H → G.Wires) (read : J.State → G.H → G.Sight → Prog Q R G.Streams)
/-- The party that an ask is for. -/
def Ask.party : J.Ask → Option G.H
  | .fix .. => none
  | .draw i | .start i _ | .join i .. | .round i .. | .verdict i .. | .fail i _ | .approve i _ | .run i _ | .approved i ..
  | .reply i .. | .closeRun i _ | .closeAttempt i _ | .drop i .. | .restart i => some i
/-- What party `i` computes in a run, as in `side`, on its stored points `key i` and the streams that `read` gives for a view. -/
def sideOn (st : J.State) (i : G.H) : G.Side noRule Q R (Local Γ.N) :=
  let w := points (st.party i).books (key i)
  { rules x p := (rules H C pk.1 (standIn pk.2) i (st.party i).mem.reqs x p).via lift
    macs _ _ u p := (fun t => (fun v => if i ∈ u.req.S ∧ v ∈ u.req.O.erase i then t.mac u.g i v else 0, p)) <$> read st i u
    admits _ _ u y p := (fun t => (y = ∑ j ∈ u.req.S.erase i, t.mac u.g j i, p)) <$> read st i u
    passes _ _ u y p := (fun t => (∀ c, u.Tests pk.2 c → y c + toward pk.1.2 pk.2 w t u i i c = 0, p)) <$> read st i u
    sends _ _ u _ p := (fun t => (message pk.1.2 pk.2 w t u i, p)) <$> read st i u }
/-- The parties. Only the three acts of a run read points and streams, and all other asks go to `host`. -/
def hostOn : (x : J.Calls) → J.State → Prog Q R (J.Answers x × J.State) := fun x st =>
  let acts (i : G.H) (y : G.Ask noRule) : Prog Q R (J.Answer × J.State) :=
    let p := st.party i
    (fun y => (.of J y.1, st.put i { p with mind := y.2.2, sights := y.2.1.runs i })) <$>
      front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) (fun z => lift (.inr z)) (fun z => pure (H z)) pk
        (sideOn lift H C pk key read st i) (.inr y) (p.mem, p.mind)
  match x with
  | .inr (.run i r) => (own (st.party i).books r).elim (pure (.refused, st)) fun x =>
    if Admits (st.party i).books x r.plan then acts i (.start i x r.plan) else pure (.refused, st)
  | .inr (.approved i n y) => acts i (.approved i n y)
  | .inr (.reply i n e y) => acts i (.reply i n e y)
  | x => (host H C pk.1 (standIn pk.2) (fun _ _ => Classical.arbitrary _) x st).via lift
/-- `State.Given` on stored points. -/
def State.GivenOn (st : J.State) (m : Bytes) (σ : Sig) : Prop :=
  ∃ i ∉ C, ∃ u ∈ (st.party i).mind.runs, ∃ (c : ℕ → Bytes × Chal) (b : ℕ) (x : G.H → RunReq Γ.N) (l : G.Plan),
    let P := u.req.O \ C
    u.req.msg = m ∧ challenges Γ (LowerBounds.Exact.fixedHash H) pk u.req u.view = pure c ∧
    step Γ u.req (fun b => scale (c b).2 (low pk.2)) u.view = .release b ∧
    (∀ j ∈ P, st.Ran j ((st.party i).mem.naming u.req l) (x j) ∧ Admits (st.party j).books (x j) l) ∧
    σ = assemble pk.1.2 pk.2 (topsIn u.view b) (c b).1 (c b).2 fun k => ∑ n, ∑ j ∈ P, G.ptsQ.weight (G.slotsQ.a n) P j *
      (st.party j).response pk.1.2 (Setup.points (st.party j).books (key j)) (x j) l b (c b).2 k n
variable (J) in
/-- All that runs under one key: the parties, the oracle of runs, the engine with its oracle, and the hidden streams of runs. -/
abbrev World := (J.State × ((z : G.Hash) → Option z.Ans) × (real J.X).σ) × G.Streams
def World.start : PMF J.World := do pure ((State.start J, fun _ => none, ← (real J.X).start), ← unif G.Streams)
def World.answer (x : J.Calls) (w : J.World) : PMF (J.Answers x × J.World) :=
  (under (under (real J.X).answer (keeps G.uniform)) (hostOn call H C pk key fun st i _ => pure (reads C w.2 st i)) x w.1).map
    fun y => (y.1, y.2, w.2)
end Setup

/-! ## Key generation -/

/-- A design of key generation with its public rules, the way to read the order of a program, its holders and slots, a set-up of
batches for each matrix, and the slots in which the holders keep each wire of a key. -/
structure Suite (Γ : Profile) (G : Engine Γ) where
  K : Prep.Key.Design
  X : K.setting.Profile
  π : K.Picker
  holder : G.H ≃ K.base.H
  slot : G.Sl ≃ K.base.σ
  J : Mat → Setup Γ G
  keyed : (c : Rg) → Wire c → G.Sl → Prop

namespace Suite
variable {Γ : Profile} {G : Engine Γ} (S : Suite Γ G)
abbrev E := S.K.setting
/-- The output of key generation that holds a wire of the key. -/
def address : (c : Rg) → Wire c → Option (Fin 2816)
  | .short, .key₁ i | .long, .key₁ i => some ⟨i, by omega⟩
  | .short, .key₂ k | .long, .key₂ k => some ⟨1280 + k, by omega⟩
  | _, _ => none
/-- The design is valid, and it agrees with runs on `f`, `C`, `C⁺`, points and slots. All holders prepare each run and get its result, which holds
the sharings that the set-ups of batches name. -/
structure Fits (expandA : Rho → Mat) (C : Finset G.H) (k : ℕ) : Prop where
  design : S.K.Ok
  matrix : S.K.expandA = expandA
  sets : S.E.f = Γ.f ∧ S.E.corrupt = C.map S.holder.toEmbedding ∧ S.E.plus.1 = G.plus.1.map S.holder.toEmbedding
  points : ∀ j, (S.E.ptsQ S.K.small).x (S.holder j) = S.K.toP (G.ptsP.x j) ∧ (S.E.ptsQ S.K.large).x (S.holder j) = S.K.toQ (G.ptsQ.x j)
  stands : ∀ s, S.E.slotQ S.K.small (S.slot s) = S.K.toP (G.slotsP.a s) ∧ S.E.slotQ S.K.large (S.slot s) = S.K.toQ (G.slotsQ.a s)
  keyed : (∀ A, (S.J A).keyed = S.keyed) ∧ ∀ x z, S.X.parse x = some z → ∀ c w s, S.keyed c w s →
    ∀ o ∈ address c w, z.prog.out (Setup.ring c) (o, S.slot s) ≠ none
  rings : 2 ≤ S.X.width ∧ S.X.used.Nonempty ∧ S.X.rowed ⊆ S.X.used ∧ 1 ≤ k ∧ ∀ c ∈ S.X.used, k ≤ SeedEngine.residues (S.E.ring c).Λ
  programs : ∀ x z, S.X.parse x = some z → #z.fields ≤ S.X.width ∧ S.π.get z.prog ≠ none ∧ z.prog.Shape S.X ∧
    z.prog.Separates ∧ z.prog.targets = univ ∧ z.prog.preparers = univ
/-- The name of a key: the name of its run, its seed and `t`. -/
abbrev Kid := S.E.Dg × Rho × Vec 6 Fq
variable {S}
def Kid.pk (kid : S.Kid) : Online.Key := ((kid.2.1, S.K.expandA kid.2.1), kid.2.2)
/-- The set-up of batches under a key. -/
abbrev Kid.J (kid : S.Kid) : Setup Γ G := S.J (S.K.expandA kid.2.1)
variable (S)
/-- An element for each output of key generation, read as an element for each sharing of the key that the holders keep. -/
def spread (y : (s : Prep.Ring) → S.E.Out s → (S.E.kind s).P) : G.Wires := fun c w t =>
  if S.keyed c w t then (address c w).elim 0 fun o => match c with
    | .short => S.K.toP.symm (y .small (o, S.slot t))
    | .long => S.K.toQ.symm (y .large (o, S.slot t))
    | .two => 0
  else 0
/-- What the adversary asks: the steps of key generation, with a party's runs counted from 0, and calls under a key. -/
inductive Ask
  | fix (table : S.E.Program → S.E.Table)
  | draw (i : G.H)
  | start (i : G.H) (x : S.E.Name)
  | join (i : G.H) (n : ℕ) (y : S.E.Mac)
  | round (i : G.H) (n : ℕ) (e : S.E.Str)
  | verdict (i : G.H) (n : ℕ) (y : S.E.Ver)
  | under (kid : S.Kid) (x : kid.J.Calls)
inductive Answer
  | refused | done | stopped | salt (g : S.E.Dg) | named (rid : S.E.Dg) (macs : S.E.H → S.E.Mac) | batch (m : S.E.Sent)
@[reducible] def Ask.Ans : S.Ask → Type
  | .under kid x => Option (kid.J.Answers x)
  | _ => S.Answer
abbrev Calls := S.E.Hash ⊕ S.Ask
abbrev Answers : S.Calls → Type := Two (Hash.Ans S.E) (Ask.Ans S)
/-- For each party the number of its salts, its runs with the number of the salt, the name and a mark while they are open, and its
points on the keys that it has stored. -/
structure Memory where
  (salts : G.H → ℕ) (runs : G.H → List (ℕ × S.E.Dg × Bool)) (keys : G.H → S.Kid → Option G.Wires)
variable {S}
/-- A call under a key is taken. Calls of the oracles always are. -/
def Memory.Takes (m : S.Memory) (C : Finset G.H) (kid : S.Kid) : kid.J.Calls → Prop
  | .inl _ => True
  | .inr x => x.party.elim (∃ i ∉ C, m.keys i kid ≠ none) (m.keys · kid ≠ none)

section Host
variable {Q τ : Type} {R : Q → Type} (engine : (c : S.E.Call) → Prog Q R (Call.Ans S.E c)) (C : Finset G.H)
  (below : (kid : S.Kid) → (G.H → G.Wires) → (x : kid.J.Calls) → τ → Prog Q R (kid.J.Answers x × τ))
/-- The honest parties in key generation. Calls under a key go to `below`, with the stored points. -/
def host : (x : S.Calls) → S.Memory × τ → Prog Q R (S.Answers x × S.Memory × τ)
  | .inl z, s => (·, s) <$> engine (.hash z)
  | .inr ask, (m, w) =>
    let no : Prog Q R (S.Answer × S.Memory × τ) := pure (.refused, m, w)
    let shut (i : G.H) (n : ℕ) : S.Memory := { m with runs := update m.runs i ((m.runs i).modify n fun y => (y.1, y.2.1, false)) }
    let waiting (i : G.H) (n : ℕ) (k : ℕ → S.E.Dg → Prog Q R (S.Answer × S.Memory × τ)) :=
      match (m.runs i)[n]? with | some (run, rid, true) => k run rid | _ => no
    let sends (i : G.H) (n : ℕ) : S.E.Sent → S.Answer × S.Memory × τ
      | .stop => (.stopped, shut i n, w)
      | y => (.batch y, m, w)
    match ask with
    | .fix table => (fun _ => (.done, m, w)) <$> engine (.fix table)
    | .draw i => (fun
        | some g => (.salt g, { m with salts := update m.salts i (m.salts i + 1) }, w)
        | none => (.refused, m, w)) <$> engine (.draw (S.holder i))
    | .start i x => (fun
        | some (rid, macs) => (.named rid macs, { m with runs := update m.runs i (m.runs i ++ [(m.salts i, rid, true)]) }, w)
        | none => (.refused, m, w)) <$> engine (.start (S.holder i) x ())
    | .join i n y => waiting i n fun run _ => sends i n <$> engine (.join (S.holder i) run y fun _ => ())
    | .round i n e => waiting i n fun run _ => sends i n <$> engine (.reply (S.holder i) run e ())
    | .verdict i n y => waiting i n fun run rid => do
      let _ ← engine (.verdict (S.holder i) run y)
      match ← engine (.result (S.holder i) run) with
      | some o =>
        let e := S.K.decode o.shown
        let points := S.spread fun s x => (o.held s x).elim 0 (·.point)
        pure (.done, { shut i n with keys := update m.keys i (update (m.keys i) (rid, e.rho, e.t.getD 0) (some points)) }, w)
      | none => pure (.stopped, shut i n, w)
    | .under kid x => if m.Takes C kid x then
        (fun y => (some y.1, m, y.2)) <$> below kid (fun i => (m.keys i kid).getD 0) x w else pure (none, m, w)
end Host

/-! ## The game -/

variable (S)
abbrev Caller := Prog S.Calls S.Answers
abbrev Forger := S.Caller (S.Kid × Bytes × Sig)
/-- What runs under each key, from the first call on. -/
abbrev Worlds := (kid : S.Kid) → Option kid.J.World
variable {S} (H : Bytes → Out) (C : Finset G.H)
/-- A call under a key, in a world of its own. -/
def apart {Q : Type} {R : Q → Type} (kid : S.Kid) (key : G.H → G.Wires) (x : kid.J.Calls) (w : S.Worlds) :
    Prog Q R (kid.J.Answers x × S.Worlds) :=
  (fun y => (y.1, update w kid (some y.2))) <$> sample (((w kid).elim Setup.World.start pure).bind (Setup.World.answer H C kid.pk key x))
/-- An honest party has stored the key, at most `cap` attempts went on under it, and the pair is a forgery. -/
def Wins (cap : ℕ) (strong : Bool) (m : S.Memory) (kid : S.Kid) (st : kid.J.State) (msg : Bytes) (σ : Sig) : Prop :=
  (∃ i ∉ C, m.keys i kid ≠ none) ∧ accepts (LowerBounds.Exact.fixedHash H) 55 (.of kid.pk.1 kid.pk.2) msg σ = pure True ∧
  st.attempts C ≤ cap ∧ if strong then ¬ st.GivenOn H C kid.pk (fun i => (m.keys i kid).getD 0) msg σ else ¬ st.Signed C msg
/-- The game, as an environment of the engine for key generation. -/
def play (cap : ℕ) (strong : Bool) (B : S.Forger) : Prog S.E.Call (Call.Ans S.E) Prop := do
  let ((kid, msg, σ), m, w) ← B.serve (host call C (apart H C)) (⟨0, fun _ => [], fun _ _ => none⟩, fun _ => none)
  pure (Wins H C cap strong m kid ((w kid).elim (.start _) (·.1.1)) msg σ)
def game (cap : ℕ) (strong : Bool) (B : S.Forger) : ℝ := (real S.X).Pr (play H C cap strong B)
end Suite
end ExactSeeds.SlotBatch.Joined
