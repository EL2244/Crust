import SeedEngine.Specified.Proof.RealBase
/-! Plain calls with a look at the stage of a run, and the steps from the call for time to the layer, as claims. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {α σ : Type}

variable (G) in
/-- Plain calls, and looks at the stage of a run. -/
abbrev LookCall := G.Call ⊕ G.H × ℕ
variable (G) in
/-- The answers. -/
abbrev LookAns : LookCall G → Type := Two (Call.Ans G) fun _ => Option (Stage G)
variable (G) in
/-- Environments that make these calls. -/
abbrev Looker := Prog (LookCall G) (LookAns G)

/-- Code over the hash, where a look reads the state. -/
def looking (e : (c : G.Call) → σ → Prog G.Hash (Hash.Ans G) (Call.Ans G c × σ)) (st : Staging G σ) :
    (c : LookCall G) → σ → Prog G.Hash (Hash.Ans G) (LookAns G c × σ)
  | .inl c, s => e c s
  | .inr (i, n), s => pure (st s i n, s)

/-- Its world. -/
def lookLaw (e : (c : G.Call) → σ → Prog G.Hash (Hash.Ans G) (Call.Ans G c × σ)) (st : Staging G σ) (s₀ : σ) (B : Looker G α) : PMF α :=
  G.oracle.law (Prod.fst <$> B.serve (looking e st) s₀)

/-- Looks are answered from public values. -/
def watching (X : G.Profile) : (c : LookCall G) → Watch G → Prog G.Call (Call.Ans G) (LookAns G c × Watch G)
  | .inl c, w => watch X c w
  | .inr (i, n), w => pure ((w.runs i n).map (·.stage), w)

/-- The environment behind this layer. -/
def watched (X : G.Profile) (B : Looker G α) : Prog G.Call (Call.Ans G) α := Prod.fst <$> B.serve (watching X) ⟨0, fun _ _ => none⟩

variable (C : Finset G.Sets)

/-- The streams that reads give in the plain world. -/
def lowRaws (g : S.long.Streams) (o : Option S.long.Named) (u : G.Use) : S.long.Raw u :=
  o.elim (Classical.arbitrary (S.long.Raw u)) fun n => if u.key ∈ hiddenKeys C then g (.inl u) else n.at (Classical.arbitrary _) (.inl u)

/-- Named streams become tables of values, and the call for time becomes a look. -/
def clockDress (g : S.long.Streams) : (c : ClockCall S) → Option S.long.Named → Looker G (ClockAns S c × Option S.long.Named)
  | .inl (.fix n), o => (·, some (o.getD n)) <$>
      (dress C (Classical.arbitrary _) g (.fix n)).via fun c => call (R := LookAns G) (.inl c)
  | .inl c, o => (·, o) <$> (dress C (Classical.arbitrary _) g c).via fun c => call (R := LookAns G) (.inl c)
  | .inr (i, n, u), o => call (R := LookAns G) (.inr (i, n)) >>= fun t => (·, o) <$> clocked S t i u (pure (lowRaws C g o u))

/-- The environment behind this map. -/
def clockDressed (g : S.long.Streams) (B : ClockHolder S α) : Looker G α := Prod.fst <$> B.serve (clockDress C g) none

/-- The first states of simulator and functionality, with the streams `t` of the hidden seed. -/
def idealFirst (t : G.Dg → G.Stream) : G.Sim × G.Func :=
  (⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩,
    ⟨t, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none, fun _ => none,
      fun _ => none, fun _ _ => False, fun _ _ _ => none⟩)

/-- The stages in the simulator. -/
def idealStage : Staging G (G.Sim × G.Func) := fun s => simStage s.1

/-- A class of calls that name streams. -/
def clockMark (o : KCall S.long → Bool) : ClockCall S → Bool := Sum.elim o fun _ => false

/-- The calls that may read a stream under a label of the engine. -/
def clockReads : ClockCall S → Bool := Sum.elim (KCall.mark Call.reads) fun _ => true

/-- The counts that the step from streams to values needs. -/
structure ClockKeeps (B : ClockHolder S α) (N : Counts) (m : ℕ) : Prop where
  hashes : B.Calls (clockMark (KCall.mark fun | .hash _ => true | _ => false)) N.hashes
  steps : B.Calls (clockMark (KCall.mark fun | .start .. | .join .. | .reply .. => true | _ => false)) N.steps
  reads : B.Calls clockReads m

/-- The stages of honest parties follow from public values. -/
def WatchReal : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (t : G.Table) (α : Type) (B : Looker G α),
  lookLaw (engine X) realStage (.first t) B = G.oracle.law (Prod.fst <$> (watched X B).serve (engine X) (.first t))

/-- So do the stages in the simulator. -/
def WatchIdeal : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) (t : G.Dg → G.Stream) (α : Type)
  (B : Looker G α), lookLaw (joint X M) idealStage (idealFirst t) B =
    G.oracle.law (Prod.fst <$> (watched X B).serve (joint X M) (idealFirst t))

/-- From streams to values, with time. -/
def ClockValues : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (X : G.Profile), X.Shaped →
  ∀ (δ : ℝ) (apart : ℕ), S.long.Reads X δ apart → S.Timed X δ apart → ∀ (C : Finset G.Sets), G.plus ∈ C →
  ∀ (α : Type) (B : ClockHolder S α) (N : Counts) (m : ℕ), ClockKeeps B N m →
    statDist (hopsPlain C (realCode S X) realMark realStage (.first (Classical.arbitrary _)) B)
      ((unif S.long.Streams).bind fun g => (unif G.Table).bind fun t => lookLaw (engine X) realStage (.first t) (clockDressed C g B)) ≤
      G.readCost N m δ apart

/-- The layer in its three parts. -/
def ClockLayer : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (X : G.Profile) (I : Intake G) (C : Finset G.Sets)
  (F : S.short.Fn) (ω : Lots Y) (g : S.long.Streams) (α : Type) (A : S.Holder α),
    layered X I C F ω g A = watched X (clockDressed C g (hopsLayered X I C F ω A))

/-- The environment behind the first part keeps to the counts. -/
def ClockCounts : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (X : G.Profile) (I : Intake G) (C : Finset G.Sets)
  (F : S.short.Fn) (ω : Lots Y) (α : Type) (A : S.Holder α) (N : Counts) (p m : ℕ), Keeps A N p m →
    ClockKeeps (hopsLayered X I C F ω A) { N with hashes := N.hashes + p } m

end SeedEngine.Specified.Proof
