import Refine.GlazeLevers.Statement.LateIs
import Refine.GlazeLasting.Statement.Calls
/-! # The pool of a signer as a value of the text, and the steps up to Score -/
noncomputable section
namespace Refine.GlazeLevers.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws Beside.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open GlazeLasting.Sign (Premises)
open Common (Bytes)
open Glaze (Runs Words64 Small Holds Vec cshake ip text strs latentOf fixedOf ranges)
open GlazeJoined (Setting Key Drawn Bound Scored Tested Digest setting keyOf)

def oneOf (x : sign.Drawn) : Drawn := ⟨x.y.val.map ip, latentOf x.latent, x.radius.val, fixedOf x.fixed⟩
def boundOf (b : sign.Bound) : Bound := ⟨bytes b.digest.val, bytes b.content.val, bytes b.mu.val⟩
/-- The ranges of an attempt. The latent lives until Score. -/
def DrawnOk (l : ℕ) (live : Prop) (x : sign.Drawn) : Prop := (x.y.length = l ∧ ∀ v ∈ x.y.val, Small 45 (ip v)) ∧
  (x.fixed.a.length = 257 ∧ (∀ v ∈ x.fixed.a.val, |v.val| < 2 ^ 31) ∧ x.fixed.j.val < 32 ∧ x.fixed.j2.val < 32) ∧ (live → ranges.latent (latentOf x.latent))
def Phase.Late : Phase → Prop | .proved _ | .weighed .. => True | _ => False

variable (Γ : Setting) (κ : Key) (a : Pool.Ask)
def CommittedIs (live : Prop) (c : sign.Committed) (drawn : List Drawn) (seed : Bytes) : Prop :=
  c.drawn.val.map oneOf = drawn ∧ drawn.length = Γ.per ∧ (∀ x ∈ c.drawn.val, DrawnOk Γ.l live x) ∧ text c.seed.val = seed ∧ seed.length = 32
def ScoredIs (s : sign.Scored) (S : Scored) : Prop := strs s.c_tilde.val = S.cts ∧ s.live.val = S.live ∧ Holds s.scores.val.val S.scores ∧
  S.cts.length = Γ.per ∧ S.live.length = Γ.per ∧ S.scores.length = Γ.per
def BlockIs (b : ℕ) : sign.Block → Phase → Prop
  | .Fresh, .fresh | .Spent, .spent => True
  | .Committed c, .committed d s => CommittedIs Γ True c d s
  | .Bound c x, .bound d s y => CommittedIs Γ True c d s ∧ boundOf x = y
  | .Scored c x z, .scored d s y w => CommittedIs Γ False c d s ∧ boundOf x = y ∧ ScoredIs Γ z w
  | .Proved c, .proved C => CalledIs Γ a.L b c C
  | .Weighed w k, .weighed W C => WeighedIs Γ a.L b w W ∧ Check.CallIs a.set.length k C
  | _, _ => False
def WaitingIs : sign.Waiting → Waiting → Prop
  | .Multiply, .multiply => True
  | .Answer w t, .answer W T => (∃ b, WeighedIs Γ a.L b w W) ∧ Check.TestedIs t T
  | _, _ => False
/-- The pool was started on a key that serves the group. A block leaves its first state only once the toss seed stands, and passes Prove only once
it is ready. But for Multiply, a reply is due until all blocks are ready. -/
structure PoolIs (p : sign.Pool) (P : Pool) : Prop where
  run : Pool.RunIs p.run P.run
  key : κ.Serves Γ ∧ P.run.ask.set = κ.set ∧ P.run.ask.set[P.run.place]? = some κ.id ∧ P.run.ask.L.per = Γ.per ∧ P.run.ask.row = rowOf Γ
  blocks : p.state.length = P.run.ask.L.blocks ∧ P.state.length = P.run.ask.L.blocks
  state : ∀ b (h : b < p.state.val.length), BlockIs Γ P.run.ask b p.state.val[b] P.state[b]!
  called : p.called.val = P.called ∧ P.called.length = P.run.ask.L.groups
  waiting : Option.Rel (WaitingIs Γ P.run.ask) p.waiting P.waiting
  seeded : P.run.toss = none → ∀ x ∈ P.state, x = .fresh
  ready : ∀ b : ℕ, P.state[b]!.Late → P.run.ready[b]! ≠ none
  turn : if P.waiting = some .multiply then P.run.Owes else ¬ P.run.Over → P.run.Due
/-- Both give the same reply or refusal, and the same pool. -/
def Gave (r : core.result.Result (Vec U8) glaze_lasting.error.Abort × sign.Pool) (y : Except glaze_lasting.error.Abort Bytes × Pool) : Prop :=
  outcome text r.1 = y.1 ∧ PoolIs Γ κ r.2 y.2

/-- **The steps up to Score**, and the calls that the later steps share with them, on all requests and messages under 2^32 bytes. -/
class Early.Laws [Ext] : Prop where
  block : ∀ {Γ κ p P} (msg : Slice U8), PoolIs Γ κ p P → sign.steps.Pool.block p msg ⦃ r => outcome (·.val) r = P.block (bytes msg.val) ⦄
  toss : ∀ {Γ κ p P}, PoolIs Γ κ p P → sign.steps.Pool.toss p ⦃ r => outcome (bytes ·.val) r = P.toss ⦄
  wipe : ∀ {Γ κ p P} (b : Usize), PoolIs Γ κ p P → P.run.toss ≠ none → b.val < P.state.length →
    sign.steps.Pool.wipe p b ⦃ r => PoolIs Γ κ r (P.wipe b.val) ⦄
  hedged : ∀ {g A Φ K p P} (step : U8) (b : ℕ) (c msg u : Slice U8), Premises g A Φ K → PoolIs (setting g A Φ) (keyOf g A K) p P →
    bytes c.val = P.ctx K.id.val b → c.length = 70 → msg.length < 2 ^ 32 → u.length < 2 ^ 32 → sign.hedged K step c msg u ⦃ z =>
      text z.val = P.bytesOf cshake (keyOf g A K) step.val b (bytes msg.val) (bytes u.val) ∧ z.val.length = 32 ⦄
  response : ∀ {g A Φ K} (label : Digest) c (y : Slice Glaze.Ints), Premises g A Φ K → (keyOf g A K).Serves (setting g A Φ) → Small 1 (ip c) →
    y.length = (setting g A Φ).l → (∀ v ∈ y.val, Small 45 (ip v)) → sign.response g K label c y ⦃ r =>
      text r = GlazeJoined.Pool.respond cshake (setting g A Φ) (keyOf g A K) (bytes label.val) (ip c) (y.val.map ip) ⦄
  steps : ∀ {g A Φ K p P} (msg u : Slice U8), let Γ := setting g A Φ; let κ := keyOf g A K
    Premises g A Φ K → PoolIs Γ κ p P → msg.length < 2 ^ 32 → u.length < 2 ^ 32 →
    Runs (sign.steps.Pool.commit p g K msg u) (P.commit cshake Γ κ (bytes msg.val) (bytes u.val)) (Gave Γ κ) ∧
    Runs (sign.steps.Pool.reveal p g msg u) (P.reveal cshake Γ (bytes msg.val) (bytes u.val)) (Gave Γ κ) ∧
    Runs (sign.steps.Pool.score p g K msg u) (P.score cshake Γ κ (bytes msg.val) (bytes u.val)) (Gave Γ κ)
def Early.Claim : Prop := ∀ [Ext] [Strings.Laws] [Pool.Starts], Words64 → Early.Laws

end Refine.GlazeLevers.Sign
