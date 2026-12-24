import Sylvanite.Spec.Cost.Claims
/-! The POPRF adversary built from a password guesser: code/reduce/src/victim.rs as a layer. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce

namespace Sylvanite.Cost
open Final Model Leak Scheme

abbrev Told.Ans : Told → Type := Told.Out ℕ

def toldMsg : Told → Msg
  | .pw (.srv q) => srvMsg q
  | .set x => (11#u8, [x])
  | .pw (.steal i t) => (12#u8, [num i, t])
  | .pw (.watch i t) => (13#u8, [num i, t])
  | .pw (.start i t) => (14#u8, [num i, t])
  | .pw (.cli (.load (.full pk ref))) => (15#u8, pk :: ref.toList)
  | .pw (.cli (.load (.short sh ref))) => (16#u8, [sh, ref])
  | .pw (.cli (.start k t _)) => (17#u8, [num k, t])
  | .pw (.cli (.finish j r)) => (18#u8, [num j, r])
  | .pw (.enrol _) => (255#u8, [])

def Reply.told (r : Reply) : ∀ q : Told, q.Ans
  | .pw (.srv q) => r.to q
  | .pw (.steal ..) | .pw (.start ..) | .pw (.cli (.load _)) | .pw (.cli (.start ..)) => (r.leak, r.a)
  | .pw (.watch ..) => (r.leak, r.a, r.b, r.outs)
  | .pw (.cli (.finish ..)) => (r.leak, r.outs)
  | .pw (.enrol _) | .set _ => ()

def toldCodec : Codec Told Told.Ans where
  enc := Sum.elim (fun b => (1#u8, [b])) toldMsg
  dec | .inl _, m => block m | .inr q, m => (Reply.dec m).told q
  direct := true

/-- `victim::step` with the constants `cx`. -/
noncomputable def victimProgram (cx : params_ctx.Ctx) : Program where
  σ := victim.VictimPhase
  init := .Fresh
  step O := @victim.step (Hasher.oracle O) cx
  stepTr O := @Of.sylvanite_reduce.victim.step.tr (Hasher.oracle O) oracleTr cx
  route := victim.shared
  routeTr := Of.sylvanite_reduce.victim.shared.tr
  seq := Seq.of.sylvanite_reduce.victim.step cx

theorem shared_returns (s) : (Option.ofResult (victim.shared s)).isSome := by
  have : victim.shared s ⦃ _ => True ⦄ := by
    unfold victim.shared layer.not_coins params.DIGEST_BYTES
    repeat' first | step | split | simp
  obtain ⟨_, e, -⟩ := WP.spec_imp_exists this
  simp [e, Option.ofResult]

/-- The victim. The adversary's guess is dropped. -/
noncomputable def victimLayer (cx : params_ctx.Ctx) (α : Type) :
    Layer Told Told.Ans Srv (Srv.Ans ℕ) Unit Unit α Unit where
  P := victimProgram cx
  routes := shared_returns
  C := toldCodec
  D := srvBelow
  start _ := []
  give _ := ()
  out _ := []
  result _ := ()

end Sylvanite.Cost
