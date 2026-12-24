import Sylvanite.Proof.Impl.ReduceDummySized
import Sylvanite.Proof.Leak.Bounds.P192T.Round
import Sylvanite.Proof.Leak.Bounds.V192.Round
import Sylvanite.Proof.Leak.Bounds.V192T.Round
import Sylvanite.Proof.Leak.Bounds.B192.Round
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce Sylvanite.Leak Sylvanite.Leak.Bound Sylvanite.Cost Sylvanite.Final
set_option maxRecDepth 100000
namespace Sylvanite.Impl
variable {cx : params_ctx.Ctx}
theorem ctx_P192T (e : params_ctx.Ctx.new suites.P192T = .ok cx) (O) : @Bounds.P192T.ctx.post Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx :=
  (B.within (@Bounds.P192T.Round.ctx Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O)) e).1
noncomputable def sizes_P192T (e : params_ctx.Ctx.new suites.P192T = .ok cx) : Sizes cx where
  PK k := @Bounds.P192T.load_short.post Wt.steps (Hasher.oracle 0) oracleTr (HB.oracle 0) (.Ok k)
  PT t := @Bounds.P192T.tweak.post Wt.steps (Hasher.oracle 0) oracleTr (HB.oracle 0) (.Ok t)
  PD y := ∃ req, @Bounds.P192T.dummy_blind.post Wt.steps (Hasher.oracle 0) oracleTr (HB.oracle 0) (some (req, y))
  PS s := @Bounds.P192T.dummy_pick.post Wt.steps (Hasher.oracle 0) oracleTr (HB.oracle 0) s
  load O b k h := @Bounds.P192T.dummy_key Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) k (B.within (@Bounds.P192T.Round.dummy_load Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx b (ctx_P192T e O)) h).1
  vet O b r k h := @Bounds.P192T.vetted_key Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) k (B.within (@Bounds.P192T.Round.dummy_vet Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx b r (ctx_P192T e O)) h).1
  stored O b r k h := @Bounds.P192T.stored_key Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) k (B.within (@Bounds.P192T.Round.dummy_stored Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx b r (ctx_P192T e O)) h).1
  prepare O k i m o t h := @Bounds.P192T.prepared Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) t (B.within (@Bounds.P192T.Round.dummy_prepare Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx k i m o (ctx_P192T e O)) h).1
  blind O k i t req y a b c h := ⟨req, (B.within (@Bounds.P192T.Round.dummy_blind Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx k i t (ctx_P192T e O) a b c) h).1⟩
  pick O s h := (B.within (@Bounds.P192T.Round.dummy_pick Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx (ctx_P192T e O)) h).1
theorem ctx_V192 (e : params_ctx.Ctx.new suites.V192 = .ok cx) (O) : @Bounds.V192.ctx.post Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx :=
  (B.within (@Bounds.V192.Round.ctx Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O)) e).1
noncomputable def sizes_V192 (e : params_ctx.Ctx.new suites.V192 = .ok cx) : Sizes cx where
  PK k := @Bounds.V192.load_short.post Wt.steps (Hasher.oracle 0) oracleTr (HB.oracle 0) (.Ok k)
  PT t := @Bounds.V192.tweak.post Wt.steps (Hasher.oracle 0) oracleTr (HB.oracle 0) (.Ok t)
  PD y := ∃ req, @Bounds.V192.dummy_blind.post Wt.steps (Hasher.oracle 0) oracleTr (HB.oracle 0) (some (req, y))
  PS s := @Bounds.V192.dummy_pick.post Wt.steps (Hasher.oracle 0) oracleTr (HB.oracle 0) s
  load O b k h := @Bounds.V192.dummy_key Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) k (B.within (@Bounds.V192.Round.dummy_load Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx b (ctx_V192 e O)) h).1
  vet O b r k h := @Bounds.V192.vetted_key Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) k (B.within (@Bounds.V192.Round.dummy_vet Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx b r (ctx_V192 e O)) h).1
  stored O b r k h := @Bounds.V192.stored_key Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) k (B.within (@Bounds.V192.Round.dummy_stored Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx b r (ctx_V192 e O)) h).1
  prepare O k i m o t h := @Bounds.V192.prepared Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) t (B.within (@Bounds.V192.Round.dummy_prepare Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx k i m o (ctx_V192 e O)) h).1
  blind O k i t req y a b c h := ⟨req, (B.within (@Bounds.V192.Round.dummy_blind Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx k i t (ctx_V192 e O) a b c) h).1⟩
  pick O s h := (B.within (@Bounds.V192.Round.dummy_pick Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx (ctx_V192 e O)) h).1
theorem ctx_V192T (e : params_ctx.Ctx.new suites.V192T = .ok cx) (O) : @Bounds.V192T.ctx.post Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx :=
  (B.within (@Bounds.V192T.Round.ctx Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O)) e).1
noncomputable def sizes_V192T (e : params_ctx.Ctx.new suites.V192T = .ok cx) : Sizes cx where
  PK k := @Bounds.V192T.load_short.post Wt.steps (Hasher.oracle 0) oracleTr (HB.oracle 0) (.Ok k)
  PT t := @Bounds.V192T.tweak.post Wt.steps (Hasher.oracle 0) oracleTr (HB.oracle 0) (.Ok t)
  PD y := ∃ req, @Bounds.V192T.dummy_blind.post Wt.steps (Hasher.oracle 0) oracleTr (HB.oracle 0) (some (req, y))
  PS s := @Bounds.V192T.dummy_pick.post Wt.steps (Hasher.oracle 0) oracleTr (HB.oracle 0) s
  load O b k h := @Bounds.V192T.dummy_key Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) k (B.within (@Bounds.V192T.Round.dummy_load Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx b (ctx_V192T e O)) h).1
  vet O b r k h := @Bounds.V192T.vetted_key Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) k (B.within (@Bounds.V192T.Round.dummy_vet Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx b r (ctx_V192T e O)) h).1
  stored O b r k h := @Bounds.V192T.stored_key Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) k (B.within (@Bounds.V192T.Round.dummy_stored Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx b r (ctx_V192T e O)) h).1
  prepare O k i m o t h := @Bounds.V192T.prepared Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) t (B.within (@Bounds.V192T.Round.dummy_prepare Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx k i m o (ctx_V192T e O)) h).1
  blind O k i t req y a b c h := ⟨req, (B.within (@Bounds.V192T.Round.dummy_blind Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx k i t (ctx_V192T e O) a b c) h).1⟩
  pick O s h := (B.within (@Bounds.V192T.Round.dummy_pick Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx (ctx_V192T e O)) h).1
theorem ctx_B192 (e : params_ctx.Ctx.new suites.B192 = .ok cx) (O) : @Bounds.B192.ctx.post Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx :=
  (B.within (@Bounds.B192.Round.ctx Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O)) e).1
noncomputable def sizes_B192 (e : params_ctx.Ctx.new suites.B192 = .ok cx) : Sizes cx where
  PK k := @Bounds.B192.load_short.post Wt.steps (Hasher.oracle 0) oracleTr (HB.oracle 0) (.Ok k)
  PT t := @Bounds.B192.tweak.post Wt.steps (Hasher.oracle 0) oracleTr (HB.oracle 0) (.Ok t)
  PD y := ∃ req, @Bounds.B192.dummy_blind.post Wt.steps (Hasher.oracle 0) oracleTr (HB.oracle 0) (some (req, y))
  PS s := @Bounds.B192.dummy_pick.post Wt.steps (Hasher.oracle 0) oracleTr (HB.oracle 0) s
  load O b k h := @Bounds.B192.dummy_key Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) k (B.within (@Bounds.B192.Round.dummy_load Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx b (ctx_B192 e O)) h).1
  vet O b r k h := @Bounds.B192.vetted_key Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) k (B.within (@Bounds.B192.Round.dummy_vet Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx b r (ctx_B192 e O)) h).1
  stored O b r k h := @Bounds.B192.stored_key Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) k (B.within (@Bounds.B192.Round.dummy_stored Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx b r (ctx_B192 e O)) h).1
  prepare O k i m o t h := @Bounds.B192.prepared Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) t (B.within (@Bounds.B192.Round.dummy_prepare Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx k i m o (ctx_B192 e O)) h).1
  blind O k i t req y a b c h := ⟨req, (B.within (@Bounds.B192.Round.dummy_blind Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx k i t (ctx_B192 e O) a b c) h).1⟩
  pick O s h := (B.within (@Bounds.B192.Round.dummy_pick Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx (ctx_B192 e O)) h).1
end Sylvanite.Impl
