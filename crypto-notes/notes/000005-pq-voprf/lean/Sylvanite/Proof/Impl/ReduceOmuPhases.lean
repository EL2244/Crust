import Sylvanite.Proof.Impl.ReduceOmuWithin
import Sylvanite.Proof.Math.Protocol.Instances
import Sylvanite.Proof.Leak.Bounds.P192T.OmuServe
import Sylvanite.Proof.Leak.Bounds.P192T.OmuPub
import Sylvanite.Proof.Leak.Bounds.V192.OmuServe
import Sylvanite.Proof.Leak.Bounds.V192.OmuPub
import Sylvanite.Proof.Leak.Bounds.V192T.OmuServe
import Sylvanite.Proof.Leak.Bounds.V192T.OmuPub
import Sylvanite.Proof.Leak.Bounds.B192.OmuServe
import Sylvanite.Proof.Leak.Bounds.B192.OmuPub
/-! The bounds on `omu::step` for each suite. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce

namespace Sylvanite.Impl
open Leak Leak.Bound Suites

theorem phases_P192T {cx} (e : params_ctx.Ctx.new suites.P192T = .ok cx) (cf) : Phases cx cf suite_P192T.P :=
  have hx := fun O => ((@Bounds.P192T.ctx Wt.steps (Hasher.oracle O) _ (HB.oracle O)).within e).1
  {
    hash := fun _  O _ _ _ hm => @Bounds.P192T.omu_hash Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ (hx O) hm 
    late := fun _ _ _ _ _ _ h0 O _ _ _ hm => @Bounds.P192T.omu_late Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ _ _ _ (hx O) hm h0
    refused := fun _ _ _ _ _ _  O _ _ _ hm => @Bounds.P192T.omu_refused Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ _ _ _ (hx O) hm 
    done := fun _  O _ _ _ hm => @Bounds.P192T.omu_done Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ (hx O) hm 
    dead := fun _  O _ _ _ hm => @Bounds.P192T.omu_dead Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ (hx O) hm 
    check := fun _  O _ _ _ hm => @Bounds.P192T.omu_check Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ (hx O) hm 
    tag := fun _  O _ _ _ hm => @Bounds.P192T.omu_tag Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ (hx O) hm 
    pair := fun _ h0 O _ _ _ hm => @Bounds.P192T.omu_pair Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ (hx O) hm h0
    judge := fun _ _ _ _ _ _ h0 h1 O _ _ _ hm => @Bounds.P192T.omu_judge Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ _ _ _ (hx O) hm h0 h1
    symbol := fun _ _ _ _ _ _ _ h0 h1 h2 h3 O _ _ _ hm => @Bounds.P192T.omu_symbol Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ _ _ _ _ (hx O) hm h0 h1 h2 h3
    reply := fun _ _ _ _ _ _ _ h0 h1 O _ _ _ hm => @Bounds.P192T.omu_reply Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ _ _ _ _ (hx O) hm h0 h1
    request := fun _ h0 h1 O _ _ _ hm => @Bounds.P192T.omu_request Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ (hx O) hm ⟨h0.a.le, ⟨h0.b, h0.u, h0.v⟩, h0.mx, h0.rows⟩ h1
    undone := fun _ _  O _ _ _ hm => @Bounds.P192T.omu_undone Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ (hx O) hm 
    coins := fun _ _ _ h0 O _ _ _ hm => @Bounds.P192T.omu_coins Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ (hx O) hm h0
    put := fun _ _ _ _ h0 O _ _ _ hm => @Bounds.P192T.omu_put Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ _ (hx O) hm h0
    publish := fun _ _ _ h0 h1 h2 h3 h4 h5 O _ _ _ hm => @Bounds.P192T.omu_publish Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ (hx O) hm h0 h1 h2 h3 h4 h5
  }

theorem phases_V192 {cx} (e : params_ctx.Ctx.new suites.V192 = .ok cx) (cf) : Phases cx cf suite_V192.P :=
  have hx := fun O => ((@Bounds.V192.ctx Wt.steps (Hasher.oracle O) _ (HB.oracle O)).within e).1
  {
    hash := fun _  O _ _ _ hm => @Bounds.V192.omu_hash Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ (hx O) hm 
    late := fun _ _ _ _ _ _ h0 O _ _ _ hm => @Bounds.V192.omu_late Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ _ _ _ (hx O) hm h0
    refused := fun _ _ _ _ _ _  O _ _ _ hm => @Bounds.V192.omu_refused Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ _ _ _ (hx O) hm 
    done := fun _  O _ _ _ hm => @Bounds.V192.omu_done Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ (hx O) hm 
    dead := fun _  O _ _ _ hm => @Bounds.V192.omu_dead Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ (hx O) hm 
    check := fun _  O _ _ _ hm => @Bounds.V192.omu_check Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ (hx O) hm 
    tag := fun _  O _ _ _ hm => @Bounds.V192.omu_tag Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ (hx O) hm 
    pair := fun _ h0 O _ _ _ hm => @Bounds.V192.omu_pair Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ (hx O) hm h0
    judge := fun _ _ _ _ _ _ h0 h1 O _ _ _ hm => @Bounds.V192.omu_judge Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ _ _ _ (hx O) hm h0 h1
    symbol := fun _ _ _ _ _ _ _ h0 h1 h2 h3 O _ _ _ hm => @Bounds.V192.omu_symbol Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ _ _ _ _ (hx O) hm h0 h1 h2 h3
    reply := fun _ _ _ _ _ _ _ h0 h1 O _ _ _ hm => @Bounds.V192.omu_reply Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ _ _ _ _ (hx O) hm h0 h1
    request := fun _ h0 h1 O _ _ _ hm => @Bounds.V192.omu_request Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ (hx O) hm ⟨h0.a.le, ⟨h0.b, h0.u, h0.v⟩, h0.mx, h0.rows⟩ h1
    undone := fun _ _  O _ _ _ hm => @Bounds.V192.omu_undone Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ (hx O) hm 
    coins := fun _ _ _ h0 O _ _ _ hm => @Bounds.V192.omu_coins Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ (hx O) hm h0
    put := fun _ _ _ _ h0 O _ _ _ hm => @Bounds.V192.omu_put Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ _ (hx O) hm h0
    publish := fun _ _ _ h0 h1 h2 h3 h4 h5 O _ _ _ hm => @Bounds.V192.omu_publish Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ (hx O) hm h0 h1 h2 h3 h4 h5
  }

theorem phases_V192T {cx} (e : params_ctx.Ctx.new suites.V192T = .ok cx) (cf) : Phases cx cf suite_V192T.P :=
  have hx := fun O => ((@Bounds.V192T.ctx Wt.steps (Hasher.oracle O) _ (HB.oracle O)).within e).1
  {
    hash := fun _  O _ _ _ hm => @Bounds.V192T.omu_hash Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ (hx O) hm 
    late := fun _ _ _ _ _ _ h0 O _ _ _ hm => @Bounds.V192T.omu_late Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ _ _ _ (hx O) hm h0
    refused := fun _ _ _ _ _ _  O _ _ _ hm => @Bounds.V192T.omu_refused Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ _ _ _ (hx O) hm 
    done := fun _  O _ _ _ hm => @Bounds.V192T.omu_done Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ (hx O) hm 
    dead := fun _  O _ _ _ hm => @Bounds.V192T.omu_dead Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ (hx O) hm 
    check := fun _  O _ _ _ hm => @Bounds.V192T.omu_check Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ (hx O) hm 
    tag := fun _  O _ _ _ hm => @Bounds.V192T.omu_tag Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ (hx O) hm 
    pair := fun _ h0 O _ _ _ hm => @Bounds.V192T.omu_pair Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ (hx O) hm h0
    judge := fun _ _ _ _ _ _ h0 h1 O _ _ _ hm => @Bounds.V192T.omu_judge Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ _ _ _ (hx O) hm h0 h1
    symbol := fun _ _ _ _ _ _ _ h0 h1 h2 h3 O _ _ _ hm => @Bounds.V192T.omu_symbol Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ _ _ _ _ (hx O) hm h0 h1 h2 h3
    reply := fun _ _ _ _ _ _ _ h0 h1 O _ _ _ hm => @Bounds.V192T.omu_reply Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ _ _ _ _ (hx O) hm h0 h1
    request := fun _ h0 h1 O _ _ _ hm => @Bounds.V192T.omu_request Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ (hx O) hm ⟨h0.a.le, ⟨h0.b, h0.u, h0.v⟩, h0.mx, h0.rows⟩ h1
    undone := fun _ _  O _ _ _ hm => @Bounds.V192T.omu_undone Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ (hx O) hm 
    coins := fun _ _ _ h0 O _ _ _ hm => @Bounds.V192T.omu_coins Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ (hx O) hm h0
    put := fun _ _ _ _ h0 O _ _ _ hm => @Bounds.V192T.omu_put Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ _ (hx O) hm h0
    publish := fun _ _ _ h0 h1 h2 h3 h4 h5 O _ _ _ hm => @Bounds.V192T.omu_publish Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ (hx O) hm h0 h1 h2 h3 h4 h5
  }

theorem phases_B192 {cx} (e : params_ctx.Ctx.new suites.B192 = .ok cx) (cf) : Phases cx cf suite_B192.P :=
  have hx := fun O => ((@Bounds.B192.ctx Wt.steps (Hasher.oracle O) _ (HB.oracle O)).within e).1
  {
    hash := fun _  O _ _ _ hm => @Bounds.B192.omu_hash Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ (hx O) hm 
    late := fun _ _ _ _ _ _ h0 O _ _ _ hm => @Bounds.B192.omu_late Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ _ _ _ (hx O) hm h0
    refused := fun _ _ _ _ _ _  O _ _ _ hm => @Bounds.B192.omu_refused Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ _ _ _ (hx O) hm 
    done := fun _  O _ _ _ hm => @Bounds.B192.omu_done Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ (hx O) hm 
    dead := fun _  O _ _ _ hm => @Bounds.B192.omu_dead Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ (hx O) hm 
    check := fun _  O _ _ _ hm => @Bounds.B192.omu_check Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ (hx O) hm 
    tag := fun _  O _ _ _ hm => @Bounds.B192.omu_tag Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ (hx O) hm 
    pair := fun _ h0 O _ _ _ hm => @Bounds.B192.omu_pair Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ (hx O) hm h0
    judge := fun _ _ _ _ _ _ h0 h1 O _ _ _ hm => @Bounds.B192.omu_judge Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ _ _ _ (hx O) hm h0 h1
    symbol := fun _ _ _ _ _ _ _ h0 h1 h2 h3 O _ _ _ hm => @Bounds.B192.omu_symbol Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ _ _ _ _ (hx O) hm h0 h1 h2 h3
    reply := fun _ _ _ _ _ _ _ h0 h1 O _ _ _ hm => @Bounds.B192.omu_reply Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ _ _ _ _ (hx O) hm h0 h1
    request := fun _ h0 h1 O _ _ _ hm => @Bounds.B192.omu_request Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ (hx O) hm ⟨h0.a.le, ⟨h0.b, h0.u, h0.v⟩, h0.mx, h0.rows⟩ h1
    undone := fun _ _  O _ _ _ hm => @Bounds.B192.omu_undone Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ (hx O) hm 
    coins := fun _ _ _ h0 O _ _ _ hm => @Bounds.B192.omu_coins Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ (hx O) hm h0
    put := fun _ _ _ _ h0 O _ _ _ hm => @Bounds.B192.omu_put Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ _ (hx O) hm h0
    publish := fun _ _ _ h0 h1 h2 h3 h4 h5 O _ _ _ hm => @Bounds.B192.omu_publish Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx _ _ _ _ _ _ (hx O) hm h0 h1 h2 h3 h4 h5
  }

end Sylvanite.Impl
