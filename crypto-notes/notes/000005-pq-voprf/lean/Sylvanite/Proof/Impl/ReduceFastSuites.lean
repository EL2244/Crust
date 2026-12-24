import Sylvanite.Proof.Impl.ReduceFast
import Sylvanite.Proof.Impl.ReduceOmuSuites
import Sylvanite.Proof.Leak.Bounds.P192T.OmuFast
import Sylvanite.Proof.Leak.Bounds.V192.OmuFast
import Sylvanite.Proof.Leak.Bounds.V192T.OmuFast
import Sylvanite.Proof.Leak.Bounds.B192.OmuFast
/-! The finer time of the machines for each suite. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce
set_option maxRecDepth 8000

namespace Sylvanite.Impl
open Cost Nizk Suites Seeding Leak Leak.Bound
variable {cx : params_ctx.Ctx} {Lk : Type} {t qH qE qV l T np lo : ℕ}

theorem lines_P192T (e : params_ctx.Ctx.new suites.P192T = .ok cx) (cf) : Lines cx cf taggedLine judgeLine := by
  have hx := fun O => ((@Bounds.P192T.ctx Wt.steps (Hasher.oracle O) _ (HB.oracle O)).within e).1
  refine ⟨fun sv m w z z1 hm ht => ?_, fun sv i x d la o m w z h1 h2 h3 h4 hm ht => ?_, by decide, by decide⟩
  · rcases caps z with c | c | c | c | c | c | c | c | c | c | c
    · exact fits_of (fun O => @Bounds.P192T.fast_test7 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [taggedLine]; omega)
    · exact fits_of (fun O => @Bounds.P192T.fast_test8 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [taggedLine]; omega)
    · exact fits_of (fun O => @Bounds.P192T.fast_test9 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [taggedLine]; omega)
    · exact fits_of (fun O => @Bounds.P192T.fast_test10 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [taggedLine]; omega)
    · exact fits_of (fun O => @Bounds.P192T.fast_test11 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [taggedLine]; omega)
    · exact fits_of (fun O => @Bounds.P192T.fast_test12 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [taggedLine]; omega)
    · exact fits_of (fun O => @Bounds.P192T.fast_test13 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [taggedLine]; omega)
    · exact fits_of (fun O => @Bounds.P192T.fast_test14 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [taggedLine]; omega)
    · exact fits_of (fun O => @Bounds.P192T.fast_test15 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [taggedLine]; omega)
    · exact fits_of (fun O => @Bounds.P192T.fast_test16 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [taggedLine]; omega)
    · exact fits_of (fun O => @Bounds.P192T.fast_long Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv z m w (hx O) hm) ht (by simp only [taggedLine]; omega)
  · rcases caps z with c | c | c | c | c | c | c | c | c | c | c
    · exact fits_of (fun O => @Bounds.P192T.fast_judge7 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.P192T.fast_judge8 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.P192T.fast_judge9 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.P192T.fast_judge10 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.P192T.fast_judge11 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.P192T.fast_judge12 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.P192T.fast_judge13 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.P192T.fast_judge14 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.P192T.fast_judge15 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.P192T.fast_judge16 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.P192T.fast_judge16 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)

theorem lines_V192 (e : params_ctx.Ctx.new suites.V192 = .ok cx) (cf) : Lines cx cf plainLine judgeLine := by
  have hx := fun O => ((@Bounds.V192.ctx Wt.steps (Hasher.oracle O) _ (HB.oracle O)).within e).1
  refine ⟨fun sv m w z z1 hm ht => ?_, fun sv i x d la o m w z h1 h2 h3 h4 hm ht => ?_, by decide, by decide⟩
  · rcases caps z with c | c | c | c | c | c | c | c | c | c | c
    · exact fits_of (fun O => @Bounds.V192.fast_test7 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [plainLine]; omega)
    · exact fits_of (fun O => @Bounds.V192.fast_test8 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [plainLine]; omega)
    · exact fits_of (fun O => @Bounds.V192.fast_test9 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [plainLine]; omega)
    · exact fits_of (fun O => @Bounds.V192.fast_test10 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [plainLine]; omega)
    · exact fits_of (fun O => @Bounds.V192.fast_test11 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [plainLine]; omega)
    · exact fits_of (fun O => @Bounds.V192.fast_test12 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [plainLine]; omega)
    · exact fits_of (fun O => @Bounds.V192.fast_test13 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [plainLine]; omega)
    · exact fits_of (fun O => @Bounds.V192.fast_test14 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [plainLine]; omega)
    · exact fits_of (fun O => @Bounds.V192.fast_test15 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [plainLine]; omega)
    · exact fits_of (fun O => @Bounds.V192.fast_test16 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [plainLine]; omega)
    · exact fits_of (fun O => @Bounds.V192.fast_long Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv z m w (hx O) hm) ht (by simp only [plainLine]; omega)
  · rcases caps z with c | c | c | c | c | c | c | c | c | c | c
    · exact fits_of (fun O => @Bounds.V192.fast_judge7 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.V192.fast_judge8 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.V192.fast_judge9 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.V192.fast_judge10 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.V192.fast_judge11 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.V192.fast_judge12 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.V192.fast_judge13 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.V192.fast_judge14 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.V192.fast_judge15 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.V192.fast_judge16 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.V192.fast_judge16 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)

theorem lines_V192T (e : params_ctx.Ctx.new suites.V192T = .ok cx) (cf) : Lines cx cf taggedLine judgeLine := by
  have hx := fun O => ((@Bounds.V192T.ctx Wt.steps (Hasher.oracle O) _ (HB.oracle O)).within e).1
  refine ⟨fun sv m w z z1 hm ht => ?_, fun sv i x d la o m w z h1 h2 h3 h4 hm ht => ?_, by decide, by decide⟩
  · rcases caps z with c | c | c | c | c | c | c | c | c | c | c
    · exact fits_of (fun O => @Bounds.V192T.fast_test7 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [taggedLine]; omega)
    · exact fits_of (fun O => @Bounds.V192T.fast_test8 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [taggedLine]; omega)
    · exact fits_of (fun O => @Bounds.V192T.fast_test9 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [taggedLine]; omega)
    · exact fits_of (fun O => @Bounds.V192T.fast_test10 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [taggedLine]; omega)
    · exact fits_of (fun O => @Bounds.V192T.fast_test11 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [taggedLine]; omega)
    · exact fits_of (fun O => @Bounds.V192T.fast_test12 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [taggedLine]; omega)
    · exact fits_of (fun O => @Bounds.V192T.fast_test13 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [taggedLine]; omega)
    · exact fits_of (fun O => @Bounds.V192T.fast_test14 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [taggedLine]; omega)
    · exact fits_of (fun O => @Bounds.V192T.fast_test15 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [taggedLine]; omega)
    · exact fits_of (fun O => @Bounds.V192T.fast_test16 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [taggedLine]; omega)
    · exact fits_of (fun O => @Bounds.V192T.fast_long Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv z m w (hx O) hm) ht (by simp only [taggedLine]; omega)
  · rcases caps z with c | c | c | c | c | c | c | c | c | c | c
    · exact fits_of (fun O => @Bounds.V192T.fast_judge7 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.V192T.fast_judge8 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.V192T.fast_judge9 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.V192T.fast_judge10 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.V192T.fast_judge11 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.V192T.fast_judge12 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.V192T.fast_judge13 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.V192T.fast_judge14 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.V192T.fast_judge15 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.V192T.fast_judge16 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.V192T.fast_judge16 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)

theorem lines_B192 (e : params_ctx.Ctx.new suites.B192 = .ok cx) (cf) : Lines cx cf plainLine judgeLine := by
  have hx := fun O => ((@Bounds.B192.ctx Wt.steps (Hasher.oracle O) _ (HB.oracle O)).within e).1
  refine ⟨fun sv m w z z1 hm ht => ?_, fun sv i x d la o m w z h1 h2 h3 h4 hm ht => ?_, by decide, by decide⟩
  · rcases caps z with c | c | c | c | c | c | c | c | c | c | c
    · exact fits_of (fun O => @Bounds.B192.fast_test7 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [plainLine]; omega)
    · exact fits_of (fun O => @Bounds.B192.fast_test8 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [plainLine]; omega)
    · exact fits_of (fun O => @Bounds.B192.fast_test9 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [plainLine]; omega)
    · exact fits_of (fun O => @Bounds.B192.fast_test10 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [plainLine]; omega)
    · exact fits_of (fun O => @Bounds.B192.fast_test11 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [plainLine]; omega)
    · exact fits_of (fun O => @Bounds.B192.fast_test12 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [plainLine]; omega)
    · exact fits_of (fun O => @Bounds.B192.fast_test13 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [plainLine]; omega)
    · exact fits_of (fun O => @Bounds.B192.fast_test14 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [plainLine]; omega)
    · exact fits_of (fun O => @Bounds.B192.fast_test15 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [plainLine]; omega)
    · exact fits_of (fun O => @Bounds.B192.fast_test16 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv m w (hx O) fun v hv => (hm v hv).trans c.1)
        ht (by simp only [plainLine]; omega)
    · exact fits_of (fun O => @Bounds.B192.fast_long Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv z m w (hx O) hm) ht (by simp only [plainLine]; omega)
  · rcases caps z with c | c | c | c | c | c | c | c | c | c | c
    · exact fits_of (fun O => @Bounds.B192.fast_judge7 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.B192.fast_judge8 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.B192.fast_judge9 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.B192.fast_judge10 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.B192.fast_judge11 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.B192.fast_judge12 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.B192.fast_judge13 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.B192.fast_judge14 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.B192.fast_judge15 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.B192.fast_judge16 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)
    · exact fits_of (fun O => @Bounds.B192.fast_judge16 Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv i x d la o m w (hx O) hm (by omega) (by omega))
        ht (by simp only [judgeLine]; omega)

protected theorem _root_.Sylvanite.SuiteId.lines (s : SuiteId) (e : params_ctx.Ctx.new s.rust = .ok cx) (cf) :
    Lines cx cf (bif s.tagged then taggedLine else plainLine) judgeLine := by
  cases s; exacts [lines_P192T e cf, lines_V192 e cf, lines_V192T e cf, lines_B192 e cf]

protected theorem _root_.Sylvanite.SuiteId.fast (s : SuiteId) (e : params_ctx.Ctx.new s.rust = .ok cx) {M : Machines s.suite Lk}
    (hM : Named (C := s.C) (c := s.cl) (kc := s.key) cx M s.gauss s.gaussBits) {A : Forger s.suite}
    (hA : Limits (S := s.suite) encD A t qH qE qV l)
    (hT : ∀ pk, (A pk).Bound (wFast (bif s.tagged then taggedRates else plainRates)) T (OutOk (S := s.suite) encD np lo)) :
    M.Fast A (2 ^ 58 + T + 2 ^ 17 * np + 2 ^ 10 * lo + 2 ^ 38 * qE) :=
  have hC := s.codeOk e
  fast_mono (machines_fast hC (s.lines e) (by cases s <;> constructor <;> decide +kernel) hM hA hT)
    (fast_le (start_le (hC.conf 0 0)) (by cases s <;> decide +kernel))

end Sylvanite.Impl
