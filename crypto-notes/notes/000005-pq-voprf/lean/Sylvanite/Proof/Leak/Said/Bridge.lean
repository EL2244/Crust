import Sylvanite.Proof.Leak.Said.Core
import Sylvanite.Spec.Traced.Says.Bridge
/-! What the calls of code/bridge declassify. -/
open Aeneas Aeneas.Std Result sylvanite_bridge sylvanite_core sylvanite_core.Shipped
namespace Sylvanite.Leak.Said
open Of.sylvanite_bridge Says Plain
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem codec_number (a) : pubs (codec.number.tr a) = givenSome (codec.number a) fun n => [[n.val]] := by
  read_marks []
  simp only [codec.number, givenSome]
  split
  · rfl
  · simp only [given_bind, lift, sylvanite_ct.public64, given_ok, Option.elim]
theorem number_eq (a) (w : U64 → Pubs) : (givenSome (codec.number a) fun n => [[n.val]]) ++ givenSome (codec.number a) w =
    givenSome (codec.number a) fun n => [[n.val]] ++ w n := by
  simp only [givenSome, given]; split
  · rename_i o _; cases o <;> rfl
  · rfl

theorem scheme_blind_with (p : Rand) (k xs tag r) : pubs (Of.sylvanite_core.scheme.blind_with.tr inst traces p.inst p.d k xs tag r) =
    Scheme.drawn p r (Scheme.blind k tag xs) := by read_marks []; rfl
theorem scheme_generate_with (p : Rand) (c r) : pubs (Of.sylvanite_core.scheme.generate_with.tr inst traces p.inst p.d c r) =
    Scheme.drawn p r (Scheme.generate c) := by read_marks []; rfl

variable (o : Other) (p : Rand) (r : p.Self) (t : handles.Table (Plain.Bridge.Object o)) (b : Slice (alloc.vec.Vec U8))
theorem ops_blind : pubs (ops.blind.tr inst traces p.inst p.d t r b) = Says.Bridge.blind p r t b := by
  read_marks []
  simp only [number_eq, Says.Bridge.blind, Bridge.number, Bridge.arg]
  congr 2; funext a; congr 1; funext n; congr 2; funext x; cases x <;> rfl
theorem ops_finalize : pubs (ops.finalize.tr inst traces t b) = Says.Bridge.finalize t b := by
  read_marks []
  simp only [number_eq, Says.Bridge.finalize, Bridge.number, Bridge.arg]
  congr 2; funext a; congr 1; funext n; congr 2; funext x; congr 1; funext y; cases y <;> try rfl
  dsimp only; congr 1; funext a; congr 1; funext k; cases k <;> rfl
theorem ops_generate : pubs (ops.generate.tr inst traces p.inst p.d r b) = Says.Bridge.generate p r b := by read_marks []; rfl
theorem ops_server : pubs (ops.server.tr inst traces t b) = Says.Bridge.server b := by read_marks []; rfl
theorem ops_blind_evaluate : pubs (ops.blind_evaluate.tr inst traces t b) = Says.Bridge.blindEvaluate t b := by
  read_marks []
  simp only [number_eq, Says.Bridge.blindEvaluate, Bridge.number, Bridge.arg]
  congr 2; funext a; congr 1; funext n; congr 2; funext x; cases x <;> rfl
theorem ops_evaluator : pubs (ops.evaluator.tr inst traces t b) = Says.Bridge.evaluator b := by read_marks []; rfl
theorem ops_evaluate : pubs (ops.evaluate.tr inst traces t b) = Says.Bridge.evaluate t b := by
  read_marks []
  simp only [number_eq, Says.Bridge.evaluate, Bridge.number, Bridge.arg]
  congr 2; funext a; congr 1; funext n; congr 2; funext x; cases x <;> rfl
theorem ops_free : pubs (ops.free.tr t b) = Says.Bridge.free b := by read_marks []; rfl
theorem ops_validate : pubs (ops.validate.tr inst traces t b) = Says.Bridge.validate b := by read_marks []; rfl

theorem holder_begin (h x c) : pubs (holder.begin.tr inst traces p.inst p.d h x c r) = Says.Bridge.begin p r h x c := by
  read_marks [holder.read]
  unfold Says.Bridge.begin; congr 1; funext w; congr 2
  congr 1
  · cases x <;> rfl
  funext y; cases c <;> try rfl
  · dsimp only; cases h.trusted <;> cases h.key <;> rfl
  · dsimp only; congr 1; funext y; congr 1; funext z; congr 1; funext q
    rw [← deref_val]; cases q <;> rfl
theorem holder_resume (h s) : pubs (holder.resume.tr inst traces h s) = Says.Bridge.resume h s := by
  read_marks []
  unfold Says.Bridge.resume; dsimp only [core.mem.replace]; cases h.wait <;> rfl

end Sylvanite.Leak.Said
