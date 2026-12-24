import Sylvanite.Spec.Traced.Says.Scheme
import Sylvanite.Spec.Traced.Holder
/-! What the calls of code/bridge declassify. -/
open Aeneas.Std sylvanite_bridge sylvanite_core sylvanite_core.Shipped
namespace Sylvanite.Leak.Says.Bridge
open Of.sylvanite_bridge Plain Plain.Bridge
noncomputable section
variable {o : Other} (p : Rand) (r : p.Self) (t : handles.Table (Object o)) (b : Slice (alloc.vec.Vec U8))

/-- `w` of argument number `i`. -/
def arg (i : Usize) (w : Slice U8 → Pubs) := given (b.index_usize i) (w ·.deref)
/-- The first argument as the number of an object, and `w` of the number. -/
def number (w : U64 → Pubs) := arg b 0#usize fun a => givenSome (codec.number a) fun n => [[n.val]] ++ w n
/-- The first argument as the name of a suite, and `w` of the suite. -/
def suite (w : U8 → Pubs) := arg b 0#usize fun a => whole a.val ++ givenSome (scheme.code_of a) w

def blind := if b.len < 2#usize then [] else number b fun n => givenSome (t.get n) fun
  | .Key k => given (ops.tail b 2#usize) fun xs => arg b 1#usize fun tag => whole tag.val ++ Scheme.drawn p r (Scheme.blind k tag xs)
  | _ => []
def finalize := if b.len != 2#usize then [] else number b fun n => given (t.take n) fun x => x.1.elim [] fun
  | .State k s => arg b 1#usize fun response => givenSome (x.2.get k) fun
    | .Key k => Scheme.finalize k s response
    | _ => []
  | _ => []
def generate := if b.len != 1#usize then [] else suite b fun c => Scheme.drawn p r (Scheme.generate c)
def server := if b.len != 2#usize then [] else suite b fun c => arg b 1#usize (Scheme.load c)
def blindEvaluate := if b.len != 3#usize then [] else number b fun n => givenSome (t.get n) fun
  | .Secret k => arg b 2#usize fun request => arg b 1#usize (Scheme.blindEvaluate k request)
  | _ => []
def evaluator := if b.len != 2#usize then [] else suite b fun c => arg b 1#usize (Scheme.evaluator c)
def evaluate := if b.len != 3#usize then [] else number b fun n => givenSome (t.get n) fun
  | .Eval k => arg b 2#usize fun x => arg b 1#usize (Scheme.evaluate k x)
  | _ => []
def free := if b.len != 1#usize then [] else number b fun _ => []
def validate := if b.len != 3#usize then [] else suite b fun c =>
  arg b 1#usize fun pk => arg b 2#usize (Scheme.validate c pk)

/-- Reading the record, which is public; then the calls of the scheme, and for Blind the tag. -/
def begin (h : Holder.H) (record : Option (alloc.vec.Vec U8)) (c : holder.Call) :=
  given (holder.waits h.wait) fun waits => if waits then [] else
  record.elim [] (fun x => pubs (holder.read.tr x.deref)) ++
  given (record.elim (.ok none) (holder.read ·.deref)) fun record => match c with
    | .Validate pk => if h.key.isSome then [] else Scheme.validate h.code pk.deref h.key_ref.deref ++
        givenOk (inst.validate h.code pk.deref h.key_ref.deref) fun _ => if h.trusted then Scheme.shorten h.code pk.deref else []
    | .Load short => if h.trusted ∧ h.key.isNone then Scheme.fromShort h.code short.deref h.key_ref.deref else []
    | .Blind job tag xs now => record.elim [] fun record => given (holder.renewed h record now) fun x =>
        given (holder.refusal x.2 x.1 job tag.deref xs.deref) fun refused => if refused.isSome then [] else
          whole tag.val ++ x.2.key.elim [] fun k => Scheme.drawn p r (Scheme.blind k tag.deref xs)
    | _ => []
def resume (h : Holder.H) (saved : Bool) : Pubs :=
  match h.wait with
  | .Check job response _ => if saved then given (holder.take h.jobs job) fun x =>
      x.1.elim [] fun j => h.key.elim [] fun k => Scheme.finalize k j.state response.deref else []
  | _ => []

end
end Sylvanite.Leak.Says.Bridge
