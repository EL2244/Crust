import Rust.Rounds.Types
import Rust.Mqom.Funs
import TfCore.Field
/-! The crate mqom is its translation, but for the names of the sets. The other models are of calls that mqom does not make. -/
open Aeneas Aeneas.Std Result Faest TfCore mqom_threshold

def mqom.params.Params.name (p : mqom.params.Params) : Result Str :=
  ok (match p.field with | .Gf256 => toStr "gf16-fast-ct" | .Gf65536 => toStr "gf16-short-ct")

def tf_core.shake.tagged_hash (domain : Str) (fields : Slice (Slice U8)) : Result (tf_core.shake.Xof 136#usize) :=
  ok ⟨(domain :: fields.val).flatMap fun x => toBits (BitVec.ofNat 64 x.length) ++ bits x.val, 0⟩

def tf_core.ct.eq (a b : Slice U8) : Result Bool := ok (a.val == b.val)

def core.str.Str.as_bytes (s : Str) : Result (Slice U8) := ok s
def core.num.U32.count_ones (x : U32) : Result U32 := ok ⟨.ofNat 32 ((List.range 32).countP x.val.testBit)⟩
def core.num.U32.checked_shr (x n : U32) : Result (Option U32) := ok (if n.val < 32 then some ⟨x.bv >>> n.val⟩ else none)
def core.option.Option.is_some_and {T F : Type} (inst : core.ops.function.FnOnce F T Bool) : Option T → F → Result Bool
  | none, _ => ok false
  | some x, f => inst.call_once f x

/-- `ensure` of note 000006, without the hooks for tests. -/
def ensure (check : Str) (passed : Bool) : Result (core.result.Result Unit tf_net.error.Error) :=
  ok (if passed then .Ok () else .Err (.Abort check))
def sign.ensure_mac := ensure (toStr "the MAC of the ticket")
def coordinator.ensure_valid := ensure (toStr "verification of the combined signature")
