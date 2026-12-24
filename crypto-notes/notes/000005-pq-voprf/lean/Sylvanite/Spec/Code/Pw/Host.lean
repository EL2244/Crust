import Sylvanite.Spec.Code.Pw.Exec
import Sylvanite.Spec.Code.Final.Meets
import Sylvanite.Spec.Math.Passwords.Tape
/-!
A host made of a scheme and a tape of random bytes: the calls of the scheme as functions of their coins, and their
answers from the tape.
-/
open Aeneas Aeneas.Std sylvanite_pw PMF

namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final
variable {𝒪 : List Byte → Block} {Leak : Type} {S : Scheme Bytes H Leak}
/-- The calls of `S` under the hash function `O` as functions of their coins, with short results. -/
structure Coins (S : Scheme Bytes H Leak) (O : Bytes → Block) where
  (nGen nEval nBlind : ℕ)
  gen : Bytes → Leak × Option (S.SK × Bytes)
  eval : S.SK → Bytes → Bytes → Bytes → Leak × Option Bytes
  validate : Bytes → Bytes → Leak × Option S.CK
  blind : S.CK → Bytes → Bytes → Bytes → Leak × Option (Bytes × S.St)
  finalize : S.St → Bytes → Leak × Option (List Bytes)
  gen_law : (S.seed.bind fun s => (S.keyGen s).eval O) = (bytes nGen).map gen
  eval_law : ∀ k t r, (S.blindEval k t r).eval O = (bytes nEval).map (eval k t r)
  validate_law : ∀ pk r, (S.validate pk (some r)).eval O = PMF.pure (validate pk r)
  blind_law : ∀ k t x, (S.blind k t [x]).eval O = (bytes nBlind).map (blind k t x)
  finalize_law : ∀ st r, ((S.finalize st r).eval O).map Prod.fst = PMF.pure (finalize st r)
  eval_short : ∀ k t r c, ∀ o ∈ (eval k t r c).2, o.length < 2 ^ 20
  blind_short : ∀ k t x c, ∀ o ∈ (blind k t x c).2, o.1.length < 2 ^ 20
  finalize_short : ∀ st r, ∀ o ∈ (finalize st r).2, ∀ y ∈ o, y.length < 2 ^ 20

namespace Coins
variable (c : Coins S 𝒪) (hard : Stretch → Bytes → Bytes → Bytes)

/-- The bytes that a call takes from the tape. -/
def need : Call S.CK S.St S.SK → ℕ
  | .rand n => n
  | .oprf .gen => c.nGen
  | .oprf (.evaluate ..) => c.nEval
  | .oprf (.blind ..) => c.nBlind
  | _ => 0

/-- The answer to a call, given its bytes and the leakage so far. -/
def call : ∀ q : Call S.CK S.St S.SK, Bytes → List Leak → q.Ans × List Leak
  | .block s, _, l => (𝒪 (domain ++ s), l)
  | .rand _, r, l => (r, l)
  | .hard k salt y, _, l => (hard k salt y, l)
  | .oprf .gen, r, l => ((c.gen r).2.map fun k => (k.1, k.2, S.ref k.1), (c.gen r).1 :: l)
  | .oprf (.corrupt k), _, l => (S.secret k, l)
  | .oprf (.evaluate k t b), r, l => ((c.eval k t b r).2, (c.eval k t b r).1 :: l)
  | .oprf (.validate pk b), _, l => ((c.validate pk b).2, (c.validate pk b).1 :: l)
  | .oprf (.blind k t x), r, l => ((c.blind k t x r).2, (c.blind k t x r).1 :: l)
  | .oprf (.finalize st b), _, l => ((c.finalize st b).2.bind List.head?, (c.finalize st b).1 :: l)

abbrev ans := onTape c.need (c.call hard)

theorem const_map {α β} (p : PMF α) (b : β) : p.map (fun _ => b) = PMF.pure b := PMF.map_const p b

/-- A string as a vector, if it fits. -/
def buf (b : Bytes) : Buf := (Code.vec b).getD (alloc.vec.Vec.new U8)

/-- The host. `shape` describes the keys. -/
def host (shape : Bytes → Option host.Shape) : host.Host (Bytes × List Leak) S.CK S.St S.SK where
  rand h n := .ok (Prod.map (fun r => .Ok (buf r)) id (c.ans hard (.rand n.val) h))
  hard h k salt y := .ok (Prod.map (fun r => .Ok (buf r)) id (c.ans hard (.hard (stretchV k) (sV salt) (sV y)) h))
  shape _ kref := .ok (shape (sV kref))
  blind h k t x := .ok (Prod.map (Option.map (Prod.map buf id)) id (c.ans hard (.oprf (.blind k (sV t) (sV x))) h))
  finalize h st b := .ok (Prod.map (Option.map buf) id (c.ans hard (.oprf (.finalize st (sV b))) h))
  evaluate h k t b := .ok (Prod.map (Option.map buf) id (c.ans hard (.oprf (.evaluate k (sV t) (sV b))) h))

end Coins
end Sylvanite.Impl.Pw
