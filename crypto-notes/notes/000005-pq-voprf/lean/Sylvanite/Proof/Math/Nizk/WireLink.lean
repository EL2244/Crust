import Sylvanite.Spec.Lemmas.Math.Nizk.WireLink
import Sylvanite.Proof.Math.Nizk.ClientNum
import Sylvanite.Proof.Math.Nizk.Key
import Sylvanite.Proof.Math.Protocol.Bytes.Proofs
/-!
The proof systems of a suite on words and byte strings: the verifiers and provers on words agree with the typed proof
systems run on the view of one oracle on byte strings.
-/
open ENNReal
namespace Sylvanite.Nizk
variable {St Ctx Wit Coins Msg Part Leaf : Type} [Countable St] [Countable Msg] [Countable Leaf]
  {B : ℕ} [NeZero B]

namespace Wire
variable {w : Wire St Msg Leaf} (hw : w.Inj) (O : List Byte → Block)

def simVal : Merkle.Sim (Comp (Q St Msg Leaf Digest) (Ans St Msg Leaf Digest (Raw B))) Id where
  rel x y := x.val ((bridge hw B).typedFn O) = some y.run
  pure _ := rfl
  bind h1 h2 := by rw [Comp.val_bind, h1]; exact h2 _

theorem rel_val : Oracle.Rel (simVal hw O) romOracle (w.oracle B O) := ⟨fun _ => rfl, fun _ => rfl⟩

variable (P : Iop St Wit Coins Msg Part Leaf (Raw B))

theorem val_verify (st π) : (P.verify romOracle st π).val ((bridge hw B).typedFn O) =
    some (P.verify (m := Id) (w.oracle B O) st π) := (rel_val hw O).verify P st π

theorem val_prove (st x c) : (P.prove romOracle st x c).val ((bridge hw B).typedFn O) =
    some (P.prove (m := Id) (w.oracle B O) st x c) := (rel_val hw O).prove P st x c

end Wire

namespace Codec
variable {c : Codec St Msg Leaf Part} {l : ℕ} (h : c.Ok l) (O : List Byte → Block)

/-- The verifier on words accepts exactly the words of the proofs that the game accepts. -/
theorem Ok.sys_verify [Fintype Coins] [Nonempty Coins] {W Mask : Type}
    (P : Iop (St × Ctx) Wit Coins Msg Part Leaf (Raw B)) (hn : P.n = c.n)
    (tab : St → Ctx → W → Mask → Wit) (st ctx) {ws : List Word} (hl : ws.length < 2 ^ 64) :
    c.verify (P.comap (·, ctx)) O st ws = true ↔ ∃ π, ws = c.words π ∧
      ((P.toSys Digest tab).verify st ctx π).val ((Wire.bridge h.inj B).typedFn O) = some true := by
  rw [h.verify_iff _ O st hl]
  refine exists_congr fun π => and_congr_right fun e => ?_
  have := (h.wf_of_short (e ▸ hl)).len.trans hn.symm
  change _ ↔ Comp.val _ (if π.msgs.length = P.n then _ else _) = _
  rw [if_pos this, Wire.val_verify h.inj, Option.some_inj]

/-- The prover on words outputs the words of the game's proof. -/
theorem Ok.sys_prove (P : Iop St Wit Coins Msg Part Leaf (Raw B)) (st x k)
    (hwf : ∀ π, (P.prove (m := Id) (c.oracle B O) st x k).run = some π → c.Wf l π) :
    c.prove P O st x k =
      ((P.prove romOracle st x k).val ((Wire.bridge h.inj B).typedFn O)).join.map c.words := by
  rw [Wire.val_prove h.inj, Option.join_some, Codec.prove]
  cases e : P.prove (m := Id) (c.oracle B O) st x k with
  | none => rfl
  | some π => exact congrArg some (h.words_eq (hwf π e)).symm

end Codec

end Sylvanite.Nizk

namespace Sylvanite.Consts
open Nizk Params
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (h : C.Fits) (f : ProofFits c k) (O : List Byte → Block)

open Classical in
theorem cl_verify_iff (st key) {ws : List Word} (hl : ws.length < 2 ^ 64) :
    (C.clCodec c).verify ((c.tail C.hashes).iop.comap (·, key)) O st ws = true ↔
      ∃ π, ws = (C.clCodec c).words π ∧ ((proofs C.hashes c k).cl.verify st key π).val
        ((proofBytes h f).cl.typedFn O) = some true :=
  haveI := countable_of_st (fun _ => rfl) (stCl_inj h)
  haveI : NeZero c.B := ⟨f.Bc⟩
  (clCodec_ok h f).sys_verify O _ rfl _ st key hl

open Classical in
theorem pk_verify_iff (pk A) {ws : List Word} (hl : ws.length < 2 ^ 64) :
    (C.pkCodec k).verify ((k.tail C.hashes).iop.comap (·, A)) O pk ws = true ↔
      ∃ π, ws = (proofBytes h f).w π ∧ ((proofs C.hashes c k).pk.verify pk A π).val
        ((proofBytes h f).pk.typedFn O) = some true :=
  haveI := countable_of_st (fun _ => rfl) (stPk_inj h)
  haveI : NeZero k.B := ⟨f.Bk⟩
  (pkCodec_ok h f).sys_verify O _ rfl _ pk A hl

open Classical in
theorem cl_prove_eq (st key w y r) :
    (C.clCodec c).prove ((c.tail C.hashes).iop.comap (·, key)) O st (c.tab w y) r =
      (((proofs C.hashes c k).proveCl st key w y r).val
        ((proofBytes h f).cl.typedFn O)).join.map (C.clCodec c).words :=
  haveI := countable_of_st (fun _ => rfl) (stCl_inj h)
  haveI : NeZero c.B := ⟨f.Bc⟩
  (clCodec_ok h f).sys_prove O _ st _ r fun _ => Codec.wf_of_prove rfl le_rfl
    (fun _ _ e => (Sampler.run_queries e).2.2)
    (fun st W r => TailA.msg_isSome (c.tail C.hashes) rfl c.bits (st, key) W r) _

open Classical in
theorem pk_prove_eq (pk A w y r) :
    (C.pkCodec k).prove ((k.tail C.hashes).iop.comap (·, A)) O pk (k.table w y) r =
      (((proofs C.hashes c k).provePk pk A w y r).val
        ((proofBytes h f).pk.typedFn O)).join.map (proofBytes h f).w :=
  haveI := countable_of_st (fun _ => rfl) (stPk_inj h)
  haveI : NeZero k.B := ⟨f.Bk⟩
  (pkCodec_ok h f).sys_prove O _ pk _ r fun _ => Codec.wf_of_prove rfl le_rfl
    (fun _ _ e => (Sampler.run_queries e).2.2)
    (fun st W r => TailB.msg_isSome (k.tail C.hashes) rfl k.bits (st, A) W r) _

end Sylvanite.Consts
