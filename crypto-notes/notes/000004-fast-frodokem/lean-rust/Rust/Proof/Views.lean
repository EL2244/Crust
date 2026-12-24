import Rust.Proof.Math.Defs
import Rust.Spec.Views

/-! The spec functions of the Verus proofs on the crate's own types. -/

set_option linter.unusedVariables false

open Aeneas Aeneas.Std

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

def isArm : fastfrodo.kernels.frodo.Form → Bool
  | .Arm .. => true
  | _ => false

def isX86 : fastfrodo.kernels.frodo.Form → Bool
  | .X86 .. => true
  | _ => false

def spec_stride (form : fastfrodo.kernels.frodo.Form) (n : Nat) : Nat :=
  match form with
  | (.X86 _ _ _ _ _) => (if n = 640 then 1472 else if n = 976 then 2112 else 2752)
  | (.Arm _ _) => 168 * spec_blocks n

def spec_lanes (form : fastfrodo.kernels.frodo.Form) : Nat :=
  match form with
  | (.X86 _ _ shake _ _) => shake_lanes (vShakeRows shake)
  | (.Arm _ squeeze) => squeeze_lanes (vSqueeze squeeze)

def spec_batch (form : fastfrodo.kernels.frodo.Form) : Nat :=
  match form with
  | (.X86 _ rows _ _ _) => (if spec_lanes form = 8 ∨ (vRowsForm rows) ≠ RowsForm.Avx2 then 8 else 4)
  | (.Arm _ squeeze) => (if (vSqueeze squeeze) = Squeeze.Two then 16 else if (vSqueeze squeeze) = Squeeze.Three then 12 else 24)

def Heap.view (self : fastfrodo.frodo.buf.Heap) : Seq u8 :=
  by8 (held self)

def Generator.wf (self : fastfrodo.frodo.product.Generator) (set : ParamSet) : Prop :=
  (by8 self.schedule.val) = (if set.prg = Prg.Aes then schedule_128 (by8 self.seed.val) else zero_bytes 176)

def PublicKey.wf (self : fastfrodo.frodo.kem.PublicKey) : Prop :=
  let p : Params := params (vParamSet self.set)
  Seq.len (by8 self.pk.val) = pk_len p ∧ Seq.take (by8 self.pkh.val) ((p.len_sec / 8 : Nat) : Int) = shake p (by8 self.pk.val) p.len_sec ∧ Seq.skip (by8 self.pkh.val) ((p.len_sec / 8 : Nat) : Int) = zero_bytes (asNat (32 - ((p.len_sec / 8 : Nat) : Int))) ∧ Seq.len (by8 self.bt.val) = 16 * p.n ∧ all_reduced p (by8 self.bt.val) ∧ mat p (by8 self.bt.val) 8 p.n = transpose (unpack p (Seq.skip (by8 self.pk.val) 16) p.n 8) ∧ (by8 self.generator.seed.val) = Seq.take (by8 self.pk.val) 16 ∧ Generator.wf self.generator (vParamSet self.set)

def SecretKey.spec_seed (self : fastfrodo.frodo.kem.SecretKey) : Option (Seq u8) :=
  if self.seed_form_len.val = 0 then none else some (Seq.take (by8 self.seed.b.val) (seed_len (params (vParamSet self.public.set)) : Int))

def SecretKey.wf (self : fastfrodo.frodo.kem.SecretKey) : Prop :=
  let p : Params := params (vParamSet self.public.set)
  let t4 : Seq u8 × Seq u8 × Seq u8 × Seq u8 := sk_parts p (Heap.view self.sk)
  let pk : Seq u8 := t4.2.1
  let pkh : Seq u8 := t4.2.2.2
  PublicKey.wf self.public ∧ is_loadable p (Heap.view self.sk) ∧ (by8 self.public.pk.val) = pk ∧ (match SecretKey.spec_seed self with
  | (.some seed) => self.seed_form_len.val = seed_len p + p.len_sec / 8 ∧ Seq.take (by8 self.seed.b.val) (self.seed_form_len.val : Int) = Seq.add seed pkh ∧ keygen p seed = (pk, Heap.view self.sk)
  | _ => true = true)

def SecretKey.spec_public (self : fastfrodo.frodo.kem.SecretKey) : fastfrodo.frodo.kem.PublicKey :=
  self.public

def PublicKey.spec_set (self : fastfrodo.frodo.kem.PublicKey) : ParamSet :=
  (vParamSet self.set)

def SecretKey.spec_bytes (self : fastfrodo.frodo.kem.SecretKey) : Seq u8 :=
  Heap.view self.sk

def PublicKey.spec_bytes (self : fastfrodo.frodo.kem.PublicKey) : Seq u8 :=
  (by8 self.pk.val)

def SharedSecret.spec_bytes (self : fastfrodo.frodo.SharedSecret) : Seq u8 :=
  Heap.view self

def spec_lead (form : fastfrodo.kernels.frodo.Form) (n : Nat) : Nat :=
  match form with
  | (.X86 _ _ _ _ _) => (if n = 976 then 32 else 0)
  | (.Arm _ _) => 32 * n + 256

def rows_spec_scratch_len (form : fastfrodo.kernels.frodo.Form) (n : Nat) : Nat :=
  spec_lead form n + spec_batch form * spec_stride form n

def product_spec_scratch_len (form : fastfrodo.kernels.frodo.Form) (set : ParamSet) : Nat :=
  let n : Nat := (params set).n
  match (set.prg, form) with
  | (.Shake, _) => rows_spec_scratch_len form n
  | (.Aes, (.X86 _ _ _ _ _)) => 30976 + 16 * n
  | (.Aes, (.Arm _ _)) => 32 * n + 256

def ready (form : fastfrodo.kernels.frodo.Form) (scratch s : Seq u8) (n : Nat) : Prop :=
  match form with
  | (.X86 _ _ _ _ _) => true = true
  | (.Arm layout _) => Seq.len scratch ≥ 32 * n + 256 ∧ holds_operand (vLayout layout) (Seq.take scratch ((32 * n + 256 : Nat) : Int)) s n

def spec_product_len (form : fastfrodo.kernels.frodo.Form) (set : ParamSet) : Nat :=
  if set.prg = Prg.Aes ∧ isArm form = true then 128 else 16 * (params set).n

def tiled (form : fastfrodo.kernels.frodo.Form) : Prop :=
  isArm form = true

def Choice.as_bool (self : fastfrodo.ct.Choice) : Prop :=
  self.val ≠ 0

def SecretBytes.view {N : Std.Usize} (self : fastfrodo.secret.SecretBytes N) : Seq u8 :=
  (by8 self.val)

instance (form : fastfrodo.kernels.frodo.Form) : Decidable (tiled form) := by unfold tiled; infer_instance

attribute [vdef] isArm isX86 spec_stride spec_lanes spec_batch Heap.view Generator.wf PublicKey.wf SecretKey.spec_seed SecretKey.wf SecretKey.spec_public PublicKey.spec_set SecretKey.spec_bytes PublicKey.spec_bytes SharedSecret.spec_bytes spec_lead rows_spec_scratch_len product_spec_scratch_len ready spec_product_len tiled Choice.as_bool SecretBytes.view
attribute [vd] isArm
attribute [vd] isX86
attribute [vd] spec_stride
attribute [vd] spec_lanes
attribute [vd] spec_batch
attribute [vd] Heap.view
attribute [vd] Generator.wf
attribute [vd] PublicKey.wf
attribute [vd] SecretKey.spec_seed
attribute [vd] SecretKey.wf
attribute [vd] SecretKey.spec_public
attribute [vd] PublicKey.spec_set
attribute [vd] SecretKey.spec_bytes
attribute [vd] PublicKey.spec_bytes
attribute [vd] SharedSecret.spec_bytes
attribute [vd] spec_lead
attribute [vd] rows_spec_scratch_len
attribute [vd] product_spec_scratch_len
attribute [vd] ready
attribute [vd] spec_product_len
attribute [vd] tiled
attribute [vd] Choice.as_bool
attribute [vd] SecretBytes.view

end FrodoAsm.Verus.Kem
