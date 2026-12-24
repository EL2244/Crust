import Digest.Ring
import Refine.Aggregate.Proof.Abs
import Refine.Aggregate.Proof.Load.Spec
import Refine.Aggregate.Statement.Systems
open Aggregate.Reader aggregate_verify

namespace Refine.Aggregate.Load.Mod
open Aeneas Aeneas.Std Aggregate.Iop Aggregate.Iop.Mod.Scheme Aggregate.Iop.Fidelity aggregate_verify
open Refine.Aggregate (u8s)
open Refine.Aggregate.Load (Made Siblings)

def Pinned [aggregate_verify.Ext] (F : Fixed Nw) (file : ℕ → List UInt8) (p : pins.SystemPin) : Prop :=
  (∃ x ∈ table, PinOk F x p) ∧ Unpacks file p

def FirstStmt : Prop :=
  ∀ [aggregate_verify.Ext] (F : Fixed Nw) (file : ℕ → List UInt8), (∀ b L, Tie.read (file b.val) = some L → F.Ms b = Tie.mats L) →
    (∀ p t, Made (Pinned F file) p t →
      ∃ kind, t.2.val.head? = some (some kind) ∧ SysOk F (byte p.class) t.1 kind.val) ∧
    ∀ p, Pinned F file p → (∃ r, systems.decode p = .ok r) ∧
      ∀ q w, Made (Pinned F file) q w → Siblings p q → ∃ r, systems.decode_sharing p w.1 = .ok r

end Refine.Aggregate.Load.Mod
