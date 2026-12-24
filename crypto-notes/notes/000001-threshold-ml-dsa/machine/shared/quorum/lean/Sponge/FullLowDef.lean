import Sponge.Sha
import Small.TopDef
/-! The callees of the program in which ML-KEM asks oracles. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
open KCode.Ora (asks asking)

def ks : Nat := key "kem_sha"
def ka : Nat := key "kem_ask"
def k3 : Nat := key (hasher .shake128 3).head.name
variable (D : Data) (vec : Proc → Option (Fn × (Dyn → Processor.K Unit))) (S : Source)
def Data.cfg5 : Cfg := { D.cfg vec with gap := D.gap ++ [(ka, 16)] }
/-- The lowered texts of kem_sha and kem_ask on oracles. -/
def Data.shaFn : Option Fn := fnOf (D.cfg5 vec) KCode.Ora.kem_sha
def Data.askFn : Option Fn := fnOf (D.cfg5 vec) KCode.Ora.kem_ask
def Data.callee5 (f : Nat) : Option Callee :=
  if f = ks then (D.shaFn vec).map .proc else if f = ka then (D.askFn vec).map .proc else if f = k3 then some (.hook .shake128 3) else
  if (D.hook f).isNone ∧ (S.H.lookup f).isSome then none else D.callee vec S f
/-- For the lowering only: hooks need no room and no depth. -/
def Data.tbl5 (f : Nat) : Option Info :=
  if f = ka then some ⟨0, 192, 1, 0, false⟩ else if f = k3 ∨ (D.hook f).isSome then some ⟨0, 0, 0, 0, false⟩ else D.tbl f
structure Data.FullOk : Prop where
  look : S.L.lookup ks = some KCode.kem_sha ∧ S.E.lookup ks = none ∧ S.H.lookup ks = none
  free : D.hook k3 = none ∧ D.tbl k3 = none ∧ D.hook ka = none ∧ D.tbl ka = none ∧ D.gap.lookup ka = none
  two : ∀ d ∈ [Dom.shake128, .shake256], ∃ a, D.hook (key (hasher d 2).head.name) = some (a, d, 2)
  entry : ∀ x ∈ S.E, S.H.lookup x.1 = none
  outs : ∀ k ≤ 3, S.H.lookup k = none
  outer : ∀ x ∈ S.E ++ S.L, S.H.lookup x.1 = none → x.1 ≠ ks → ∀ q ∈ x.2.body.direct, S.H.lookup (key q.head.name) = none
  plain : D.shaFn vec = D.shaFn (fun _ => none) ∧ D.askFn vec = D.askFn (fun _ => none) ∧
    fnOf (D.cfg vec) KCode.kem_sha = fnOf (D.cfg fun _ => none) KCode.kem_sha
  same : ∀ x ∈ S.L, x.1 ≠ ks → (vec (asking x.2)).map (·.1) = (vec x.2).map (·.1)
  sha : ∃ q i, D.shaFn vec = some q ∧ D.tbl ks = some i ∧ ranked D.tbl5 i q = true
  ask : ∃ q, D.askFn vec = some q ∧ ranked D.tbl5 ⟨0, 192, 1, 0, false⟩ q = true
end Small
