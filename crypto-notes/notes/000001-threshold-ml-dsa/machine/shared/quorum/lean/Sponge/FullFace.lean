import Sponge.FullDef
import Sponge.FullLowDef
import Sponge.MixDef
import Sponge.Lump
/-! The callees of the program in which ML-KEM asks oracles, the steps with lumps, and what the parts of the proof give. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir KCode.Ora
variable (D : Data) (vec : Proc → Option (Fn × (Dyn → Processor.K Unit))) (S : Source) (k : Nat)

/-- The hash functions alone. -/
def Source.core : Source := ⟨[], [], S.H⟩
def Data.frags5 (f : Nat) : Option Frag := if f = ks then none else
  match D.callee5 vec S f with
  | some (.proc q) => D.frag f q
  | _ => none
/-- The steps of N; a call of a hash function as one step with its event and its leakage; and any step for a call of SHAKE128 that Few
excludes. -/
def lump5 (N : Next) : Next := fun s n l s' => N s n l s' ∨ ∃ d p o, ∃ ws : List (List Nat), l = .hash d p o :: ws.map .leak ∧
  (Steps N n s (ws.map .leak) s' ∨ d = .shake128 ∧ p.length ≠ 3 ∧ 168 ≤ p.sum)
/-- The code of kem_sha over π as one lump, with the leakage g base. -/
def ShaRuns (g : Nat → Nat → Nat → Nat → Processor.K Unit) : Prop :=
  ∀ (π : Sponge.St → Sponge.St) (c : Call) s0 ins (N F : Next), c.Ready s0 ins → c.T = D.T → c.I = D.imageOn k →
    Covers { c with I := D.imageAt k, ideal := true } N → (∀ i, D.tbl kf = some i → Permuting π c N F s0.mem i) →
    (∀ n s u s', Steps N n s u s' → noLeak u = [] → (words u).map .leak = u) →
    ∀ q i, D.shaFn vec = some q → D.tbl ks = some i → ∀ d vs fp s t b s', vs.length = q.ps.length → s.var = Ir.bind q.ps vs →
      run (c.env (Sponge.Five.sponge π) (D.callee5 vec S)) d q fp s = some (t, b, s') →
      Runs c (lump5 N) F s0.mem i (fun _ => g c.P.code) false vs fp s t b (some (q.res.val s')) s'

variable (g : Nat → Nat → Nat → Nat → Processor.K Unit)
def Data.outs5 (P : Place) (f : Nat) (ex : Tr) (fp sp ra : Nat) : Processor.K Unit :=
  if f = ks then g P.code fp sp ra else D.outsIn S k P f ex fp sp ra
/-- What the entire call asks of the binary. -/
structure Data.Keyed : Prop where
  perm : D.PermOk S.core k
  three : ∀ x ∈ D.hooks, x.2.2.1 = .shake128 → x.2.2.2 ≠ 3
end Small
