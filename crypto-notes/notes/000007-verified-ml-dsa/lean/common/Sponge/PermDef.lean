import Sponge.Table
import Small.Permute
import Small.TopReal
/-! The permutation in the intermediate form, the data of an image with one more hook, and the leakage. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang Ir Classical

/-- The key of keccak_f. -/
def kf : Nat := key "keccak_f"
/-- The state as a number, low byte first. -/
def number (x : Sponge.St) : Nat := (List.ofFn x).foldr (fun b a => b.val + 256 * a) 0
/-- Adds π x to variable 3 if variable 2 holds x, without events. -/
def permAt (π : Sponge.St → Sponge.St) (x : Sponge.St) : Code :=
  .seq (.ins (.alu .xor 1600 4 (.var 2) (.lit (number x)))) (.seq (.ins (.alu .add 1601 4 (.var 4) (.lit (2 ^ 1600 - 1))))
    (.seq (.ins (.alu .mulh 1601 4 (.var 4) (.lit 2))) (.seq (.ins (.alu .xor 1600 4 (.var 4) (.lit 1)))
      (.seq (.ins (.alu .mul 1600 4 (.var 4) (.lit (number (π x))))) (.ins (.alu .add 1600 3 (.var 3) (.var 4)))))))
/-- The arguments are io, which shows, and the address of the state. -/
noncomputable def permFn (π : Sponge.St → Sponge.St) : Fn where
  ps := [0, 1]
  body := .seq (.ins (.alu .div 64 3 (.var 0) (.lit 1))) (.seq (.ins (.get 200 2 ⟨some 1, none, 0, 0⟩)) (.seq (.ins (.mov 3 (.lit 0)))
    (.seq ((FinSum.univ _).foldr (fun x => .seq (permAt π x)) .skip) (.ins (.put 200 ⟨some 1, none, 0, 0⟩ (.var 3))))))
  res := .lit 0
  gap := 0
  frame := 0
/-- From the 105 events of the table and its result to the three of permFn. -/
def permFlow (d : Dyn) : K Unit := do
  K.rep (fun _ => do let _ ← K.get; pure ()) 105 0; K.put [d.io, 1]; K.put [d.ad.getD 0 0]; K.put [d.ad.getD 0 0]
/-- From the events of permFn to those of the hook at pc. -/
def permLeak (base pc fp sp ra : Nat) : K Unit := do
  let v ← K.get; let a ← K.get; let _ ← K.get
  K.put []; K.put ((base + pc) :: ra :: fp :: sp :: v.headD 0 :: a)

variable (D : Data) (S : Source) (π : Sponge.St → Sponge.St)
noncomputable def Data.cfgOn : Cfg := D.cfg fun p => if p = Kp.keccak_f.on π then some (permFn π, permFlow) else none
/-- For the leakage only: no table is read. -/
def Data.cfgFlat : Cfg := D.cfg fun p => if p.head.name = "keccak_f" then some (default, permFlow) else none
noncomputable def Data.hfnOn (f : Nat) : Option Fn := Data.proc (D.cfgOn π) (S.H.map fun x => (x.1, x.2.on π)) f
noncomputable def Data.hcalleeOn (f : Nat) : Option Callee := (D.hfnOn S π f).map .proc
/-- The image with a hook at k besides, and with this hook alone. Only the place of this hook counts. -/
def Data.imageOn (k : Nat) : Image := { D.image with hooks := D.image.hooks ++ [(k, .shake256, 0)] }
def Data.imageAt (k : Nat) : Image := { D.image with hooks := [(k, .shake256, 0)] }
/-- keccak_f stands at k, alone, and only the hash functions call it. -/
structure Data.PermOk (k : Nat) : Prop where
  look : S.H.lookup kf = some Kp.keccak_f
  outer : S.E.lookup kf = none ∧ S.L.lookup kf = none
  place : ∃ i, D.tbl kf = some i ∧ i.at_ = k ∧ 16 ≤ i.room ∧ 1 ≤ i.cost ∧ k < D.image.bytes.length
  fns : ∀ f i, D.tbl f = some i → f ≠ kf → i.at_ ≠ k
  gates : ∀ g ∈ D.gates, D.off g.2.part ≠ k
  parts : ∀ j n v, D.parts[j]? = some (n, v) → k ≤ D.off j ∨ D.off j + n ≤ k + D.T.span
/-- What the code of d shows, as Data.sponge, with the hook at k in the place of keccak_f. -/
def Data.spongeOn (k : Nat) (d : Dom) (l : List Nat) : List (List Nat) :=
  let n := (l.length - 5) / 2 - 1
  let p := hasher d n
  let f := key p.head.name
  let base := l.getD 0 0 - (D.hook f).elim 0 (·.1)
  let (ad, lens) := ((List.range (n + 1)).map fun j => l.getD (5 + 2 * j) 0, (List.range (n + 1)).map fun j => l.getD (6 + 2 * j) 0)
  let T := (fnFlow D.cfgFlat (p.with flat) ⟨base, l.getD 4 0, l.getD 2 0, ad⟩ fun _ => .done).comp
    (leaks D.T base (fun f => if f = kf then none else (D.hfn S f).bind (D.frag f)) (fun _ => permLeak base k)
      (((D.tbl f).elim 0 (·.deep)) + 1) f (l.getD 2 0) (l.getD 3 0) (l.getD 1 0) fun _ => .done)
  words (T.feed (hashLeaksOn d (lens.take n) (lens.getD n 0))).1
/-- The steps of N, with a call of a hash function as one step that has the events of the oracle. -/
def lump (N : Next) (G : Dom → List Nat → List (List Nat)) : Next := fun s n l s' =>
  N s n l s' ∨ ∃ w d p o, l = [.leak w, .hash d p o] ∧ Steps N n s ((G d w).map .leak) s'
/-- N carries out the permutation at its hook, which has the data i. -/
def Permuting (c : Call) (N : Next) (m0 : Array Nat) (i : Info) : Prop :=
  ∀ (E : Env) dep io a fp s t b s', s.var = Ir.bind [0, 1] [io, a] → run E dep (permFn π) fp s = some (t, b, s') →
    Runs c N m0 i (permLeak c.P.code i.at_) [io, a] fp s t b (some 0) s'
end Small
