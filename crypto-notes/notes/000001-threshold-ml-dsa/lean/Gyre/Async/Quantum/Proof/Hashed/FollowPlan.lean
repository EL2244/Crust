import Gyre.Async.Proof.Keys.TrueKey
import Gyre.Async.Quantum.Proof.Hashed.FollowMove
import Gyre.Async.Quantum.Proof.Hashed.LiftPlan
import Gyre.Async.Quantum.Proof.Hashed.Opens
import Gyre.Async.Quantum.Proof.Hashed.Sides
open Gyre.Async.Coupling Common
noncomputable section
namespace Gyre.Async.Hashed
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L}
instance (S : Scene L) : Follow.Stubs S.O where
  names z := by
    simp only [Scene.O, opn, openStub, Follow.bareOf]
    split_ifs <;> rfl
  part z a := by
    simp only [Scene.O, opn, openStub]
    split_ifs <;> rfl
namespace Pairing
variable (Z : Pairing I)
def sh : Follow.Sh Fq (V L) ℕ := ⟨Digests.mv Z.S.q Z.S.t, Z.E.move Z.ω Z.Δ⟩
abbrev O : Opn ℕ (V L) := Z.sh.opn Z.S.O
abbrev dig : Digs ℕ (V L) := digs Z.S.p Z.g Z.g'
abbrev σ (k : ℕ) : State ℕ (V L) := (Z.S.at' k).1
abbrev σ' (k : ℕ) : State ℕ (V L) := Z.sh.state (Z.σ k)
abbrev j (k : ℕ) : ℕ := (Z.S.acts k).length
abbrev own (σ : State ℕ (V L)) (circ : Circ Fq (V L) ℕ) : Ctx Fq (V L) ℕ :=
  Hashed.own Z.S.p Z.S.u Z.g Z.τ Z.ω'.τ' Z.ω'.π σ circ
def circ (m : Rec L) (σ : State ℕ (V L)) (x : Proc ℕ (V L)) : Async.Local ℕ (V L) → Circ Fq (V L) ℕ
  | .arith a => let c := Z.own σ (Z.S.p.circuit Z.S.u Z.S.H)
    m.circ Z.S.u c a.sid (mine c σ x a.sid) (Z.S.p.lag a.sid (((x.joinedAt a.sid).map Prod.fst).getD 0))
      (a matches .toKings _ .coms)
  | _ => Z.S.p.circuit Z.S.u Z.S.H
abbrev go (m : Rec L) (σ : State ℕ (V L)) (y : Act ℕ (V L) × Way (V L)) : Option (State ℕ (V L)) :=
  move Z.S.p Z.τ (Z.S.p.open Z.ω'.ς) (play Z.S.p Z.S.u Z.S.H Z.g Z.g' Z.τ Z.ω'.τ' Z.ω'.π m y.2) y.1 σ
def τt (x : Place (V L)) : V L := if Luck.IsChain x then Z.S.τN x else Z.ω'.τ x
abbrev tag (circ : Circ Fq (V L) ℕ) : Ctx Fq (V L) ℕ := Z.S.q.own Z.S.u Z.τt Z.ω'.τ' Z.S.υN Z.ω'.π circ
structure Base : Prop where
  ok : Z.Ok
  lifted : Z.S.Lifted
  real : ∀ k ≤ Z.n, (realAt Z.E Z.ω Z.a (Z.j k)).st = Z.S.N (Z.σ k)
  on : ∀ k ≤ Z.n, OnRun Z.E Z.ω Z.ω' (Z.S.N (Z.σ k)) (Z.S.N Z.S.last) (made Z.E Z.ω Z.a Z.m) Z.Δ
  rel : ∀ j ≤ Z.m, Coupling.Rel Z.E Z.ω Z.ω' Z.Δ Z.a j
  single : Opening.Single Z.S.p Z.S.D
  placed : ∀ k ≤ Z.n, ∀ x ∈ (Z.σ k).procs, Follow.Placed x
  capped : ∀ k, Z.S.p.Capped (Z.σ k)
  filled : ∀ k ≤ Z.n, ∀ x ∈ (Z.σ k).procs, ∀ s st run j pf, run ≠ 1 →
    .proofHeld s st run j pf ∈ x.mem ∨ .proved s st run j pf ∈ x.mem → fill Z.S.p Z.S.e s st j pf.hashes = pf.hashes
structure Mirror (c c' : Ctx Fq (V L) ℕ) (x x' : Proc ℕ (V L)) (b b' : Async.Local ℕ (V L)) : Prop where
  tested : ∃ w : _ → Leaf ℕ (V L), tested c' x' b' = (tested c x b).map (fun z => (z.1, z.2.1, z.2.2.1, z.2.2.2.1, w z)) ∧
    ∀ z ∈ tested c x b, let lf := z.2.2.2.2; { w z with part := lf.part } = lf ∧
      (lf.sid = z.1 ∧ lf.b = z.2.2.1.b ∧ lf.i = z.2.1 ∧ lf.l = z.2.2.2.1 → w z = Z.sh.m.leaf lf)
  stubs : stubs x' b' = stubs x b ∧ ∀ z ∈ stubs x b, ¬ Z.sh.m.At z.1 z.2.1 z.2.2.2.1
  summed : summed c' x' b' = summed c x b
  keyed : ∀ way, guard c x way Z.S.dig b → keyed c' x' b' = (keyed c x b).map fun z =>
    (z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, Z.sh.m.k0 z.1 z.2.2.1.b z.2.1 z.2.2.2.1 z.2.2.2.2.2)
  trees : ∀ way, guard c x way Z.S.dig b → trees c' x' b' = (trees c x b).map fun (s, n, i, l, r) => (s, n, i, l, r.map Z.sh.m.leaf)
  sums : sums c' x' Z.dig b' = sums c x Z.S.dig b
  vecs : vecs c' x' b' = (vecs c x b).map fun (s, st, j, k, e) => (s, st, j, k, Z.sh.μ.entry s st j k e)
end Pairing
def Pairing.Acts (Z : Pairing I) (k : ℕ) (y : Act ℕ (V L) × Way (V L)) (pid : ℕ) (x : Proc ℕ (V L))
    (b : Async.Local ℕ (V L)) : Prop :=
  Z.S.l[k]? = some y ∧ named Z.S.p Z.S.τ Z.S.ς (Z.σ k) y.1 = some (.loc pid b) ∧ (Z.σ k).running pid = some x
def Makes : Async.Local ℕ (V L) → Prop | .deal (.deal ..) | .arith (.mulSend ..) => True | _ => False
variable (L)
def Mirrors : Prop := ∀ (I : Idx L) (Z : Pairing I), Z.Base → ∀ k y pid x b σ m, Z.Acts k y pid x b → ¬ Makes b →
  Z.Mirror Z.S.mid (Z.own σ (Z.circ m σ (Z.sh.proc x) (Z.sh.local x b))) x (Z.sh.proc x) b (Z.sh.local x b)
def Fitted : Prop := ∀ (I : Idx L) (Z : Pairing I), Z.Base → (∀ σ circ, Sound (Z.own σ circ) Z.dig Z.O) ∧
  ∀ k y pid x b b' σ m, Z.Acts k y pid x b → let c' := Z.own σ (Z.circ m σ (Z.sh.proc x) b'); let x' := Z.sh.proc x
    Z.Mirror Z.S.mid c' x x' b b' → (∀ a, (∀ s n ks N, a ≠ .deal s n ks N) → (b' = .deal a ↔ b = .deal a)) →
    ((∃ a, b' = .deal a) ↔ ∃ a, b = .deal a) →
    (∀ s keys H z l, .dealt s keys H ∈ x'.mem → x'.joinedAt s = some z → l ∈ s.members → l ≠ z.1 →
      rootOf (Z.O.hd H) l = c'.mkRoot s z.1 H.prev H.N l (Ctx.keyOf keys l) (c'.mkItem s z.1 H.prev H.N keys z.2 l)) →
    (guard c' x' y.2 Z.dig b' ↔ guard Z.S.c x y.2 Z.S.dig b) ∧ Fit c' x' y.2 Z.dig Z.O b'
def Seen : Prop := ∀ (I : Idx L) (Z : Pairing I), Z.Base → ∀ k ≤ Z.n, ∀ σ,
  see Z.S.p Z.dig (Z.own σ (Z.S.p.circuit Z.S.u Z.S.H)) (Z.σ' k) = see Z.S.p Z.S.dig Z.S.c (Z.σ k)
def Tracks : Prop := ∀ (I : Idx L) (Z : Pairing I), Z.Ok → Z.Base ∧ (∀ k ≤ Z.n, (Z.at' k).1.σ = Z.σ' k) ∧
  ∀ k y pid x b, Z.Acts k y pid x b → ∃ b', named Z.S.p Z.τ (Z.S.p.open Z.ω'.ς) (Z.σ' k) y.1 = some (.loc pid b') ∧
    let c' := Z.own (Z.σ' k) (Z.circ (Z.at' k).1 (Z.σ' k) (Z.sh.proc x) b')
    Z.Mirror Z.S.mid c' x (Z.sh.proc x) b b' ∧ (guard c' (Z.sh.proc x) y.2 Z.dig b' ↔ guard Z.S.c x y.2 Z.S.dig b) ∧
      (Changed b' ↔ Changed b)
end Gyre.Async.Hashed
