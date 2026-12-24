import Gyre.Async.Proof.Digests.Alg
import Gyre.Async.Proof.Digests.Vals
import Gyre.Async.Proof.Keygen.Twin
import Gyre.Async.Quantum.Proof.Hashed.KeepProc
open Gyre.Async.Both.Move
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Follow
open Gyre.Async Gyre.Async.Rename Gyre.Async.Both
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

def bareOf (z : Leaf P A) : Leaf P A := if z.frag = [] then { z with b := z.b.unpair.1 } else z
class Stubs (O : Opn P A) : Prop where
  names : ∀ z, { O.S z with frag := z.frag } = bareOf z
  part : ∀ z a, (O.S { z with part := a }).frag = (O.S z).frag
structure Sh (K A P : Type) [CommRing K] [CommRing A] [Algebra K A] where (m : Mv K A P) (μ : Move₃ K A P)
namespace Sh
variable (T : Sh K A P)
def pf (s : Sid P A) (st : Step) (run j : ℕ) (y : Proof P A) : Proof P A := if run = 1 then T.μ.proof s st j y else y
def stub (ex : Bool) (z : Leaf P A) : Leaf P A := { z with part := (T.m.whole ex (bareOf z)).part }
def pay (ex : Bool) (s : Sid P A) (src dst : ℕ) : Pay P A → Pay P A
  | .deal H k it => .deal H (T.m.key s H.b src dst k) it
  | .answer b D ls => .answer b D (ls.map (T.m.whole ex))
  | .forward j H lf => .forward j H (T.m.whole ex lf)
  | .complaint j b ls => .complaint j b (ls.map (T.stub ex))
  | .help j b k lf => .help j b (T.m.k0 s b j src k) (T.m.whole ex lf)
  | .mulVec st xs salt => .mulVec st (T.μ.entry s st src dst (xs, salt)).1 (T.μ.entry s st src dst (xs, salt)).2
  | .proofEcho st run j y => .proofEcho st run j (T.pf s st run j y)
  | y => y
def fact (x : Proc P A) : Fact P A → Fact P A
  | .made s l y => .made s l (T.pay true s (Mv.position x.party s) l y)
  | .sent s l y => .sent s l (T.pay true s (Mv.position x.party s) l y)
  | .got s h y => .got s h (T.pay (T.m.c.honest s h) s h (Mv.position x.party s) y)
  | .dealt s ks H => .dealt s (T.m.keys s H.b (Mv.position x.party s) ks) H
  | .good s i H k it => .good s i H (T.m.key s H.b i (Mv.position x.party s) k) it
  | .keyed s i H k => .keyed s i H (T.m.k0 s H.b i (Mv.position x.party s) k)
  | .proved s st run j y => .proved s st run j (T.pf s st run j y)
  | .proofEchoed s st run j y => .proofEchoed s st run j (T.pf s st run j y)
  | .proofHeld s st run j y => .proofHeld s st run j (T.pf s st run j y)
  | .endsOn s st run j y => .endsOn s st run j (T.pf s st run j y)
  | .took s st j k D y xs => .took s st j k D y (T.μ.vec s st j k xs)
  | y => T.μ.fact x y
def proc (x : Proc P A) : Proc P A := { x with mem := x.mem.map (T.fact x) }
def msg (q : P) : Msg P A → Msg P A
  | .frame fr => .frame { fr with pay := T.pay true fr.sid fr.src fr.dst fr.pay }
  | y => T.μ.msg q y
def state (σ : State P A) : State P A :=
  { σ with procs := σ.procs.map T.proc, net := σ.net.map fun y => { y with x := (y.x.1, T.msg y.p y.x.2) } }
def opn (O : Opn P A) : Opn P A :=
  ⟨fun r => (O.G r).map T.m.leaf, fun s st j k e => T.μ.entry s st j k (O.V s st j k e), O.S⟩
def «local» (x : Proc P A) : Local P A → Local P A
  | .deal (.deal s b ks N) => .deal (.deal s b (T.m.keys s b (Mv.position x.party s) ks) N)
  | .send s l y => .send s l (T.pay true s (Mv.position x.party s) l y)
  | b => T.μ.toMove₂.act x b
end Sh
def Placed (x : Proc P A) : Prop := ∀ s l y, .made s l y ∈ x.mem ∨ .sent s l y ∈ x.mem ∨ .got s l y ∈ x.mem →
  position x s = Mv.position x.party s

variable {T : Sh K A P} {O : Opn P A}
theorem hd_eq (H : Header P A) : (T.opn O).hd H = onHd T.m.leaf (O.hd H) := by
  simp [Opn.hd, onHd, Sh.opn, Function.comp_def]
theorem stmt_eq (y : Stmt P A) : (T.opn O).stmt y = onStmt T.m.leaf (O.stmt y) := by
  simp only [Opn.stmt, onStmt, List.map_map, Stmt.mk.injEq, true_and]
  refine List.map_congr_left fun o _ => ?_
  cases o <;> simp [onSay, hd_eq]
theorem sts_eq (y : Stmts P A) : (T.opn O).sts y = onSts T.m.leaf (O.sts y) := by
  simp [Opn.sts, onSts, stmt_eq]
theorem dg_eq (y : Digest P A) : (T.opn O).dg y = onDigest T.m.leaf (O.dg y) := by simp [Opn.dg, onDigest, sts_eq]
theorem entry_eq (y : Entry P A) : (T.opn O).entry y = onEntry T.m.leaf (O.entry y) := by
  cases y <;> simp [Opn.entry, onEntry, sts_eq]
theorem signed_eq (y : Signed P A) : (T.opn O).signed y = onSigned T.m.leaf (O.signed y) := by
  cases y <;> simp [Opn.signed, onSigned, stmt_eq]
theorem pub_eq (y : Pub P A) : (T.opn O).pub y = T.m.pub (O.pub y) := by simp [Opn.pub, Mv.pub, sts_eq]
theorem hashes_eq (s st j hs) : (T.opn O).hashes s st j hs = T.μ.hashes s st j (O.hashes s st j hs) := by
  simp [Opn.hashes, Move₂.hashes, List.mapIdx_mapIdx, Sh.opn, Function.comp_def]
theorem check_eq (s st j) (y : Proof P A) : (T.opn O).pf s st 1 j y = onProof T.m.leaf (O.pf s st 1 j y) := by
  simp [Opn.pf, onProof, funext (dg_eq (T := T) (O := O)), Function.comp_def]
theorem pf_eq (s st run j) (y : Proof P A) :
    (T.opn O).pf s st run j (T.pf s st run j y) = T.μ.proof s st j (onProof T.m.leaf (O.pf s st run j y)) := by
  by_cases h : run = 1 <;> simp [Opn.pf, Sh.pf, h, onProof, Move₂.proof, funext (dg_eq (T := T) (O := O)), hashes_eq, Function.comp_def]
theorem pf_two (s st j) (y : Proof P A) :
    (T.opn O).pf s st 2 j y = T.μ.proof s st j (onProof T.m.leaf (O.pf s st 2 j y)) := pf_eq s st 2 j y
theorem whole_names (m : Mv K A P) (ex : Bool) (lf : Leaf P A) : { m.whole ex lf with part := lf.part } = lf := by
  unfold Mv.whole Mv.leaf
  split_ifs <;> rfl
theorem whole_slice (m : Mv K A P) (ex : Bool) (lf : Leaf P A) (xs) :
    m.whole ex { lf with frag := xs } = { m.whole ex lf with frag := xs } := by
  unfold Mv.whole Mv.leaf
  split_ifs <;> rfl
theorem open_names [I : Stubs O] (z) : O.S z = { bareOf z with frag := (O.S z).frag } := by rw [← I.names]
theorem whole_part (m : Mv K A P) (ex : Bool) (lf : Leaf P A) : m.whole ex lf = { lf with part := (m.whole ex lf).part } := by
  unfold Mv.whole Mv.leaf
  split_ifs <;> rfl
theorem stub_eq [I : Stubs O] (ex z) : O.S (T.stub ex z) = T.m.whole ex (O.S z) := by
  have e (a) : bareOf { z with part := a } = { bareOf z with part := a } := by
    unfold bareOf
    split_ifs <;> rfl
  rw [open_names (T.stub ex z), open_names z, whole_slice, Sh.stub, I.part, e, ← whole_part]
theorem pay_eq [Stubs O] (ex s src dst) (y : Pay P A) : (T.opn O).pay s src (T.pay ex s src dst y) =
    T.μ.toMove₂.pay s src dst (T.m.pay ex s src dst (O.pay s src y)) := by
  cases y <;> simp only [Sh.pay, Opn.pay, Mv.pay, onPay, Move₂.pay, hd_eq, stmt_eq, sts_eq, entry_eq, dg_eq, check_eq,
    pf_eq, pf_two, Keep.hd_b]
  simp only [Sh.opn, List.map_map, Function.comp_def, stub_eq]
theorem position_open [Keep.Inj O] (x : Proc P A) : position (T.m.proc (O.proc x)) = position x := by
  funext s
  simp only [position, joinedAt_proc, Keep.joinedAt_proc]
theorem fact_eq [Keep.Inj O] [Stubs O] {x : Proc P A} (h : Placed x) {y} (hy : y ∈ x.mem) : (T.opn O).fact x.party (T.fact x y) =
    T.μ.fact (T.m.proc (O.proc x)) (T.m.fact x.party (O.fact x.party y)) := by
  cases y
  case made s l y => simp only [Sh.fact, Opn.fact, Mv.fact, Move₃.fact, Move₂.fact, pay_eq, position_open, h s l y (.inl hy)]
  case sent s l y =>
    simp only [Sh.fact, Opn.fact, Mv.fact, Move₃.fact, Move₂.fact, pay_eq, position_open, h s l y (.inr (.inl hy))]
  case got s l y =>
    simp only [Sh.fact, Opn.fact, Mv.fact, Move₃.fact, Move₂.fact, pay_eq, position_open, h s l y (.inr (.inr hy))]
  all_goals simp only [Sh.fact, Opn.fact, Mv.fact, Move₃.fact, Move₂.fact, hd_eq, stmt_eq, funext (sts_eq (T := T) (O := O)),
    entry_eq, dg_eq, check_eq, pf_eq, pf_two, signed_eq, pub_eq, position_open, Keep.hd_b, List.map_map, Function.comp_def] <;> rfl
theorem proc_eq [Keep.Inj O] [Stubs O] {x : Proc P A} (h : Placed x) :
    (T.opn O).proc (T.proc x) = T.μ.proc (T.m.proc (O.proc x)) := by
  have e : (x.mem.map (T.fact x)).map ((T.opn O).fact x.party) = ((x.mem.map (O.fact x.party)).map (T.m.fact x.party)).map
      (T.μ.fact (T.m.proc (O.proc x))) := by
    simp only [List.map_map]
    exact List.map_congr_left fun y hy => fact_eq h hy
  exact congrArg₂ (Proc.mk _ _ _) (funext fun w => by
    simp only [Opn.proc, Sh.proc, Mv.proc, List.map_map, Function.comp_def, funext (entry_eq (T := T) (O := O))]) e
theorem msg_eq [Stubs O] (q : P) (y : Msg P A) : (T.opn O).msg (T.msg q y) = T.μ.msg q (T.m.msg (O.msg y)) := by
  cases y <;> simp only [Sh.msg, Opn.msg, Mv.msg, onMsg, Move₃.msg, Move₂.msg, pay_eq, signed_eq]
theorem state_eq [Keep.Inj O] [Stubs O] {σ : State P A} (h : ∀ x ∈ σ.procs, Placed x) :
    (T.opn O).state (T.state σ) = T.μ.state (T.m.state (O.state σ)) := by
  simp only [Opn.state, Sh.state, Move₃.state, Mv.state, List.map_map, Function.comp_def, msg_eq, signed_eq, State.mk.injEq,
    and_true]
  exact List.map_congr_left fun x hx => proc_eq (h x hx)

theorem entry_inj (μ : Move₂ K A P) (s st j k) : Function.Injective (μ.entry s st j k) := by
  rintro ⟨a, n⟩ ⟨b, n'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have e : a = b := by
    unfold Move₂.vec at h1
    split at h1
    · refine List.ext_getElem? fun i => ?_
      have := congrArg (·[i]?) h1
      simp only [List.getElem?_mapIdx] at this
      exact Option.map_injective (add_left_injective _) this
    · exact h1
  subst e
  refine Prod.ext rfl ?_
  dsimp only at h2 ⊢
  split at h2
  exacts [(Equiv.swap _ _).injective h2, h2]
instance [I : Keep.Inj O] : Keep.Inj (T.opn O) :=
  ⟨(List.map_injective_iff.2 leaf_inj).comp I.1, fun s st j k => (entry_inj _ s st j k).comp (I.2 s st j k), I.3⟩
theorem proc_inj [Keep.Inj O] : Function.Injective O.proc := by
  rintro ⟨q, a, b, lg, mem⟩ ⟨q', a', b', lg', mem'⟩ h
  simp only [Opn.proc, Proc.mk.injEq] at h ⊢
  obtain ⟨rfl, rfl, rfl, h1, h2⟩ := h
  exact ⟨rfl, rfl, rfl, funext fun w => List.map_injective_iff.2 Keep.entry_inj (congrFun h1 w),
    List.map_injective_iff.2 (Keep.fact_inj q) h2⟩
theorem state_inj [Keep.Inj O] : Function.Injective O.state := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [Opn.state, State.mk.injEq] at h ⊢
  refine ⟨List.map_injective_iff.2 proc_inj h.1, List.map_injective_iff.2 (fun y y' e => ?_) h.2.1,
    List.map_injective_iff.2 (fun y y' e => ?_) h.2.2⟩
  · obtain ⟨_, _, _, _⟩ := y
    obtain ⟨_, _, _, _⟩ := y'
    simp only [Ev.mk.injEq, Prod.mk.injEq, Keep.msg_inj.eq_iff] at e ⊢
    exact e
  · obtain ⟨_, _, _⟩ := y
    obtain ⟨_, _, _⟩ := y'
    simp only [Ev.mk.injEq, Keep.signed_inj.eq_iff] at e ⊢
    exact e
end Gyre.Async.Hashed.Follow
