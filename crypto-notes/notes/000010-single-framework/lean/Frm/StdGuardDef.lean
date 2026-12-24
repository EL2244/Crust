import Frm.CmaDef
import Frm.StdDef
namespace Frm.Std
open Skel Classical
variable {Pt Pb In Sl X O Out HX HY Q A σ α : Type}

/-- The probability that some call of the program, in the state s, gets an answer in bad. -/
noncomputable def hit (st : Step σ Q A) (bad : σ → Q → A → Prop) : Prog Q A α → σ → Rat
  | .ret _, _ => 0
  | .ask q k, s => (st s q).E fun r => if bad s q r.1 then 1 else hit st bad (k r.1) r.2
  | .coin d k, s => d.E fun b => hit st bad (k b) s
noncomputable def hits (S : Sys Q A) (bad : S.σ → Q → A → Prop) (T : Prog Q A α) : Rat := S.init.E (hit S.step bad T)

/-- The opened values tr follow from the output of ev, with distance ε, except when this output is bad. -/
def CloseBut (uY : List HY) (ev : Prog HX HY Out) (bad : Out → Prop) (τ : Table HX HY) (ε : Rat)
    (tr : Dist (List O × Table HX HY)) (sim : Out → Prog HX HY (List O)) : Prop :=
  Close (ε + (ev.run (lazy uY) τ).Pr fun r => decide (bad r.1)) tr
    ((ev.bind fun o => if bad o then Prog.fail else sim o).run (lazy uY) τ)
/-- **Simulatable from the output, except on bad outputs.** -/
structure OutSimBut (Γ : Prg Pt Pb In Sl X O HX HY) (F : Alg X Pb In Out HX HY) (bad : X → In → Out → Prop) (D : X → Dist X)
    (mk : List Pt → Pb) (idx : Sl → Option Nat) (d : Nat) (uY : List HY) (sim : Sl → List Pb → In → Out → Prog HX HY (List O))
    (ε : Rat) : Prop where
  key : ∀ k a m τ, F.gen.Supp k → idx a = none →
    CloseBut uY (F.eval k m) (bad k m) τ 0 ((trace Γ a [F.pub k] m (two k k) d []).prog.run (lazy uY) τ) (sim a [F.pub k] m)
  slot : ∀ k a g W m τ, F.gen.Supp k → idx a = some g → CloseBut uY (F.eval k m) (bad k m) τ ε
    ((D k).bind fun x => (trace Γ a [F.pub k, mk W] m (two k x) d []).prog.run (lazy uY) τ) (sim a [F.pub k, mk W] m)
/-- **Simulatable from the output on the inputs V k.** -/
structure OutSimOn (Γ : Prg Pt Pb In Sl X O HX HY) (F : Alg X Pb In Out HX HY) (V : X → In → Prop) (D : X → Dist X)
    (mk : List Pt → Pb) (idx : Sl → Option Nat) (d : Nat) (uY : List HY) (sim : Sl → List Pb → In → Out → Prog HX HY (List O))
    (ε : Rat) : Prop where
  key : ∀ k a m τ, F.gen.Supp k → V k m → idx a = none → Close 0 ((trace Γ a [F.pub k] m (two k k) d []).prog.run (lazy uY) τ)
    (((F.eval k m).bind (sim a [F.pub k] m)).run (lazy uY) τ)
  slot : ∀ k a g W m τ, F.gen.Supp k → V k m → idx a = some g →
    Close ε ((D k).bind fun x => (trace Γ a [F.pub k, mk W] m (two k x) d []).prog.run (lazy uY) τ)
      (((F.eval k m).bind (sim a [F.pub k, mk W] m)).run (lazy uY) τ)
/-- The algorithm never fails on a key that key generation can give: its run has mass 1. -/
def Total (F : Alg X Pb In Out HX HY) (uY : List HY) : Prop :=
  ∀ k, F.gen.Supp k → ∀ m τ, ((F.eval k m).run (lazy uY) τ).mass = 1

/-- The probability that the oracle gives T a bad output. -/
noncomputable def strays (F : Alg X Pb In Out HX HY) (P : Pol Pt) (once : Bool) (uY : List HY) (bad : X → In → Out → Prop)
    (T : Prog (Ev.TQ Pt In HX) (Ev.TA Pt Pb In Out HY) α) : Rat :=
  hits (F.res P once uY).sys (fun s q a => ∃ m o, q = .inr (.eval m) ∧ a = .inr (.out o) ∧ bad s.1 m o) T
/-- The probability that an honest party approves an input outside V k. -/
noncomputable def offside (F : Alg X Pb In Out HX HY) (P : Pol Pt) (once : Bool) (uY : List HY) (V : X → In → Prop)
    (T : Prog (Ev.TQ Pt In HX) (Ev.TA Pt Pb In Out HY) α) : Rat :=
  hits (F.res P once uY).sys (fun s q _ => ∃ a, q = .inl (.approve a) ∧ P.cor a.1 = false ∧ ¬ V s.1 a.2.1) T
/-- H and the algorithm under the key k. -/
noncomputable def single (F : Alg X Pb In Out HX HY) (uY : List HY) (k : X) : Step (Table HX HY) (HX ⊕ In) (HY ⊕ Out)
  | τ, .inl x => (lazy uY τ x).map fun r => (.inl r.1, r.2)
  | τ, .inr m => ((F.eval k m).run (lazy uY) τ).map fun r => (.inr r.1, r.2)
/-- **The single-party game of soundness**: B gets the public key, calls H and the algorithm, and wins with a bad output. -/
noncomputable def unsound (F : Alg X Pb In Out HX HY) (uY : List HY) (bad : X → In → Out → Prop)
    (B : Pb → Prog (HX ⊕ In) (HY ⊕ Out) α) : Rat :=
  F.gen.E fun k => hit (single F uY k) (fun _ q a => ∃ m o, q = .inr m ∧ a = .inr o ∧ bad k m o) (B (F.pub k)) []
/-- The adversary of this game runs T once and passes calls of H and of the algorithm on, as Ev.toCma does. -/
noncomputable def toAsk (T : Prog (Ev.TQ Pt In HX) (Ev.TA Pt Pb In Out HY) α) (p : Pb) : Prog (HX ⊕ In) (HY ⊕ Out) α :=
  (T.via (Ev.toImpl p) ([], [])).map Prod.fst

/-- The program with a guard: a public test t of the input, which may call H, before the first map. -/
def guardPrg (t : Pb → In → HP HX HY Bool) (Γ : Prg Pt Pb In Sl X O HX HY) : Prg Pt Pb In Sl X O HX HY :=
  { Γ with next := fun a p m vs => match vs, p with
      | [], q :: _ => hbind (t q m) fun b => if b then Γ.next a p m [] else .ret none
      | _, _ => Γ.next a p m vs }
/-- The algorithm with the same guard. It answers none on an input that fails the test. -/
def guardAlg (t : Pb → In → HP HX HY Bool) (F : Alg X Pb In Out HX HY) : Alg X Pb In (Option Out) HX HY :=
  ⟨F.gen, F.pub, fun k m => (t (F.pub k) m).prog.bind fun b => if b then (F.eval k m).map some else .ret none⟩
def guardSim (sim : Sl → List Pb → In → Out → Prog HX HY (List O)) (a : Sl) (p : List Pb) (m : In) :
    Option Out → Prog HX HY (List O)
  | some o => sim a p m o
  | none => .ret []
/-- An input outside V k passes the guard. -/
def Passes (V : X → In → Prop) (k : X) (m : In) (o : Option Out) : Prop := o.isSome ∧ ¬ V k m

end Frm.Std
