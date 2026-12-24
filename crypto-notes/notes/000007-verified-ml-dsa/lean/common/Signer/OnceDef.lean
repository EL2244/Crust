import Leaky.RedDef
import Quant.CallsDef
import Quant.Count.Base
import Quant.Wise
/-! The quantum reductions as one run of the adversary under one wrapper, and their tables as one table. -/
namespace MlDsa.Signer.Once
open Skel Skel.Q Classical Quant
open Problems (Y Env Key Rho Mat Sb Sol tOf unifT keyLaw)
open Modular (Fq)
variable {Q A Q' A' Q'' A'' τ σ C α : Type} {G : Reg XQ Y}

abbrev Setting := Env × Orc.Pad × Rho
/-- A classical program that answers the commands C of the adversary, with the attempts it has programmed and its last step. -/
structure Wrapper (C : Type) : Type 1 where
  σ : Type
  start : σ
  step : σ → C → Orc (Ans × σ)
  book : σ → Book
  last : Forgery × σ → Orc (Sol × Book)
noncomputable def run (W : Wrapper C) (x : Setting) (A : QP G C Ans Forgery) : QP (reg G) XQ Y (Sol × Book) :=
  ((land x.1 x.2.1 A).via W.step (fun s => (W.book s).ov) W.start).bind fun r => .ofProg (W.last r)
/-- The three solvers. Each runs A once. -/
noncomputable def red (W : Setting → List Fq → Wrapper C) (A : QP G C Ans Forgery) : QRed where
  X := XQ
  inH := inH
  R := reg G
  dist M t := .coin (setUp (unifT Sb) M) fun x => (run (W x t) x A).bind fun r => .ofProg (free x.1 M t r)
  solve sb M t := .coin (setUp (.pure sb) M) fun x => (run (W x t) x A).map (·.1)
  short M := .coin keyLaw fun s => .coin (setUp (unifT Sb) M) fun x => (run (W x (tOf M s)) x A).map (gap x.1 M (tOf M s))

/-- The queries of f are answered by g. -/
def stack (f : τ → Q → Prog Q' A' (A × τ)) (g : σ → Q' → Prog Q'' A'' (A' × σ)) (z : τ × σ) (q : Q) : Prog Q'' A'' (A × τ × σ) :=
  ((f z.1 q).via g z.2).map fun a => (a.1.1, a.1.2, a.2)
def change {X : Type} (f : Unit → Cmd × X → Ans → Ans × Unit) (w : Unit) (q : Cmd × X) : Prog Cmd Ans (Ans × Unit) :=
  .ask q.1 fun a => .ret (f w q a)
/-- Under top, which leaves one key: wrap, then the simulator of attempts. -/
noncomputable def under (top : τ × World × Ans → C → Prog Cmd Ans (Ans × τ × World × Ans)) (t₀ : τ) (g : Nat)
    (wrap : Env → Orc.Pad → Key → Top → Cmd → Prog Low LowAns (Ans × Top)) (x : Setting) (t : List Fq) : Wrapper C where
  σ := ((τ × World × Ans) × Top) × Book
  start := (((t₀, {}, .seen []), {}), [])
  step := stack (stack top (wrap x.1 x.2.1 ⟨x.2.2, t⟩)) (simStep (x.1.xa x.2.2) x.1.chal t)
  book := (·.2)
  last r := (claim x.1 ⟨x.2.2, t⟩ (only g (r.1, r.2.1.1.2), r.2.1.2)).via (simStep (x.1.xa x.2.2) x.1.chal t) r.2.2
noncomputable def machine {ι : Type} (code : Entry → Lang.Proc) (tr : ι → Processor.Trs Entry) (g : Nat) :=
  under (stack (stack (change (toMachine tr)) (addLeak fun e => Processor.opened (code e))) (absorb g)) ((), ()) g wrap
noncomputable def leaky (g : Nat) := under (stack (change fun _ (_ : Cmd × Unit) a => (a, ())) (Leaky.absorb g)) () g Leaky.wrap

/-- One table: at ρ the matrix and its strings of bytes, at c~ the stream of SampleInBall. -/
abbrev Tables := Rho ⊕ Cnt.Key → Mat × List Bytes × Cnt.Str
def Tables.sb (T : Tables) : Sb := fun c => (T (.inr c)).2.2
def Tables.setting (T : Tables) (M : Mat) (ρ : Rho) : Setting :=
  (Env.plant ⟨fun r => (T (.inl r)).1, T.sb⟩ ρ M, fun r => (T (.inl r)).2.1, ρ)
def Few {R : Reg XQ Y} (k : Nat) (M : Mat) (F : Setting → QP R XQ Y α) : Prop := ∀ ρ, Calls k fun T : Tables => F (T.setting M ρ)
/-- After the draw of the tables, each solver uses them at most k times. -/
def Sparing (k : Nat) (W : Setting → List Fq → Wrapper C) (A : QP G C Ans Forgery) : Prop := ∀ M t,
  Few k M (fun x => (run (W x t) x A).bind fun r => .ofProg (free x.1 M t r)) ∧ Few k M (fun x => (run (W x t) x A).map (·.1)) ∧
    Few k M fun x => (run (W x t) x A).map (gap x.1 M t)
/-- The law of the tables in setUp. -/
noncomputable def law (d : Dist Sb) : Dist Tables := d.bind fun sb => Problems.xaLaw.bind fun xa => Orc.padLaw.map fun pad =>
  Sum.elim (fun r => (xa r, pad r, fun _ => 0)) fun c => (fun _ _ => 0, [], sb c)
/-- The solvers of red, with the tables drawn from L. -/
noncomputable def redOn (L : Dist Sb → Dist Tables) (W : Setting → List Fq → Wrapper C) (A : QP G C Ans Forgery) : QRed :=
  let draw {α : Type} (d M) (F : Setting → QP (reg G) XQ Y α) : QP (reg G) XQ Y α :=
    .coin (unifT Rho) fun ρ => .coin (L d) fun T => F (T.setting M ρ)
  { red W A with
    dist M t := draw (unifT Sb) M fun x => (run (W x t) x A).bind fun r => .ofProg (free x.1 M t r)
    solve sb M t := draw (.pure sb) M fun x => (run (W x t) x A).map (·.1)
    short M := .coin keyLaw fun s => draw (unifT Sb) M fun x => (run (W x (tOf M s)) x A).map (gap x.1 M (tOf M s)) }
/-- For all adversaries within the budgets, B is red W, it is sparing, and so its tables may come from any law that agrees with theirs on 2 * all q k n
points at a time. -/
def Is {X : Type} (B : ∀ G : Reg XQ Y, QP G (Cmd × X) Ans Forgery → Nat → QRed) (W : Nat → Setting → List Fq → Wrapper (Cmd × X)) : Prop :=
  ∀ G A g, B G A g = red (W g) A ∧ ∀ q k n, Plain A → A.Budget (·.1.isXof) 1 q → A.Budget (·.1.isMake) 0 k → A.Budget (·.1.isSign) 0 n →
    Sparing (all q k n) (W g) A ∧ ∀ L, (∀ d, Wise (2 * all q k n) (law d) (L d)) → ∀ s, (redOn L (W g) A).den.adv s = (B G A g).den.adv s
end MlDsa.Signer.Once
