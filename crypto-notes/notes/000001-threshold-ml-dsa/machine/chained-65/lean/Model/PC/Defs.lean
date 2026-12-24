import Model.Cons
import Model.PA.Main
import Model.PB.Inv
import Model.PB.Gen
namespace E2E.PC
open Lean.Grind MM Fields Classical Skel E2E.PB
open E2E.PA (AtRun tieC)
attribute [local instance] Semiring.natCast Ring.intCast

abbrev TK := Rid × List FP
inductive XQ | v (q : VQ) | tie (c : TK) | fix (n : Nat) (r : Rid) (d : Vec)
inductive XA | v (a : VA) | vb (x : VB)
def liftX {α : Type} : Prog VQ VA α → Prog XQ XA α
  | .ret x => .ret x
  | .ask q k => .ask (.v q) fun a => match a with | .v a => liftX (k a) | _ => Prog.fail
  | .coin d k => .coin d fun b => liftX (k b)
def XQ.isTie : XQ → Nat | .tie _ => 1 | _ => 0

theorem tout_off {k : FKey} {g : G2} {n : Nat} (c : n ∉ g.s.lin) (i : Id) :
    g.tout k n i = g.s.v.out n i ∧ g.tkey k n i = (g.s.v.key n i).sec := by
  unfold G2.tout G2.tkey
  constructor <;> split <;> first | exact if_neg c | rfl
theorem entry_off {E : Env} {k : FKey} {g : G2} {n : Nat} (c : n ∉ g.s.lin) (i : Id) (w : What) :
    g.entry E k n i w = form E (g.s.v.out n i) (g.s.v.key n i).sec w := by
  unfold G2.entry
  dsimp only
  rw [(tout_off c i).1, (tout_off c i).2]
  simp only [c, if_false]
  repeat' split
  all_goals rfl
theorem add_priv {R : Par} (c : R.kind = .keygen) (a : Sec) (v : View) (i : Id) : a.add (R.priv v i) = a := by
  have : ∀ n, (R.priv v i).p n = 0 := fun n => if_neg fun z => by rw [c] at z; cases z.1
  cases a with
  | mk p q =>
    simp only [Sec.add, this]
    congr 1 <;> funext n
    · grind
    · show q n + 0 = _; grind

def k0 : FKey := ⟨fun _ => 0, fun _ => 0⟩
noncomputable def gv (E : Env) (cap : Caps) : VH × G2 → VQ → PH (VA × (VH × G2)) := guarded E cap (core2 E k0 (cap.kg + 1))
noncomputable def secAt (g : G2) (n : Nat) : Option Sec :=
  match g.s.runs[n]? with
  | some (R, ω, t, some x) => some ((secOf (R.hon R.S) (R.outAt ω t x.cs)).add x.mv)
  | _ => none
structure XS where
  h : VH := []
  g : G2 := {}
  τ : Tb := []
  tab : TieTab := []
  frz : Nat → Option (Rid × Vec × Sec) := fun _ => none
def Seed (q : VQ) (n : Nat) : Prop := ∃ i, q = .form n i .seed
noncomputable def xstep (E : Env) (cap : Caps) (s : XS) : XQ → Dist (XA × XS)
  | .v q => if ∃ n, Seed q n ∧ s.frz n = none then .zero else
      ((gv E cap (s.h, s.g) q).run lz s.τ).map fun r => (.v r.1.1, { s with h := r.1.2.1, g := r.1.2.2, τ := r.2 })
  | .tie c => (lazy (univ VB) s.tab c).map fun r => (.vb r.1, { s with tab := r.2 })
  | .fix n r d => .pure (.v (.bit true),
      { s with frz := if s.frz n = none then upd s.frz n ((secAt s.g n).map fun a => (r, d, a)) else s.frz })

def cenQ (d : Vec) (n : Nat) : Fq := ((cenP (d.p.getD n 0) : Int) : Fq)
def TieEq (V : List (List Int)) (d : Vec) (l : Nat) (x : FP) (y : Fq) : Prop :=
  ((cenP (x - d.p.getD (2816 + l) 0) : Int) : Fq) - rowV V (cenQ d) l = y + rowV V (d.q.getD · 0) l + d.q.getD (2816 + l) 0
def TieBad (a : Sec) (d : Vec) (V : VB) : Prop :=
  (∀ n, n < 2816 → -4 ≤ cenP (a.p n) ∧ cenP (a.p n) ≤ 4) ∧
  (∃ n, n < 2816 ∧ a.q n + cenQ d n + d.q.getD n 0 ≠ ((cenP (a.p n) : Int) : Fq)) ∧
  ∀ l, l < 49 → TieEq V.rows d l (rowV V.rows a.p l + a.p (4494 + l)) (rowV V.rows a.q l + a.q (2816 + l))
def sdOf (a : Sec) : List FP := tab 12 fun n => a.p (4482 + n)
def BadX (j : Nat) (s : XS) : Prop := ∃ n r d a V, (s.h.firsts .keygen)[j]? = some n ∧ s.frz n = some (r, d, a) ∧
  look s.tab (r, sdOf a) = some V ∧ TieBad a d V

def StmtP : Prop := ∀ (E : Env) (cap : Caps) (j : Nat) (α : Type) (T : Prog XQ XA α) (q : Nat), Prog.Budget XQ.isTie T q →
  (T.run (xstep E cap) {}).Pr (fun r => decide (BadX j r.2)) ≤ 1 / 2 ^ 147 + q / 2 ^ 407

def side (R : Par) : List Id := R.hon (if R.kind = .reshare then R.N else R.S)
def sideDeg (R : Par) : Nat := if R.kind = .reshare then R.f' else R.f
def Fits (R : Par) (e : Id → Vec) (v : Vec) : Prop := ∀ t,
  Fit ptP R.f (R.hon R.S) (fun j => (e j).p.getD t 0) (v.p.getD t 0) ∧ Fit ptQ R.f (R.hon R.S) (fun j => (e j).q.getD t 0) (v.q.getD t 0)
structure Truth (E : Env) (h : VH) (g : G2) : Prop where
  passed : ∀ n i cs R, h.pars[n]? = some R → R.kind = .keygen → h.Passed n i cs → ∃ a, secAt g n = some a
  kg : ∀ n R a, h.pars[n]? = some R → R.kind = .keygen → secAt g n = some a →
    (∀ w e, h.All R n w e → w.lin → Fits R e (form E a .zero w)) ∧ ∃ a0 w0 d, keyDraw.Supp d ∧ a = newK a0 w0 d ∧
      ∀ i p k d', h.Stored n i p k d' → rowL.KeyTest d.s ∧
        k.t = moveT (E.xa k.ρ) (form E a .zero (.tz k.ρ d')).q (dOf d')
  disk : ∀ m n R i p k d, h.Root m n → h.pars[m]? = some R → h.Stored m i p k d →
    ∃ a i0 p0 d0 fam, secAt g n = some a ∧ h.Stored n i0 p0 k d0 ∧ FitS (sideDeg R) (side R) fam (stored .keygen a d0).sec ∧
      ∀ i' p' k', h.Stored m i' p' k' d → (g.s.v.disk p').sec = fam i'
def StmtV : Prop := ∀ (E : Env) (cap : Caps), ∃ I : VH × G2 → Prop, I ([], {}) ∧ Keeps (gv E cap) I ∧
  (∀ s, I s → Base E cap k0 (cap.kg + 1) s.1 s.2 ∧ s.2.s.lin = [] ∧ s.2.s.disks = [] ∧ Truth E s.1 s.2) ∧
  ∀ s q τ r, I s → ((gv E cap s q).run lz τ).Supp r → ∀ n a, secAt s.2 n = some a → secAt r.1.2.2 n = some a

def Along {α : Type} : Prog VQ VA α → VH → (α → VH → Prop) → Prop
  | .ret x, h, Post => Post x h
  | .ask q k, h, Post => ∀ a, SaneStep h q a → Along (k a) ((q, a) :: h) Post
  | .coin d k, h, Post => ∀ b, d.Supp b → Along (k b) h Post
def Seeds {α : Type} (N : Nat → Prop) : Prog VQ VA α → Prop
  | .ret _ => True
  | .ask q k => (∀ n, Seed q n → N n) ∧ ∀ a, Seeds N (k a)
  | .coin _ k => ∀ b, Seeds N (k b)
noncomputable def fixCall (s : World) (t : Nat) (x : Reply) : Option (Nat × Rid × Vec) :=
  match s.procs[t]? with
  | some P => (match P.dead, P.run, P.cs with
    | false, some (n, ns), some cs =>
      if P.hd.kind = .keygen ∧ cs.length = 22 ∧ x.com.sum.Len (2865, 2865) ∧ x.com.word = .none then
        some (n, ⟨P.hd, P.name, ns⟩, x.com.sum) else none
    | _, _, _ => none)
  | none => none
def askTie {α : Type} (c : TK) (k : VB → Prog XQ XA α) : Prog XQ XA α :=
  .ask (.tie c) fun a => match a with | .vb v => k v | _ => Prog.fail
end E2E.PC
