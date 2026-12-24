import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Function.Basic
set_option linter.unusedSectionVars false
set_option linter.deprecated false
/-! The deterministic core of the construction: tables, records, one instance of the step circuit, a hop, and a toy system. -/
namespace ViolationRecursion.SelfIncriminating

inductive I3 | one | two | three
inductive Ty (KI DI : Type) | free | const (b : Bool) | key (i : KI) | dig (i : DI) | gate
/-- wiring-table entry (type,out,u,v) -/
structure Entry (T : ℕ) (KI DI : Type) where
  ty : Ty KI DI
  out : Bool
  u : Fin T
  v : Fin T
/-- nu = (g,e,path_0;c_1..3,path_1..3) -/
structure Nu (T : ℕ) (KI DI CT Pa : Type) where
  g : Fin T
  e : Entry T KI DI
  p0 : Pa
  c : I3 → CT
  pa : I3 → Pa
/-- tau = (y,h,pi), bit strings -/
structure Tau (YI DI PI : Type) where
  y : YI → Bool
  h : DI → Bool
  pi : PI → Bool
inductive Role (YI DI NI PI : Type) | y (i : YI) | h (i : DI) | dg (i : DI) | nu (i : NI) | pi (i : PI) | other

variable {T K : ℕ} {KI DI YI NI PI CT Pa Wt Rn : Type}

/-- p = (g,u,v), read from the entry -/
def Entry.p (e : Entry T KI DI) (g : Fin T) : I3 → Fin T
  | .one => g | .two => e.u | .three => e.v
def Ty.val (s : KI → Bool) (dg : DI → Bool) (t : Ty KI DI) (a : I3 → Bool) : Bool :=
  match t with
  | .free => a .one | .const b => b | .key i => s i | .dig i => dg i | .gate => !(a .two && a .three)
/-- Con(s,dg;e;a1,a2,a3) -/
def Con (s : KI → Bool) (dg : DI → Bool) (e : Entry T KI DI) (a : I3 → Bool) : Bool :=
  (a .one == e.ty.val s dg a) && (!e.out || a .one)
/-- tableau of a table on the free-wire values inp -/
def tab (Wir : Fin T → Entry T KI DI) (s : KI → Bool) (dg : DI → Bool) (inp : Fin T → Bool) (g : Fin T) : Bool :=
  match (Wir g).ty with
  | .free => inp g | .const b => b | .key i => s i | .dig i => dg i
  | .gate => if _h : (Wir g).u.val < g.val ∧ (Wir g).v.val < g.val then
      !(tab Wir s dg inp (Wir g).u && tab Wir s dg inp (Wir g).v) else false
termination_by g.val
decreasing_by exact _h.1; exact _h.2
/-- dummy key: C and the clear tableaux W_j cannot use s -/
def s0 : KI → Bool := fun _ => false

/-- The public circuits that the string fixes, and decryption. Arity K+1; the tournament has depth δ. -/
structure Sys (T K : ℕ) (KI DI YI NI PI CT Pa Wt : Type) where
  Dec : (KI → Bool) → CT → Bool
  HT : (Fin T → CT) → DI → Bool
  pathC : (Fin T → CT) → Fin T → Pa
  OpenC : (DI → Bool) → Fin T → CT → Pa → Prop
  HTW : (Fin T → Entry T KI DI) → DI → Bool
  pathW : (Fin T → Entry T KI DI) → Fin T → Pa
  OpenW : (DI → Bool) → Fin T → Entry T KI DI → Pa → Prop
  enc : Nu T KI DI CT Pa → NI → Bool
  dec : (NI → Bool) → Nu T KI DI CT Pa
  Base : (YI → Bool) → Wt → Prop
  Mrg : (YI → Bool) → (Fin (K+1) → YI → Bool) → Wt → Prop
  Good : (KI → Bool) → (YI → Bool) → Bool
  V : (DI → Bool) → Tau YI DI PI → Bool
  Wir : Fin T → Entry T KI DI
  role : Fin T → Role YI DI NI PI
  U2 : Fin T → Bool
  py : YI → Fin T
  ph : DI → Fin T
  pn : NI → Fin T
  pp : PI → Fin T
  oV : Fin T
  o2 : Fin T
  δ : ℕ

/-- What a hop computes on cells, from public bits alone: Ev[leaf], Ev[node], Ev[cell] + Aρ, and the fresh
encryption μ(q/2)ι + Aρ. Rn is the type of the binary vectors ρ. -/
structure Ev (T K : ℕ) (KI DI YI NI CT Pa Rn : Type) where
  leaf : (Fin (K+1) → YI → Bool) → (Fin (K+1) → DI → Bool) → (Fin (K+1) → Nu T KI DI CT Pa) → NI → CT
  node : (DI → Bool) → (Fin (K+1) → YI → Bool) → (Fin (K+1) → DI → Bool) → (NI → CT) → (NI → CT) → NI → CT
  cell : (DI → Bool) → (Fin (K+1) → YI → Bool) → (Fin (K+1) → DI → Bool) → (NI → CT) → Fin T →
    (Fin (K+1) → CT) → (Fin (K+1) → Bool) → Rn → CT
  fresh : Bool → Rn → CT
/-- the witness of one instance of the step circuit; sib n is the sibling block at height n -/
structure InstW (T K : ℕ) (KI DI NI CT Pa Rn : Type) where
  e : Entry T KI DI
  p0 : Pa
  d : Fin (K+1) → I3 → CT
  dp : Fin (K+1) → I3 → Pa
  om : Fin (K+1) → I3 → Bool
  sib : ℕ → NI → CT
  rho : I3 → Rn
  cp : I3 → Pa
structure Obj (T : ℕ) (YI DI PI CT : Type) where
  tau : Tau YI DI PI
  D : Fin T → CT

namespace Sys
variable (X : Sys T K KI DI YI NI PI CT Pa Wt)

def Viol (s : KI → Bool) (dg h : DI → Bool) (nu : Nu T KI DI CT Pa) : Prop :=
  X.OpenW dg nu.g nu.e nu.p0 ∧ (∀ i, X.OpenC h (nu.e.p nu.g i) (nu.c i) (nu.pa i)) ∧
    Con s dg nu.e (fun i => X.Dec s (nu.c i)) = false
def RecNu (s : KI → Bool) (dg : DI → Bool) (y : YI → Bool) (h : DI → Bool) (nu : Nu T KI DI CT Pa) : Prop :=
  X.Good s y = false ∧ X.Viol s dg h nu
def Rec (s : KI → Bool) (dg : DI → Bool) (t : Tau YI DI PI) (nu : Nu T KI DI CT Pa) : Prop :=
  X.V dg t = true ∧ X.RecNu s dg t.y t.h nu
def tauOf (a : Fin T → Bool) : Tau YI DI PI := ⟨fun i => a (X.py i), fun i => a (X.ph i), fun i => a (X.pp i)⟩
def nuOf (a : Fin T → Bool) : Nu T KI DI CT Pa := X.dec (fun i => a (X.pn i))
def U0 (g : Fin T) : Bool := match X.role g with | .y _ => true | .h _ => true | .dg _ => true | _ => false
/-- placing (dg,tau,nu) on the input wires -/
def asg (dg : DI → Bool) (t : Tau YI DI PI) (nu : NI → Bool) (g : Fin T) : Bool :=
  match X.role g with
  | .y i => t.y i | .h i => t.h i | .dg i => dg i | .nu i => nu i | .pi i => t.pi i | .other => false
def dgs : DI → Bool := X.HTW X.Wir
/-- a meets all T constraints -/
def Sat (s : KI → Bool) (dg : DI → Bool) (a : Fin T → Bool) : Prop :=
  ∀ g, Con s dg (X.Wir g) (fun i => a ((X.Wir g).p g i)) = true
/-- a is a tableau of Rec(s,dg;tau(a),nu(a)) = 1 -/
def IsRecord (s : KI → Bool) (dg : DI → Bool) (a : Fin T → Bool) : Prop :=
  a = tab X.Wir s dg a ∧ X.Rec s dg (X.tauOf a) (X.nuOf a)

/-- hash opening completeness, encoding of nu, layout of Wir, and: the two out wires compute V and RecNu -/
structure WF : Prop where
  size : T = 2^X.δ
  compC : ∀ D g, X.OpenC (X.HT D) g (D g) (X.pathC D g)
  compW : ∀ W g, X.OpenW (X.HTW W) g (W g) (X.pathW W g)
  dec_enc : ∀ nu, X.dec (X.enc nu) = nu
  topo : ∀ g, (X.Wir g).ty = .gate → (X.Wir g).u.val < g.val ∧ (X.Wir g).v.val < g.val
  nong : ∀ g, (X.Wir g).ty ≠ .gate → (X.Wir g).u = g ∧ (X.Wir g).v = g
  ry : ∀ i, X.role (X.py i) = .y i
  rh : ∀ i, X.role (X.ph i) = .h i
  rn : ∀ i, X.role (X.pn i) = .nu i
  rp : ∀ i, X.role (X.pp i) = .pi i
  fy : ∀ g i, X.role g = .y i → (X.Wir g).ty = .free
  fh : ∀ g i, X.role g = .h i → (X.Wir g).ty = .free
  fn : ∀ g i, X.role g = .nu i → (X.Wir g).ty = .free
  fp : ∀ g i, X.role g = .pi i → (X.Wir g).ty = .free
  fd : ∀ g i, X.role g = .dg i → (X.Wir g).ty = .dig i
  u0 : ∀ g, X.U0 g = true → X.U2 g = false
  upi : ∀ i, X.U2 (X.pp i) = false
  unu : ∀ i, X.U2 (X.pn i) = true
  u1 : ∀ g, X.U2 g = false → X.U2 (X.Wir g).u = false ∧ X.U2 (X.Wir g).v = false
  u1k : ∀ g i, X.U2 g = false → (X.Wir g).ty ≠ .key i
  u2 : ∀ g, X.U2 g = true → (X.U2 (X.Wir g).u = true ∨ X.U0 (X.Wir g).u = true) ∧
    (X.U2 (X.Wir g).v = true ∨ X.U0 (X.Wir g).v = true)
  outs : ∀ g, (X.Wir g).out = true ↔ g = X.oV ∨ g = X.o2
  uV : X.U2 X.oV = false
  uR : X.U2 X.o2 = true
  cV : ∀ s dg a, tab X.Wir s dg a X.oV = X.V dg (X.tauOf a)
  cR : ∀ s dg a, tab X.Wir s dg a X.o2 = true ↔ X.RecNu s dg (X.tauOf a).y (X.tauOf a).h (X.nuOf a)
/-- the system is closed at the key s -/
def Closed (s : KI → Bool) : Prop :=
  (∀ y w, X.Base y w → X.Good s y = true) ∧
  (∀ y ys w, X.Mrg y ys w → (∀ j, X.Good s (ys j) = true) → X.Good s y = true)

/-- J(s) = least j with Good(s,y_j)=0, else the first -/
def J (s : KI → Bool) (ys : Fin (K+1) → YI → Bool) : Fin (K+1) :=
  ((List.finRange (K+1)).find? (fun j => !X.Good s (ys j))).getD 0
/-- wires of RecNu(s,dg;y,h,nu) (see tab_local: on U0, U2 they do not depend on the rest of the table) -/
def wire2 (s : KI → Bool) (dg : DI → Bool) (y : YI → Bool) (h : DI → Bool) (nu : NI → Bool) : Fin T → Bool :=
  tab X.Wir s dg (X.asg dg ⟨y, h, fun _ => false⟩ nu)
/-- the bit of (y,h,dg) at a position of U0 -/
def bit0 (dg : DI → Bool) (y : YI → Bool) (h : DI → Bool) : Fin T → Bool :=
  X.asg dg ⟨y, h, fun _ => false⟩ (fun _ => false)
def Check (o : Obj T YI DI PI CT) : Prop := o.tau.h = X.HT o.D ∧ X.V X.dgs o.tau = true
/-- nu built from D and Wir at g -/
def nuAt (D : Fin T → CT) (g : Fin T) : Nu T KI DI CT Pa :=
  ⟨g, X.Wir g, X.pathW X.Wir g, fun i => D ((X.Wir g).p g i), fun i => X.pathC D ((X.Wir g).p g i)⟩
/-- the algorithm B -/
def B (s : KI → Bool) (o : Obj T YI DI PI CT) : Tau YI DI PI × Nu T KI DI CT Pa :=
  match (List.finRange T).find? (fun g => !Con s X.dgs (X.Wir g) (fun i => X.Dec s (o.D ((X.Wir g).p g i)))) with
  | some g => (o.tau, X.nuAt o.D g)
  | none => (X.tauOf (fun u => X.Dec s (o.D u)), X.nuOf (fun u => X.Dec s (o.D u)))
/-- binding of the root dg at g / of the root h at p -/
def BindW (dg : DI → Bool) (g : Fin T) : Prop := ∀ e e' p p', X.OpenW dg g e p → X.OpenW dg g e' p' → e = e'
def BindC (h : DI → Bool) (g : Fin T) : Prop := ∀ c c' p p', X.OpenC h g c p → X.OpenC h g c' p' → c = c'

end Sys
section Tab
variable {Wir Wir' : Fin T → Entry T KI DI} {s s' : KI → Bool} {dg : DI → Bool} {inp inp' a : Fin T → Bool}
theorem tab_free {g : Fin T} (h : (Wir g).ty = .free) : tab Wir s dg inp g = inp g := by
  rw [tab]; simp only [h]
theorem tab_dig {g : Fin T} {i : DI} (h : (Wir g).ty = .dig i) : tab Wir s dg inp g = dg i := by
  rw [tab]; simp only [h]
theorem tab_key {g : Fin T} {i : KI} (h : (Wir g).ty = .key i) : tab Wir s dg inp g = s i := by
  rw [tab]; simp only [h]
theorem tab_const {g : Fin T} {b : Bool} (h : (Wir g).ty = .const b) : tab Wir s dg inp g = b := by
  rw [tab]; simp only [h]
theorem tab_gate {g : Fin T} (h : (Wir g).ty = .gate) (ht : (Wir g).u.val < g.val ∧ (Wir g).v.val < g.val) :
    tab Wir s dg inp g = !(tab Wir s dg inp (Wir g).u && tab Wir s dg inp (Wir g).v) := by
  rw [tab]; simp only [h, dif_pos ht]
theorem tab_val (topo : ∀ g, (Wir g).ty = .gate → (Wir g).u.val < g.val ∧ (Wir g).v.val < g.val) (g : Fin T) :
    tab Wir s dg inp g = (Wir g).ty.val s dg (fun i => tab Wir s dg inp ((Wir g).p g i)) := by
  cases ht : (Wir g).ty with
  | free => rfl
  | const b => exact tab_const ht
  | key i => exact tab_key ht
  | dig i => exact tab_dig ht
  | gate => exact tab_gate ht (topo g ht)
theorem eq_tab (topo : ∀ g, (Wir g).ty = .gate → (Wir g).u.val < g.val ∧ (Wir g).v.val < g.val)
    (ha : ∀ g, a g = (Wir g).ty.val s dg (fun i => a ((Wir g).p g i)))
    (hf : ∀ g, (Wir g).ty = .free → a g = inp g) : ∀ g, a g = tab Wir s dg inp g := by
  have key : ∀ n, ∀ g : Fin T, g.val = n → a g = tab Wir s dg inp g := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro g hg
      have h := ha g
      cases ht : (Wir g).ty with
      | free => rw [tab_free ht]; exact hf g ht
      | const b => rw [tab_const ht]; rw [ht] at h; exact h
      | key i => rw [tab_key ht]; rw [ht] at h; exact h
      | dig i => rw [tab_dig ht]; rw [ht] at h; exact h
      | gate =>
        have t := topo g ht
        rw [tab_gate ht t, ← ih _ (hg ▸ t.1) _ rfl, ← ih _ (hg ▸ t.2) _ rfl]
        rw [ht] at h; exact h
  exact fun g => key _ g rfl
/-- locality: on an operand-closed set S the tableau depends only on the table, inputs and key bits used in S -/
theorem tab_local (S : Fin T → Prop) (topo : ∀ g, (Wir g).ty = .gate → (Wir g).u.val < g.val ∧ (Wir g).v.val < g.val)
    (cl : ∀ g, S g → S (Wir g).u ∧ S (Wir g).v) (hW : ∀ g, S g → Wir g = Wir' g)
    (hi : ∀ g, S g → (Wir g).ty = .free → inp g = inp' g) (hk : ∀ g i, S g → (Wir g).ty = .key i → s i = s' i) :
    ∀ g, S g → tab Wir s dg inp g = tab Wir' s' dg inp' g := by
  have key : ∀ n, ∀ g : Fin T, g.val = n → S g → tab Wir s dg inp g = tab Wir' s' dg inp' g := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro g hg hS
      have e := hW g hS
      cases ht : (Wir g).ty with
      | free => rw [tab_free ht, tab_free (e ▸ ht)]; exact hi g hS ht
      | const b => rw [tab_const ht, tab_const (e ▸ ht)]
      | key i => rw [tab_key ht, tab_key (e ▸ ht)]; exact hk g i hS ht
      | dig i => rw [tab_dig ht, tab_dig (e ▸ ht)]
      | gate =>
        have t := topo g ht
        rw [tab_gate ht t, tab_gate (Wir := Wir') (g := g) (e ▸ ht) (e ▸ t), ← e, ih _ (hg ▸ t.1) _ rfl (cl g hS).1,
          ih _ (hg ▸ t.2) _ rfl (cl g hS).2]
  exact fun g => key _ g rfl
theorem Con_iff {e : Entry T KI DI} {b : I3 → Bool} :
    Con s dg e b = true ↔ b .one = e.ty.val s dg b ∧ (e.out = true → b .one = true) := by
  unfold Con; cases e.out <;> simp
theorem Con_nokey {e : Entry T KI DI} {b : I3 → Bool} (h : ∀ i, e.ty ≠ .key i) : Con s dg e b = Con s' dg e b := by
  unfold Con; cases ht : e.ty with
  | key i => exact absurd ht (h i)
  | _ => rfl
end Tab
namespace Sys
variable {X : Sys T K KI DI YI NI PI CT Pa Wt} {s : KI → Bool} {dg h : DI → Bool} {y : YI → Bool}
  {g : Fin T}
theorem tauOf_asg (H : X.WF) (t : Tau YI DI PI) (nu : NI → Bool) : X.tauOf (X.asg dg t nu) = t := by
  cases t; simp only [tauOf, asg, H.ry, H.rh, H.rp]
theorem nuOf_asg (H : X.WF) (t : Tau YI DI PI) (nu : NI → Bool) : X.nuOf (X.asg dg t nu) = X.dec nu := by
  simp only [nuOf, asg, H.rn]
theorem tab_U0 (H : X.WF) (t : Tau YI DI PI) (nu : NI → Bool) (h0 : X.U0 g = true) :
    tab X.Wir s dg (X.asg dg t nu) g = X.bit0 dg t.y t.h g := by
  cases hr : X.role g with
  | y i => rw [tab_free (H.fy g i hr)]; simp only [bit0, asg, hr]
  | h i => rw [tab_free (H.fh g i hr)]; simp only [bit0, asg, hr]
  | dg i => rw [tab_dig (H.fd g i hr)]; simp only [bit0, asg, hr]
  | _ => simp [U0, hr] at h0
theorem p_U1 (H : X.WF) (hg : X.U2 g = false) (i : I3) : X.U2 ((X.Wir g).p g i) = false := by
  cases i; exacts [hg, (H.u1 g hg).1, (H.u1 g hg).2]
theorem p_U2 (H : X.WF) (hg : X.U2 g = true) (i : I3) :
    X.U2 ((X.Wir g).p g i) = true ∨ X.U0 ((X.Wir g).p g i) = true := by
  cases i; exacts [Or.inl hg, (H.u2 g hg).1, (H.u2 g hg).2]

/-- a meets all T constraints iff it is a tableau of Rec(s,dg;tau(a),nu(a)) = 1 -/
theorem tableau_iff (H : X.WF) (a : Fin T → Bool) : X.Sat s dg a ↔ X.IsRecord s dg a := by
  constructor
  · intro hs
    have e : a = tab X.Wir s dg a := funext (eq_tab H.topo (fun g => (Con_iff.1 (hs g)).1) (fun _ _ => rfl))
    have o : ∀ g, (X.Wir g).out = true → tab X.Wir s dg a g = true := fun g hg => e ▸ (Con_iff.1 (hs g)).2 hg
    exact ⟨e, H.cV s dg a ▸ o _ ((H.outs _).2 (Or.inl rfl)), (H.cR s dg a).1 (o _ ((H.outs _).2 (Or.inr rfl)))⟩
  · rintro ⟨e, hV, hR⟩ g
    rw [Con_iff]; refine ⟨?_, fun ho => ?_⟩
    · have := tab_val (s := s) (dg := dg) (inp := a) H.topo g
      rw [← e] at this; exact this
    · show a g = true
      rw [e]; rcases (H.outs g).1 ho with rfl | rfl
      · rw [H.cV]; exact hV
      · exact (H.cR s dg a).2 hR
theorem J_bad {ys : Fin (K+1) → YI → Bool} (hb : ¬ ∀ j, X.Good s (ys j) = true) : X.Good s (ys (X.J s ys)) = false := by
  unfold J
  cases hf : (List.finRange (K+1)).find? (fun j => !X.Good s (ys j)) with
  | none => exact absurd (fun j => by simpa using List.find?_eq_none.1 hf j (List.mem_finRange j)) hb
  | some j => simpa using List.find?_some hf

/-! Records -/
/-- Check and not Good: B outputs an accepted record -/
theorem check_gives_record (H : X.WF) {o : Obj T YI DI PI CT} (hc : X.Check o) (hy : X.Good s o.tau.y = false) :
    X.Rec s X.dgs (X.B s o).1 (X.B s o).2 := by
  unfold B; split
  · next g hg =>
    refine ⟨hc.2, hy, H.compW _ _, fun i => ?_, by simpa [nuAt] using List.find?_some hg⟩
    rw [hc.1]; exact H.compC _ _
  · next hg =>
    exact ((tableau_iff (s := s) (dg := X.dgs) H (fun u => X.Dec s (o.D u))).1
      fun g => by simpa using List.find?_eq_none.1 hg g (List.mem_finRange g)).2
/-- C does not contain V: the wires of RecNu used by out_u depend on the table only through U0 and U2 -/
theorem wire2_local (H : X.WF) (Wir' : Fin T → Entry T KI DI) (nu : NI → Bool)
    (hW : ∀ g, X.U2 g = true ∨ X.U0 g = true → X.Wir g = Wir' g) (u : Fin T) (hu : X.U2 u = true) :
    X.wire2 s dg y h nu u = tab Wir' s dg (X.asg dg ⟨y, h, fun _ => false⟩ nu) u := by
  refine tab_local (fun g => X.U2 g = true ∨ X.U0 g = true) H.topo (fun g hg => ?_) hW (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) u (Or.inl hu)
  rcases hg with h2 | h0
  · exact H.u2 g h2
  · have ng : (X.Wir g).ty ≠ .gate := by
      cases hr : X.role g with
      | y i => rw [H.fy g i hr]; exact fun e => by cases e
      | h i => rw [H.fh g i hr]; exact fun e => by cases e
      | dg i => rw [H.fd g i hr]; exact fun e => by cases e
      | _ => simp [U0, hr] at h0
    rw [(H.nong g ng).1, (H.nong g ng).2]; exact ⟨Or.inr h0, Or.inr h0⟩
theorem overwrite_ok (H : X.WF) {yJ : YI → Bool} {hJ : DI → Bool} {nu0 : NI → Bool} {Wl : I3 → Bool}
    (hR : X.RecNu s dg yJ hJ (X.dec nu0)) (b1 : X.U2 g = false → Con s0 dg (X.Wir g) Wl = true)
    (b2 : ∀ i, X.U0 ((X.Wir g).p g i) = true → Wl i = X.bit0 dg yJ hJ ((X.Wir g).p g i)) :
    Con s dg (X.Wir g) (fun i => if X.U2 ((X.Wir g).p g i) = false then Wl i
      else X.wire2 s dg yJ hJ nu0 ((X.Wir g).p g i)) = true := by
  cases hg : X.U2 g with
  | false =>
    rw [funext fun i => if_pos (p_U1 H hg i), Con_nokey (s' := s0) (fun i => H.u1k g i hg)]; exact b1 hg
  | true =>
    have : (fun i => if X.U2 ((X.Wir g).p g i) = false then Wl i else X.wire2 s dg yJ hJ nu0 ((X.Wir g).p g i)) =
        fun i => X.wire2 s dg yJ hJ nu0 ((X.Wir g).p g i) := funext fun i => by
      rcases p_U2 H hg i with h2 | h0
      · rw [if_neg (by simp [h2])]
      · rw [if_pos (H.u0 _ h0), wire2, tab_U0 H _ _ h0]; exact b2 i h0
    rw [this, Con_iff]; refine ⟨tab_val H.topo g, fun ho => ?_⟩
    have hg2 : g = X.o2 := ((H.outs g).1 ho).resolve_left (fun e => by rw [e, H.uV] at hg; simp at hg)
    show X.wire2 s dg yJ hJ nu0 g = true
    rw [hg2, wire2, H.cR, tauOf_asg H, nuOf_asg H]; exact hR
/-! The templates, and one instance of the step circuit -/
section Templates
variable (X) (s) (dg) (ys : Fin (K+1) → YI → Bool) (hs : Fin (K+1) → DI → Bool)
/-- the block n decrypts to a claim that is violating for the root of the first bad child -/
def vio (n : NI → CT) : Prop := X.Viol s dg (hs (X.J s ys)) (X.dec (fun k => X.Dec s (n k)))
def leafT (nus : Fin (K+1) → Nu T KI DI CT Pa) (k : NI) : Bool := X.enc (nus (X.J s ys)) k
open Classical in
noncomputable def nodeT (a b : NI → CT) (k : NI) : Bool := if X.vio s dg ys hs a then X.Dec s (a k) else X.Dec s (b k)
open Classical in
noncomputable def cellT (r : NI → CT) (p : Fin T) (d : Fin (K+1) → CT) (om : Fin (K+1) → Bool) : Bool :=
  if X.Good s (ys (X.J s ys)) = true then false
  else if X.vio s dg ys hs r then (if X.U2 p = false then om (X.J s ys)
    else X.wire2 s dg (ys (X.J s ys)) (hs (X.J s ys)) (fun k => X.Dec s (r k)) p)
  else X.Dec s (d (X.J s ys))
end Templates
variable (X) in
/-- Lemma 1 at the key s: evaluated and fresh cells decrypt to the template's output -/
structure DecExact (E : Ev T K KI DI YI NI CT Pa Rn) (s : KI → Bool) : Prop where
  leaf : ∀ ys hs nus k, X.Dec s (E.leaf ys hs nus k) = X.leafT s ys nus k
  node : ∀ dg ys hs a b k, X.Dec s (E.node dg ys hs a b k) = X.nodeT s dg ys hs a b k
  cell : ∀ dg ys hs r p d om rho, X.Dec s (E.cell dg ys hs r p d om rho) = X.cellT s dg ys hs r p d om
  fresh : ∀ mu rho, X.Dec s (E.fresh mu rho) = mu
end Sys
namespace Ev
variable (E : Ev T K KI DI YI NI CT Pa Rn) (dg : DI → Bool) (ys : Fin (K+1) → YI → Bool) (hs : Fin (K+1) → DI → Bool)
/-- (A): the block at height n on the path from leaf g, whose turns are the bits of g from the lowest up -/
def climb (g : ℕ) (sib : ℕ → NI → CT) (l : NI → CT) : ℕ → NI → CT
  | 0 => l
  | n+1 => if g / 2^n % 2 = 0 then E.node dg ys hs (climb g sib l n) (sib n) else E.node dg ys hs (sib n) (climb g sib l n)
/-- the tree of a tournament: block z at height n -/
def tree (lf : ℕ → NI → CT) : ℕ → ℕ → NI → CT
  | 0, z => lf z
  | n+1, z => E.node dg ys hs (tree lf n (2*z)) (tree lf n (2*z+1))
def sibling (z : ℕ) : ℕ := if z % 2 = 0 then z + 1 else z - 1
theorem climb_tree (lf : ℕ → NI → CT) (g n : ℕ) :
    E.climb dg ys hs g (fun n => E.tree dg ys hs lf n (sibling (g / 2^n))) (lf g) n = E.tree dg ys hs lf n (g / 2^n) := by
  induction n with
  | zero => simp [climb, tree]
  | succ n ih =>
    have e : g / 2^(n+1) = g / 2^n / 2 := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    rw [climb, ih, e, tree, sibling]
    generalize g / 2^n = z
    split
    · rw [show 2 * (z / 2) = z by omega]
    · rw [show 2 * (z / 2) + 1 = z by omega, show 2 * (z / 2) = z - 1 by omega]
end Ev
namespace Sys
variable {X : Sys T K KI DI YI NI PI CT Pa Wt} {E : Ev T K KI DI YI NI CT Pa Rn} {s : KI → Bool} {dg h : DI → Bool}
  {ys : Fin (K+1) → YI → Bool} {hs : Fin (K+1) → DI → Bool} {g : Fin T} {w : InstW T K KI DI NI CT Pa Rn}
section
variable (X E dg h ys hs g w)
/-- the winning block that instance g computes -/
def root : NI → CT :=
  E.climb dg ys hs g.val w.sib (E.leaf ys hs fun j => ⟨g, w.e, w.p0, w.d j, w.dp j⟩) X.δ
/-- the three new cells that instance g computes -/
def newCell (i : I3) : CT :=
  E.cell dg ys hs (X.root E dg ys hs g w) (w.e.p g i) (fun j => w.d j i) (fun j => w.om j i) (w.rho i)
/-- w passes the checks (O), (B1), (B2) and (C) of instance g of C[dg,h,chi], with chi = (ys,hs); (A) is in root -/
structure Passes : Prop where
  oe : X.OpenW dg g w.e w.p0
  od : ∀ j i, X.OpenC (hs j) (w.e.p g i) (w.d j i) (w.dp j i)
  b1 : X.U2 g = false → ∀ j, Con s0 dg w.e (w.om j) = true
  b2 : ∀ j i, X.U0 (w.e.p g i) = true → w.om j i = X.bit0 dg (ys j) (hs j) (w.e.p g i)
  oc : ∀ i, X.OpenC h (w.e.p g i) (X.newCell E dg ys hs g w i) (w.cp i)
/-- instance g is satisfiable -/
def OneInst : Prop := ∃ w, X.Passes E dg h ys hs g w
end

theorem climb_vio (F : X.DecExact E s) {z : ℕ} {sib : ℕ → NI → CT} {l : NI → CT} (v : X.vio s dg ys hs l) (n : ℕ) :
    X.vio s dg ys hs (E.climb dg ys hs z sib l n) := by
  induction n with
  | zero => exact v
  | succ n ih =>
    rw [Ev.climb]; split
    · unfold vio; rw [funext fun k => (F.node ..).trans (if_pos ih)]; exact ih
    · by_cases v' : X.vio s dg ys hs (sib n)
      · unfold vio; rw [funext fun k => (F.node ..).trans (if_pos v')]; exact v'
      · unfold vio; rw [funext fun k => (F.node ..).trans (if_neg v')]; exact ih
/-- Lemma 7, first part: with a bad child and the true entry, constraint g holds on the three new cells -/
theorem one_inst_local (H : X.WF) (F : X.DecExact E s) (l : X.Passes E dg h ys hs g w)
    (hJ : X.Good s (ys (X.J s ys)) = false) (e2 : w.e = X.Wir g) :
    Con s dg w.e (fun i => X.Dec s (X.newCell E dg ys hs g w i)) = true := by
  have hn : ¬ (X.Good s (ys (X.J s ys)) = true) := by simp [hJ]
  unfold newCell
  by_cases v : X.vio s dg ys hs (X.root E dg ys hs g w)
  · rw [funext fun i => ((F.cell ..).trans (if_neg hn)).trans (if_pos v), e2]
    exact overwrite_ok H (Wl := w.om (X.J s ys)) ⟨hJ, v⟩ (fun hg => e2 ▸ l.b1 hg _) (fun i h0 => e2 ▸ l.b2 _ i (e2 ▸ h0))
  · rw [funext fun i => ((F.cell ..).trans (if_neg hn)).trans (if_neg v)]
    refine Classical.byContradiction fun hv => v (climb_vio F ?_ _)
    unfold vio; rw [funext fun k => F.leaf ..]
    show X.Viol s dg _ (X.dec (X.enc _))
    rw [H.dec_enc]; exact ⟨l.oe, l.od _, Bool.eq_false_iff.2 hv⟩
/-- Lemma 7, second part: a bad child, binding on p(g) and a violating claim at g make instance g unsatisfiable -/
theorem one_inst_false (H : X.WF) (F : X.DecExact E s)
    (hJ : X.Good s (ys (X.J s ys)) = false) {nu : Nu T KI DI CT Pa} (hv : X.Viol s X.dgs h nu)
    (bW : X.BindW X.dgs nu.g) (bC : ∀ i, X.BindC h ((X.Wir nu.g).p nu.g i)) : ¬ X.OneInst E X.dgs h ys hs nu.g := by
  rintro ⟨w, l⟩
  have e1 : nu.e = X.Wir nu.g := bW _ _ _ _ hv.1 (H.compW _ _)
  have e2 : w.e = X.Wir nu.g := bW _ _ _ _ l.oe (H.compW _ _)
  have e3 : nu.c = X.newCell E X.dgs ys hs nu.g w := funext fun i => bC i _ _ _ _ (e1 ▸ hv.2.1 i) (e2 ▸ l.oc i)
  have hc := hv.2.2
  rw [e3, e1, ← e2, one_inst_local H F l hJ e2] at hc; simp at hc

/-! A hop: steps 2 to 5 of Maul. None of these definitions takes the key. -/
section Hop
variable (X E) [NeZero T] (os : Fin (K+1) → Obj T YI DI PI CT) (rho : Fin T → Rn)
def kidY (j : Fin (K+1)) : YI → Bool := (os j).tau.y
def kidH (j : Fin (K+1)) : DI → Bool := (os j).tau.h
/-- step 2: the run of V on child j, with 0 on U2 -/
def hopRun (j : Fin (K+1)) (p : Fin T) : Bool :=
  if X.U2 p = false then tab X.Wir s0 X.dgs (X.asg X.dgs (os j).tau (fun _ => false)) p else false
/-- step 3: the tournament -/
def hopTree : ℕ → ℕ → NI → CT :=
  E.tree X.dgs (kidY os) (kidH os) fun z => E.leaf (kidY os) (kidH os) fun j => X.nuAt (os j).D (Fin.ofNat T z)
/-- step 4: the new array -/
def hopArray (p : Fin T) : CT :=
  E.cell X.dgs (kidY os) (kidH os) (X.hopTree E os X.δ 0) p (fun j => (os j).D p) (fun j => X.hopRun os j p) (rho p)
/-- step 5: the witness for instance g -/
def hopWit (g : Fin T) : InstW T K KI DI NI CT Pa Rn :=
  ⟨X.Wir g, X.pathW X.Wir g, fun j i => (os j).D ((X.Wir g).p g i), fun j i => X.pathC (os j).D ((X.Wir g).p g i),
    fun j i => X.hopRun os j ((X.Wir g).p g i), fun n => X.hopTree E os n (Ev.sibling (g.val / 2^n)),
    fun i => rho ((X.Wir g).p g i), fun i => X.pathC (X.hopArray E os rho) ((X.Wir g).p g i)⟩
variable {X E os}
theorem hop_cell (H : X.WF) (g : Fin T) (i : I3) :
    X.newCell E X.dgs (kidY os) (kidH os) g (X.hopWit E os rho g) i = X.hopArray E os rho ((X.Wir g).p g i) := by
  have r : X.root E X.dgs (kidY os) (kidH os) g (X.hopWit E os rho g) = X.hopTree E os X.δ 0 := by
    have := E.climb_tree X.dgs (kidY os) (kidH os)
      (fun z => E.leaf (kidY os) (kidH os) fun j => X.nuAt (os j).D (Fin.ofNat T z)) g.val X.δ
    rw [Fin.ofNat_val_eq_self, Nat.div_eq_of_lt (H.size ▸ g.2)] at this
    exact this
  unfold newCell; rw [r]; rfl
/-- Theorem 1 for the instances: on valid children, the hop's witness passes every instance, whatever the evaluation
functions and the randomness are. -/
theorem one_inst_complete (H : X.WF) (hc : ∀ j, X.Check (os j)) (g : Fin T) :
    X.Passes E X.dgs (X.HT (X.hopArray E os rho)) (kidY os) (kidH os) g (X.hopWit E os rho g) := by
  refine ⟨H.compW _ _, fun j i => ?_, fun hg j => ?_, fun j i h0 => ?_, fun i => ?_⟩
  · show X.OpenC (os j).tau.h _ _ _
    rw [(hc j).1]; exact H.compC _ _
  · show Con s0 X.dgs (X.Wir g) (fun i => X.hopRun os j ((X.Wir g).p g i)) = true
    unfold hopRun; rw [funext fun i => if_pos (p_U1 H hg i), Con_iff]; refine ⟨tab_val H.topo g, fun ho => ?_⟩
    have e : g = X.oV := ((H.outs g).1 ho).resolve_right (fun e => by rw [e, H.uR] at hg; simp at hg)
    show tab X.Wir s0 X.dgs _ g = true
    rw [e, H.cV, tauOf_asg H]; exact (hc j).2
  · exact (if_pos (H.u0 _ h0)).trans (tab_U0 H _ _ h0)
  · rw [hop_cell rho H]; exact H.compC _ _
/-- The invariant of Section G: if a hop on valid children makes a bad payload, then its array decrypts to a record. -/
theorem hop_records (H : X.WF) (F : X.DecExact E s) (C : X.Closed s) (hc : ∀ j, X.Check (os j)) {y : YI → Bool} {xi : Wt}
    (m : X.Mrg y (kidY os) xi) (hy : X.Good s y = false) : X.Sat s X.dgs (fun u => X.Dec s (X.hopArray E os rho u)) := fun g => by
  have := one_inst_local H F (one_inst_complete rho H hc g)
    (J_bad fun hj => absurd ((C.2 _ _ _ m hj).symm.trans hy) (by simp)) rfl
  rwa [funext fun i => congrArg (X.Dec s) (hop_cell rho H g i)] at this
end Hop

end Sys
/-! A satisfying instance: T=128, arity 2, one key bit, an 82-gate NAND circuit for RecNu, a hash binding position 0,
an unsound V (accepts when the bit pi is 1). -/
namespace WiredExample
deriving instance DecidableEq for Ty, Entry, Role
abbrev U := Fin 1
def gl : List (Nat × Nat) := [(14,0),(14,38),(0,38),(39,40),(15,0),(15,42),(0,42),(43,44),(16,0),(16,46),(0,46),(47,48),(1,0),(1,50),(0,50),(51,52),(10,10),(11,11),(12,12),(13,13),(45,49),(11,58),(55,12),(59,60),(12,3),(56,0),(62,63),(11,41),(55,64),(65,66),(10,61),(54,67),(68,69),(41,70),(41,71),(70,71),(72,73),(74,74),(41,41),(13,76),(75,77),(14,2),(14,79),(2,79),(80,81),(7,82),(15,2),(15,84),(2,84),(85,86),(8,87),(16,2),(16,89),(2,89),(90,91),(9,92),(54,55),(94,94),(95,56),(96,96),(97,57),(98,98),(99,8),(100,100),(101,9),(102,102),(103,3),(103,104),(3,104),(105,106),(7,107),(53,53),(109,108),(110,110),(111,83),(112,112),(113,88),(114,114),(115,93),(116,116),(117,78),(118,118)]
def opnd (g : Nat) : Option (Nat × Nat) :=
  if g = 5 then some (4,4) else if g = 6 then some (5,5) else if 38 ≤ g then gl[g-38]? else none
def Wir (g : Fin 128) : Entry 128 U U := match opnd g.val with
  | some (u, v) => ⟨.gate, decide (g.val = 6 ∨ g.val = 119), Fin.ofNat 128 u, Fin.ofNat 128 v⟩
  | none => ⟨if g.val = 0 then .key 0 else if g.val = 3 then .dig 0 else if g.val = 127 then .const true else .free, false, g, g⟩
def role (g : Fin 128) : Role U U (Fin 31) U :=
  if g.val = 1 then .y 0 else if g.val = 2 then .h 0 else if g.val = 3 then .dg 0 else if g.val = 4 then .pi 0
  else if 7 ≤ g.val ∧ g.val < 38 then .nu (Fin.ofNat 31 (g.val - 7)) else .other
def estar : Entry 128 U U := ⟨.key 0, false, 0, 0⟩
def num (b0 b1 b2 b3 b4 b5 b6 : Bool) : Nat :=
  b0.toNat + 2*b1.toNat + 4*b2.toNat + 8*b3.toNat + 16*b4.toNat + 32*b5.toNat + 64*b6.toNat
def decF (z : Bool) (n : Nat) : Fin 128 := if z then 0 else if n % 128 = 0 then 1 else Fin.ofNat 128 n
def decT (t1 t2 t3 : Bool) : Ty U U :=
  if t1 then (if t2 then .gate else .const t3) else (if t2 then .free else if t3 then .dig 0 else .key 0)
def encT : Ty U U → Bool × Bool × Bool
  | .key _ => (false, false, false) | .dig _ => (false, false, true) | .free => (false, true, false)
  | .const b => (true, false, b) | .gate => (true, true, false)
def c3 (a b c : Bool) : I3 → Bool | .one => a | .two => b | .three => c
def enc (nu : Nu 128 U U Bool Unit) (k : Fin 31) : Bool :=
  ([decide (nu.g = 0), decide (nu.e.u = 0), decide (nu.e.v = 0), (encT nu.e.ty).1, (encT nu.e.ty).2.1, (encT nu.e.ty).2.2,
    nu.e.out, nu.c .one, nu.c .two, nu.c .three, nu.g.val.testBit 0, nu.g.val.testBit 1, nu.g.val.testBit 2, nu.g.val.testBit 3, nu.g.val.testBit 4, nu.g.val.testBit 5, nu.g.val.testBit 6,
    nu.e.u.val.testBit 0, nu.e.u.val.testBit 1, nu.e.u.val.testBit 2, nu.e.u.val.testBit 3, nu.e.u.val.testBit 4, nu.e.u.val.testBit 5, nu.e.u.val.testBit 6,
    nu.e.v.val.testBit 0, nu.e.v.val.testBit 1, nu.e.v.val.testBit 2, nu.e.v.val.testBit 3, nu.e.v.val.testBit 4, nu.e.v.val.testBit 5, nu.e.v.val.testBit 6]).getD k.val false
def dec (x : Fin 31 → Bool) : Nu 128 U U Bool Unit :=
  ⟨decF (x 0) (num (x 10) (x 11) (x 12) (x 13) (x 14) (x 15) (x 16)),
   ⟨decT (x 3) (x 4) (x 5), x 6, decF (x 1) (num (x 17) (x 18) (x 19) (x 20) (x 21) (x 22) (x 23)),
    decF (x 2) (num (x 24) (x 25) (x 26) (x 27) (x 28) (x 29) (x 30))⟩, (), c3 (x 7) (x 8) (x 9), fun _ => ()⟩
def sk : U → Bool := fun _ => true
def X : Sys 128 1 U U U (Fin 31) U Bool Unit Unit where
  Dec s c := xor c (s 0)
  HT D := fun _ => D 0
  pathC _ _ := ()
  OpenC h p c _ := p = 0 → c = h 0
  HTW W := fun _ => decide (W 0 = estar)
  pathW _ _ := ()
  OpenW dg g e _ := g = 0 → decide (e = estar) = dg 0
  enc := enc
  dec := dec
  Base y _ := y 0 = false
  Mrg y ys _ := y 0 = xor (xor (ys 0 0) true && xor (ys 1 0) true) true
  Good s y := xor (y 0) (s 0)
  V _ t := t.pi 0
  Wir := Wir
  role := role
  U2 g := decide (g.val = 0 ∨ (7 ≤ g.val ∧ g.val ≤ 119))
  py _ := 1
  ph _ := 2
  pn i := Fin.ofNat 128 (7 + i.val)
  pp _ := 4
  oV := 6
  o2 := 119
  δ := 7
/-- the toy's evaluation applies the template at the key and encrypts the result -/
noncomputable def E : Ev 128 1 U U U (Fin 31) Bool Unit Unit where
  leaf ys _ nus k := xor (X.leafT sk ys nus k) true
  node dg ys hs a b k := xor (X.nodeT sk dg ys hs a b k) true
  cell dg ys hs r p d om _ := xor (X.cellT sk dg ys hs r p d om) true
  fresh mu _ := xor mu true
def dF (g : Fin 128) : Fin 128 := decF (decide (g = 0)) (num (g.val.testBit 0) (g.val.testBit 1) (g.val.testBit 2) (g.val.testBit 3) (g.val.testBit 4) (g.val.testBit 5) (g.val.testBit 6))
theorem dF_eq : ∀ g, dF g = g := by decide +kernel
theorem dT_eq (t : Ty U U) : decT (encT t).1 (encT t).2.1 (encT t).2.2 = t := by
  cases t with
  | key i => rw [Subsingleton.elim i 0]; rfl
  | dig i => rw [Subsingleton.elim i 0]; rfl
  | _ => rfl
theorem dec_enc (nu : Nu 128 U U Bool Unit) : dec (enc nu) = nu := by
  obtain ⟨g, ⟨ty, o, u, v⟩, p0, c, pa⟩ := nu
  have h1 : dec (enc ⟨g, ⟨ty, o, u, v⟩, p0, c, pa⟩) = ⟨dF g, ⟨decT (encT ty).1 (encT ty).2.1 (encT ty).2.2, o, dF u, dF v⟩,
    (), c3 (c .one) (c .two) (c .three), fun _ => ()⟩ := rfl
  have h2 : c3 (c .one) (c .two) (c .three) = c := funext fun i => by cases i <;> rfl
  rw [h1, dF_eq, dF_eq, dF_eq, dT_eq, h2]
theorem decF_zero (z : Bool) (n : Nat) : decF z n = 0 ↔ z = true := by
  unfold decF; cases z
  · by_cases h : n % 128 = 0
    · simp [h]
    · simp [h, Fin.ext_iff]
  · simp
theorem topo : ∀ g, (Wir g).ty = .gate → (Wir g).u.val < g.val ∧ (Wir g).v.val < g.val := by decide +kernel
theorem not1 : ∀ {a o : Bool}, (o = !(a && a)) → o = !a := by decide
theorem and2 : ∀ {a b n o : Bool}, (n = !(a && b)) → (o = !(n && n)) → o = (a && b) := by decide
theorem xor4 : ∀ {a b n x y o : Bool}, (n = !(a && b)) → (x = !(a && n)) → (y = !(b && n)) → (o = !(x && y)) →
  o = xor a b := by decide
theorem mux3 : ∀ {a b c n x y o : Bool}, (x = !(c && a)) → (y = !(n && b)) → (o = !(x && y)) → (n = !c) →
  o = bif c then a else b := by decide
def isE (zu zv t1 t2 t3 o : Bool) : Bool := (((((!t1 && !t2) && !t3) && !o) && zu) && zv)
def nCon (s dg t1 t2 t3 o a1 a2 a3 : Bool) : Bool :=
  !((!(xor a1 (bif t1 then (bif t2 then !(a2 && a3) else t3) else (bif t2 then a1 else bif t3 then dg else s)))) && !(o && !a1))
def F (s dg y h zg zu zv c1 c2 c3 E N : Bool) : Bool :=
  ((((((!(xor y s)) && !(zg && xor E dg)) && !(zg && xor c1 h)) && !(zu && xor c2 h)) && !(zv && xor c3 h)) && N)
theorem circ (s dg : U → Bool) (a : Fin 128 → Bool) : tab Wir s dg a 6 = a 4 ∧ tab Wir s dg a 119 =
    F (s 0) (dg 0) (a 1) (a 2) (a 7) (a 8) (a 9) (a 14) (a 15) (a 16) (isE (a 8) (a 9) (a 10) (a 11) (a 12) (a 13))
      (nCon (s 0) (dg 0) (a 10) (a 11) (a 12) (a 13) (xor (a 14) (s 0)) (xor (a 15) (s 0)) (xor (a 16) (s 0))) := by
  have G : ∀ g u v, ((Wir g).ty = .gate ∧ (Wir g).u = u ∧ (Wir g).v = v) →
      tab Wir s dg a g = !(tab Wir s dg a u && tab Wir s dg a v) := by
    rintro g u v ⟨h1, rfl, rfl⟩; exact tab_gate h1 (topo g h1)
  have I : ∀ g, (Wir g).ty = .free → tab Wir s dg a g = a g := fun g => tab_free
  have i0 : tab Wir s dg a 0 = s 0 := tab_key (by decide +kernel)
  have i3 : tab Wir s dg a 3 = dg 0 := tab_dig (by decide +kernel)
  generalize tab Wir s dg a = t at G I i0 i3 ⊢
  have i1 : t 1 = a 1 := I 1 (by decide +kernel)
  have i2 : t 2 = a 2 := I 2 (by decide +kernel)
  have i4 : t 4 = a 4 := I 4 (by decide +kernel)
  have i7 : t 7 = a 7 := I 7 (by decide +kernel)
  have i8 : t 8 = a 8 := I 8 (by decide +kernel)
  have i9 : t 9 = a 9 := I 9 (by decide +kernel)
  have i10 : t 10 = a 10 := I 10 (by decide +kernel)
  have i11 : t 11 = a 11 := I 11 (by decide +kernel)
  have i12 : t 12 = a 12 := I 12 (by decide +kernel)
  have i13 : t 13 = a 13 := I 13 (by decide +kernel)
  have i14 : t 14 = a 14 := I 14 (by decide +kernel)
  have i15 : t 15 = a 15 := I 15 (by decide +kernel)
  have i16 : t 16 = a 16 := I 16 (by decide +kernel)
  have m5 : t 5 = !t 4 := not1 (G 5 4 4 (by decide +kernel))
  have m6 : t 6 = !t 5 := not1 (G 6 5 5 (by decide +kernel))
  have m41 : t 41 = xor (t 14) (t 0) := xor4 (G 38 14 0 (by decide +kernel)) (G 39 14 38 (by decide +kernel)) (G 40 0 38 (by decide +kernel)) (G 41 39 40 (by decide +kernel))
  have m45 : t 45 = xor (t 15) (t 0) := xor4 (G 42 15 0 (by decide +kernel)) (G 43 15 42 (by decide +kernel)) (G 44 0 42 (by decide +kernel)) (G 45 43 44 (by decide +kernel))
  have m49 : t 49 = xor (t 16) (t 0) := xor4 (G 46 16 0 (by decide +kernel)) (G 47 16 46 (by decide +kernel)) (G 48 0 46 (by decide +kernel)) (G 49 47 48 (by decide +kernel))
  have m53 : t 53 = xor (t 1) (t 0) := xor4 (G 50 1 0 (by decide +kernel)) (G 51 1 50 (by decide +kernel)) (G 52 0 50 (by decide +kernel)) (G 53 51 52 (by decide +kernel))
  have m54 : t 54 = !t 10 := not1 (G 54 10 10 (by decide +kernel))
  have m55 : t 55 = !t 11 := not1 (G 55 11 11 (by decide +kernel))
  have m56 : t 56 = !t 12 := not1 (G 56 12 12 (by decide +kernel))
  have m57 : t 57 = !t 13 := not1 (G 57 13 13 (by decide +kernel))
  have m58 : t 58 = !(t 45 && t 49) := (G 58 45 49 (by decide +kernel))
  have m61 : t 61 = bif t 11 then t 58 else t 12 := mux3 (G 59 11 58 (by decide +kernel)) (G 60 55 12 (by decide +kernel)) (G 61 59 60 (by decide +kernel)) m55
  have m64 : t 64 = bif t 12 then t 3 else t 0 := mux3 (G 62 12 3 (by decide +kernel)) (G 63 56 0 (by decide +kernel)) (G 64 62 63 (by decide +kernel)) m56
  have m67 : t 67 = bif t 11 then t 41 else t 64 := mux3 (G 65 11 41 (by decide +kernel)) (G 66 55 64 (by decide +kernel)) (G 67 65 66 (by decide +kernel)) m55
  have m70 : t 70 = bif t 10 then t 61 else t 67 := mux3 (G 68 10 61 (by decide +kernel)) (G 69 54 67 (by decide +kernel)) (G 70 68 69 (by decide +kernel)) m54
  have m74 : t 74 = xor (t 41) (t 70) := xor4 (G 71 41 70 (by decide +kernel)) (G 72 41 71 (by decide +kernel)) (G 73 70 71 (by decide +kernel)) (G 74 72 73 (by decide +kernel))
  have m75 : t 75 = !t 74 := not1 (G 75 74 74 (by decide +kernel))
  have m76 : t 76 = !t 41 := not1 (G 76 41 41 (by decide +kernel))
  have m77 : t 77 = !(t 13 && t 76) := (G 77 13 76 (by decide +kernel))
  have m78 : t 78 = !(t 75 && t 77) := (G 78 75 77 (by decide +kernel))
  have m82 : t 82 = xor (t 14) (t 2) := xor4 (G 79 14 2 (by decide +kernel)) (G 80 14 79 (by decide +kernel)) (G 81 2 79 (by decide +kernel)) (G 82 80 81 (by decide +kernel))
  have m83 : t 83 = !(t 7 && t 82) := (G 83 7 82 (by decide +kernel))
  have m87 : t 87 = xor (t 15) (t 2) := xor4 (G 84 15 2 (by decide +kernel)) (G 85 15 84 (by decide +kernel)) (G 86 2 84 (by decide +kernel)) (G 87 85 86 (by decide +kernel))
  have m88 : t 88 = !(t 8 && t 87) := (G 88 8 87 (by decide +kernel))
  have m92 : t 92 = xor (t 16) (t 2) := xor4 (G 89 16 2 (by decide +kernel)) (G 90 16 89 (by decide +kernel)) (G 91 2 89 (by decide +kernel)) (G 92 90 91 (by decide +kernel))
  have m93 : t 93 = !(t 9 && t 92) := (G 93 9 92 (by decide +kernel))
  have m95 : t 95 = (t 54 && t 55) := and2 (G 94 54 55 (by decide +kernel)) (G 95 94 94 (by decide +kernel))
  have m97 : t 97 = (t 95 && t 56) := and2 (G 96 95 56 (by decide +kernel)) (G 97 96 96 (by decide +kernel))
  have m99 : t 99 = (t 97 && t 57) := and2 (G 98 97 57 (by decide +kernel)) (G 99 98 98 (by decide +kernel))
  have m101 : t 101 = (t 99 && t 8) := and2 (G 100 99 8 (by decide +kernel)) (G 101 100 100 (by decide +kernel))
  have m103 : t 103 = (t 101 && t 9) := and2 (G 102 101 9 (by decide +kernel)) (G 103 102 102 (by decide +kernel))
  have m107 : t 107 = xor (t 103) (t 3) := xor4 (G 104 103 3 (by decide +kernel)) (G 105 103 104 (by decide +kernel)) (G 106 3 104 (by decide +kernel)) (G 107 105 106 (by decide +kernel))
  have m108 : t 108 = !(t 7 && t 107) := (G 108 7 107 (by decide +kernel))
  have m109 : t 109 = !t 53 := not1 (G 109 53 53 (by decide +kernel))
  have m111 : t 111 = (t 109 && t 108) := and2 (G 110 109 108 (by decide +kernel)) (G 111 110 110 (by decide +kernel))
  have m113 : t 113 = (t 111 && t 83) := and2 (G 112 111 83 (by decide +kernel)) (G 113 112 112 (by decide +kernel))
  have m115 : t 115 = (t 113 && t 88) := and2 (G 114 113 88 (by decide +kernel)) (G 115 114 114 (by decide +kernel))
  have m117 : t 117 = (t 115 && t 93) := and2 (G 116 115 93 (by decide +kernel)) (G 117 116 116 (by decide +kernel))
  have m119 : t 119 = (t 117 && t 78) := and2 (G 118 117 78 (by decide +kernel)) (G 119 118 118 (by decide +kernel))
  constructor
  · rw [m6, m5, i4, Bool.not_not]
  · simp only [F, isE, nCon, m41, m45, m49, m53, m54, m55, m56, m57, m58, m61, m64, m67, m70, m74, m75, m76, m77, m78, m82, m83, m87, m88, m92, m93, m95, m97, m99, m101, m103, m107, m108, m109, m111, m113, m115, m117, m119, i0, i1, i2, i3, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16]

theorem all3 {P : I3 → Prop} : (∀ i, P i) ↔ P .one ∧ P .two ∧ P .three :=
  ⟨fun h => ⟨h _, h _, h _⟩, fun h i => by cases i; exacts [h.1, h.2.1, h.2.2]⟩
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 200000 in
theorem Fspec : ∀ s dg y h zg zu zv c1 c2 c3 E N : Bool, F s dg y h zg zu zv c1 c2 c3 E N = true ↔
    (xor y s = false ∧ (zg = true → E = dg) ∧ ((zg = true → c1 = h) ∧ (zu = true → c2 = h) ∧ (zv = true → c3 = h)) ∧
      (!N) = false) := by decide +kernel
theorem isE_spec (zu zv t1 t2 t3 o : Bool) (n m : Nat) :
    decide ((⟨decT t1 t2 t3, o, decF zu n, decF zv m⟩ : Entry 128 U U) = estar) = isE zu zv t1 t2 t3 o := by
  have : ((⟨decT t1 t2 t3, o, decF zu n, decF zv m⟩ : Entry 128 U U) = estar) ↔
      (decT t1 t2 t3 = .key 0 ∧ o = false ∧ zu = true ∧ zv = true) := by
    rw [estar, Entry.mk.injEq, decF_zero, decF_zero]
  have aux : ∀ zu zv t1 t2 t3 o : Bool, (decT t1 t2 t3 = .key 0 ∧ o = false ∧ zu = true ∧ zv = true) ↔
      isE zu zv t1 t2 t3 o = true := by decide +kernel
  exact Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (this.trans (aux ..)))
theorem con_spec (s dg : U → Bool) (t1 t2 t3 o : Bool) (u v : Fin 128) (b : I3 → Bool) :
    Con s dg ⟨decT t1 t2 t3, o, u, v⟩ b = !nCon (s 0) (dg 0) t1 t2 t3 o (b .one) (b .two) (b .three) := by
  cases t1 <;> cases t2 <;> cases t3 <;> simp only [Con, decT, Ty.val, Bool.false_eq_true, if_true, if_false] <;>
    generalize s 0 = x <;> generalize dg 0 = y <;> generalize b .one = p <;> generalize b .two = q <;>
    generalize b .three = r <;> revert o x y p q r <;> decide
theorem wf : X.WF where
  size := rfl
  compC := by rintro D g rfl; rfl
  compW := by rintro W g rfl; rfl
  dec_enc := dec_enc
  topo := topo
  nong := by decide +kernel
  ry := by decide +kernel
  rh := by decide +kernel
  rn := by decide +kernel
  rp := by decide +kernel
  fy := by decide +kernel
  fh := by decide +kernel
  fn := by decide +kernel
  fp := by decide +kernel
  fd := by decide +kernel
  u0 := by decide +kernel
  upi := by decide +kernel
  unu := by decide +kernel
  u1 := by decide +kernel
  u1k := by decide +kernel
  u2 := by decide +kernel
  outs := by decide +kernel
  uV := by decide +kernel
  uR := by decide +kernel
  cV := fun s dg a => (circ s dg a).1
  cR := fun s dg a => by
    refine ((congrArg (fun b => b = true) (circ s dg a).2).to_iff.trans (Fspec ..)).trans ?_
    refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_))
    · exact imp_congr (decF_zero _ _).symm (by rw [← isE_spec]; exact Iff.rfl)
    · rw [all3]
      exact and_congr (imp_congr (decF_zero _ _).symm Iff.rfl) (and_congr (imp_congr (decF_zero _ _).symm Iff.rfl)
        (imp_congr (decF_zero _ _).symm Iff.rfl))
    · exact (congrArg (fun b => b = false) (con_spec s dg _ _ _ _ _ _ (fun i => X.Dec s ((X.nuOf a).c i)))).to_iff.symm
theorem xx (b : Bool) : xor (xor b true) true = b := by cases b <;> rfl
theorem dec_exact : X.DecExact E sk := ⟨fun _ _ _ _ => xx _, fun _ _ _ _ _ _ => xx _, fun _ _ _ _ _ _ _ _ => xx _, fun _ _ => xx _⟩
theorem closed : X.Closed sk := by
  refine ⟨fun y w h => ?_, fun y ys w h hj => ?_⟩
  · show xor (y 0) true = true; rw [show y 0 = false from h]; rfl
  · have h0 : xor (ys 0 0) true = true := hj 0
    have h1 : xor (ys 1 0) true = true := hj 1
    show xor (y 0) true = true
    rw [show y 0 = _ from h, h0, h1]; rfl
/-- a forged object: y not Good, pi accepted, D violates constraint 0 -/
def forged : Obj 128 U U U Bool := ⟨⟨fun _ => true, fun _ => true, fun _ => true⟩, fun _ => true⟩
/-- an honest base object -/
def fine : Obj 128 U U U Bool := ⟨⟨fun _ => false, fun _ => true, fun _ => true⟩, fun _ => true⟩
def kids : Fin 2 → Obj 128 U U U Bool := fun j => if j = 0 then fine else forged
theorem kids_ok : ∀ j, X.Check (kids j) := fun j => by unfold kids; split <;> exact ⟨rfl, rfl⟩
/-- the toy hash binds the table's root at 0, and every root at the positions that entry 0 names -/
theorem binds_zero (h : U → Bool) : X.BindW X.dgs 0 ∧ ∀ i, X.BindC h ((X.Wir 0).p 0 i) := by
  have d1 : X.dgs 0 = true := by decide +kernel
  refine ⟨fun e e' _ _ h h' => ?_, fun i c c' _ _ h h' => ?_⟩
  · exact (of_decide_eq_true ((h rfl).trans d1)).trans (of_decide_eq_true ((h' rfl).trans d1)).symm
  · have : (X.Wir 0).p 0 i = 0 := by cases i <;> decide +kernel
    exact (h this).trans (h' this).symm
theorem forged_at_zero : (X.B sk forged).2.g = 0 := by decide +kernel
theorem kid_bad : X.Good sk (Sys.kidY kids (X.J sk (Sys.kidY kids))) = false := by decide +kernel
/-- the array of a hop on an honest and a forged child, and on two honest children -/
noncomputable def arrBad : Fin 128 → Bool := X.hopArray E kids fun _ => ()
noncomputable def arrGood : Fin 128 → Bool := X.hopArray E (fun _ => fine) fun _ => ()
/-- A hop on a forged child satisfies all instances and writes a record. For the forged root, the instance that B names is unsatisfiable. -/
theorem nonvac_one_inst :
    (∀ g, X.OneInst E X.dgs (X.HT arrBad) (Sys.kidY kids) (Sys.kidH kids) g) ∧
    X.Sat sk X.dgs (fun u => X.Dec sk (arrBad u)) ∧
    ¬ X.OneInst E X.dgs (X.B sk forged).1.h (Sys.kidY kids) (Sys.kidH kids) (X.B sk forged).2.g :=
  ⟨fun g => ⟨_, Sys.one_inst_complete _ wf kids_ok g⟩,
    Sys.hop_records _ wf dec_exact closed kids_ok (y := fun _ => true) (xi := ()) rfl rfl,
    Sys.one_inst_false wf dec_exact kid_bad (Sys.check_gives_record wf (o := forged) ⟨rfl, rfl⟩ rfl).2.2
      (forged_at_zero ▸ (binds_zero (fun _ => true)).1) (forged_at_zero ▸ (binds_zero _).2)⟩
/-- Lemma 7 needs binding: at index 1, where the toy hash binds nothing, a violating claim and a bad child leave the instance satisfiable. -/
theorem binding_needed : ∃ nu, X.Viol sk X.dgs (X.HT arrBad) nu ∧
    X.OneInst E X.dgs (X.HT arrBad) (Sys.kidY kids) (Sys.kidH kids) nu.g :=
  ⟨⟨1, ⟨.const true, false, 1, 1⟩, (), fun _ => true, fun _ => ()⟩,
    ⟨fun h => absurd h (by decide), fun i h => absurd h (by cases i <;> decide), rfl⟩, nonvac_one_inst.1 1⟩
/-- Lemma 7 needs a bad child: after a hop on good children the array decrypts to zeros, which violate constraint 0,
where the hash binds, and instance 0 is satisfiable. -/
theorem bad_child_needed : X.Viol sk X.dgs (X.HT arrGood) (X.nuAt arrGood 0) ∧
    X.OneInst E X.dgs (X.HT arrGood) (Sys.kidY fun _ => fine) (Sys.kidH fun _ => fine) 0 := by
  refine ⟨⟨wf.compW _ _, fun i => wf.compC _ _, ?_⟩, _, Sys.one_inst_complete _ wf (fun _ => ⟨rfl, rfl⟩) 0⟩
  have z : ∀ u, X.Dec sk (arrGood u) = false := fun u => (dec_exact.cell ..).trans (if_pos rfl)
  show Con sk X.dgs (X.Wir 0) (fun i => X.Dec sk (arrGood ((X.Wir 0).p 0 i))) = false
  rw [funext fun i => z ((X.Wir 0).p 0 i)]; decide +kernel
end WiredExample
#print axioms Sys.tableau_iff
#print axioms Sys.check_gives_record
#print axioms Sys.wire2_local
#print axioms Sys.one_inst_local
#print axioms Sys.one_inst_false
#print axioms Sys.one_inst_complete
#print axioms Sys.hop_records
#print axioms WiredExample.wf
#print axioms WiredExample.dec_exact
#print axioms WiredExample.closed
#print axioms WiredExample.nonvac_one_inst
#print axioms WiredExample.binding_needed
#print axioms WiredExample.bad_child_needed
end ViolationRecursion.SelfIncriminating
