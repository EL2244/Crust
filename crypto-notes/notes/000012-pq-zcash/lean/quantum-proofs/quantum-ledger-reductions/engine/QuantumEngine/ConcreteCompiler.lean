import QuantumEngine.CompilerPoints
/-! The compiler in concrete form: points, chained messages, tree paths and Check give all clauses of Data.Hyp but those of the IOP. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical
/-- A body: messages, and for each column a path of lb links that ends in the column's leaf. -/
structure Body (Msg Pl : Type) (lb : ℕ) where
  msg : ℕ → Msg
  path : Pl → Fin lb → Msg
/-- The parts of Data that the compiler does not fix.  top m p is the top node over column p in the first message,
kid p l s the digest of link l inside the link above, opn the columns that the coins name, bd the reader's body. -/
structure Cmp (A St Dg Lk Oth K Rs : Type) (k r n lb : ℕ) where
  F : Fmt A (Vl K k Rs) St Dg Lk Oth r n
  (Lab Msg Pl Col Wit : Type)
  [fLab : Fintype Lab] [fMsg : Fintype Msg] [fPl : Fintype Pl] [dPl : DecidableEq Pl] [dMsg : DecidableEq Msg]
  m0 : Msg
  (h hd hw up : Msg → Dg)
  top : Msg → Pl → Dg
  kid : Pl → ℕ → Msg → Dg
  col : Option (Fin lb → Msg) → Col
  rd : Lab → ℕ
  ok : Lab → ℕ → Finset (Vl K k Rs)
  eps : Lab → ℕ → ℝ
  opn : Lab → (ℕ → Vl K k Rs) → Finset Pl
  /-- the reading, a function of (ty, x); the label of other points -/
  rdg : St → Bas A (Pnt St Dg Lk Oth r) (Vl K k Rs) → Lab
  l0 : Lab
  bd : Pnt St Dg Lk Oth r → Bas A (Pnt St Dg Lk Oth r) (Vl K k Rs) → Body Msg Pl lb
  /-- the type under which the body is parsed, and any further test -/
  ty : Pnt St Dg Lk Oth r → Bas A (Pnt St Dg Lk Oth r) (Vl K k Rs) → Lab
  more : Pnt St Dg Lk Oth r → Lab → Bas A (Pnt St Dg Lk Oth r) (Vl K k Rs) → Prop
  Dn : Lab → (Pl → Col) → (ℕ → Msg) → (ℕ → Vl K k Rs) → Prop
  B : Lab → ℕ → (Pl → Col) → (ℕ → Msg) → (ℕ → Vl K k Rs) → Finset (Vl K k Rs)
  dec : Lab → (Pl → Col) → (ℕ → Msg) → (ℕ → Vl K k Rs) → Wit
  Rel : Lab → Msg → Wit → Prop
  sym : Lab → Msg → K
  Om : Lab → Wit → Fin k → K
  Oms : Lab → (Pl → Col) → Fin k → K
  y0 : Lab → (Pl → Col) → Rs → K
  valid : Pnt St Dg Lk Oth r × Msg × Lab → Finset (Fin k → K)
  Brk : Pnt St Dg Lk Oth r × Msg × Lab → Bas A (Pnt St Dg Lk Oth r) (Vl K k Rs) → Wit → Msg × Msg
attribute [instance] Cmp.fLab Cmp.fMsg Cmp.fPl Cmp.dPl Cmp.dMsg
namespace Cmp
variable {W X Y St Dg Lk Oth K Rs : Type} {k r n lb : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype St]
  [Fintype Dg] [Fintype Lk] [Fintype Oth] [DecidableEq (Pnt St Dg Lk Oth r)] [Fintype K] [Field K] [CharP K 2] [DecidableEq K]
  [Fintype Rs] [DecidableEq Rs] (C : Cmp (W × DB X Y) St Dg Lk Oth K Rs k r n lb)
def chains (m : C.Msg) : Chains C.Pl (Fin lb → C.Msg) C.Msg Dg :=
  ⟨fun v l => if c : l < lb then v ⟨l, c⟩ else C.m0, fun _ => lb, C.top m, C.kid⟩
/-- Check: the stub holds the cut digests, messages are chained, opened paths hang from the top nodes, and the
verifier accepts on the opened columns. -/
structure Check (Z : C.Lab) (ds : Fin (r + 1) → Dg) (ρ : ℕ → Vl K k Rs) (y : Body C.Msg C.Pl lb) : Prop where
  dg : ∀ i : Fin (r + 1), i < C.rd Z → C.hd (y.msg i) = ds i
  chain : ∀ i, i + 1 < C.rd Z → C.h (y.msg i) = C.up (y.msg (i + 1))
  tree : ∀ p ∈ C.opn Z ρ, ∀ l < lb, C.h ((C.chains (y.msg 0)).lk (y.path p) l)
    = (C.chains (y.msg 0)).dig p l (pf (C.chains (y.msg 0)).lk l (y.path p))
  acc : C.Dn Z (fun p => C.col (some (y.path p))) y.msg ρ
def data : Data (sig2 W X Y (Pnt St Dg Lk Oth r) K Rs k) :=
  { C with
    Dg := Dg
    Vv := Fin lb → C.Msg
    fst := C.F.fst
    lvl := Fmt.lvl
    below := C.F.below
    shows := C.F.shows
    pt := C.F.pt
    Sel := fun z Z b => (∃ f, C.F.Loc z (C.rd Z) (C.ok Z) b f ∧ C.Check Z f.ds (fun i => b.2 (C.F.pt z i b.1)) (C.bd z b)) ∧
      C.opn (C.ty z b) = C.opn Z ∧ C.more z Z b
    lab := fun z b => z.elim (fun x => C.rdg x.1 b) fun _ => C.l0
    msg := fun z b => (C.bd z b).msg
    opens := fun z b => C.opn (C.ty z b) fun i => b.2 (C.F.pt z i b.1)
    val := fun z b => (C.bd z b).path
    dig := C.F.dig
    ch := fun m _ => C.chains m }
/-- What is left to the IOP. -/
structure Iop (t : ℕ) : Prop where
  rd_pos : ∀ Z, 0 < C.rd Z
  rd_le : ∀ Z, C.rd Z ≤ r + 1
  ok_ne : ∀ Z i, (C.ok Z i).Nonempty
  few : ∀ Z ρ, (C.opn Z ρ).card ≤ t
  loc : ∀ Z f f' m ρ, (∀ p ∈ C.opn Z ρ, f' p = f p) → C.Dn Z f m ρ → C.Dn Z f' m ρ
  B_loc : ∀ Z i f m m' ρ ρ', (∀ j ≤ i, m j = m' j) → (∀ j < i, ρ j = ρ' j) → C.B Z i f m ρ = C.B Z i f m' ρ'
  B_dens : ∀ Z i f m ρ, ((C.ok Z i ∩ C.B Z i f m ρ).card : ℝ) ≤ C.eps Z i * (C.ok Z i).card
  CK : ∀ Z f m ρ, C.data.good Z f m ρ → C.Rel Z (m 0) (C.dec Z f m ρ)
variable {C}
theorem Iop.hyp {t : ℕ} (o : C.Iop t) : C.data.Hyp (r + 1) n t lb where
  rd_pos := o.rd_pos
  rd_le := o.rd_le
  lvl_fst := C.F.lvl_fst
  lvl_below := C.F.lvl_below
  ok_ne := o.ok_ne
  lab_fst z b := by cases z <;> rfl
  count b := by
    convert Fmt.count (F := C.F) (fun z => C.data.Sel z (C.data.lab z b) b) b.1 fun z ⟨⟨f, l, _⟩, _⟩ => ⟨f, l.2.1, l.2.2.1⟩
  pt0 _ Z _ := fun ⟨⟨_, l, _⟩, _⟩ => (l.facts (o.rd_le Z)).1
  shown _ Z _ := fun ⟨⟨_, l, _⟩, _⟩ i hi => ((l.facts (o.rd_le Z)).2 i hi).1
  only _ _ _ := fun ⟨⟨_, l, _⟩, _⟩ => l.only
  zero _ Z _ := fun ⟨⟨_, l, _⟩, _⟩ i hi => ((l.facts (o.rd_le Z)).2 i hi).2.1
  links _ Z _ := fun ⟨⟨_, l, _⟩, _⟩ i hi => ((l.facts (o.rd_le Z)).2 i hi).2.2.1
  dg _ Z _ := fun ⟨⟨_, l, c⟩, _⟩ i hi => (c.dg ⟨i, hi.trans_le (o.rd_le Z)⟩ hi).trans ((l.facts (o.rd_le Z)).2 i hi).2.2.2.symm
  chain _ _ _ := fun ⟨⟨_, _, c⟩, _⟩ => c.chain
  opens_le _ _ _ _ := o.few _ _
  len _ _ _ := le_rfl
  tree _ _ _ := fun ⟨⟨_, _, c⟩, e, _⟩ p hp => c.tree p (e ▸ hp)
  inj _ _ _ _ _ _ p _ _ e := funext fun l => (dif_pos l.2).symm.trans ((e l l.2).trans (dif_pos l.2))
  check _ Z _ f := fun ⟨⟨_, _, c⟩, e, _⟩ a => o.loc Z _ f _ _ (fun p hp => a p (show p ∈ C.opn _ _ from e ▸ hp)) c.acc
  B_loc := o.B_loc
  B_dens := o.B_dens
  CK := o.CK
omit [DecidableEq (Pnt St Dg Lk Oth r)] in
/-- The points shown are payment points. -/
theorem shows_pay {z a} (s : C.F.shows z a) : z.isLeft := by obtain ⟨-, _, _, -, _, -, -, rfl⟩ := s; rfl
end Cmp

end QueryEngine
