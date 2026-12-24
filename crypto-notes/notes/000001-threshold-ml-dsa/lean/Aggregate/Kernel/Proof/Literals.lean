import Aggregate.Circuit.Statement.Fidelity.BoolHalf
import Aggregate.Circuit.Statement.Fidelity.Link
import Aggregate.Circuit.Statement.Fidelity.Opening
import Aggregate.Circuit.Statement.Fidelity.Rows
import Aggregate.Kernel.Proof.Base
/-! # Values written out

A piece names the value that it gives. `Eqb` tests equality. `Lit` also serves values with parts that steer no row:
`put` takes the tested parts from the written value and the others from the value itself. For transcripts, paths and
opened rows it tests the lengths of lists. `rep` writes long regular lists in a few words. -/
open Aggregate.Iop.Fidelity.BoolHalf Aggregate.Iop.Fidelity.Opening Aggregate.Iop.Fidelity.Paths

namespace Aggregate.Iop.Fidelity.Kernel

def both (a b : Bool) : Bool := cond a b false

theorem both_iff {a b : Bool} : both a b = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> simp [both]

class Eqb (α : Type) where
  test : α → α → Bool
  sound : ∀ a l, test a l = true → a = l

class Lit (α : Type) where
  put : α → α → α
  test : α → α → Bool
  sound : ∀ a l, test a l = true → put a l = a

class Shf (α : Type) where
  sh : (Nat → Nat) → α → α

@[reducible] def ghost (α : Type) : Lit α := ⟨fun a _ => a, fun _ _ => true, fun _ _ _ => rfl⟩

noncomputable section

def eqQ (p q : Q) : Bool :=
  both (Nat.beq (nv p.a) (nv q.a)) (both (Nat.beq (nv p.b) (nv q.b))
    (both (Nat.beq (nv p.c) (nv q.c)) (Nat.beq (nv p.d) (nv q.d))))

theorem nv_inj {x y : UInt64} (h : Nat.beq (nv x) (nv y) = true) : x = y :=
  UInt64.toNat_inj.1 (Nat.eq_of_beq_eq_true h)

instance : Eqb Q := ⟨eqQ, fun a l h => by
  simp only [eqQ, both_iff] at h
  exact congr (congr (congr (congrArg Q.mk (nv_inj h.1)) (nv_inj h.2.1)) (nv_inj h.2.2.1)) (nv_inj h.2.2.2)⟩
instance : Eqb Nat := ⟨Nat.beq, fun _ _ h => Nat.eq_of_beq_eq_true h⟩
instance : Eqb Unit := ⟨fun _ _ => true, fun _ _ _ => rfl⟩
instance : Eqb Bool := ⟨fun a b => cond a b (cond b false true), fun a b h => by
  cases a <;> cases b <;> simp_all⟩

def all2 {α : Type} (t : α → α → Bool) (a : List α) : List α → Bool :=
  List.rec (fun l => List.rec true (fun _ _ _ => false) l)
    (fun x _ ih l => List.rec false (fun y r _ => cond (t x y) (ih r) false) l) a

theorem all2_cons {α : Type} {t : α → α → Bool} {x y : α} {a l : List α} :
    all2 t (x :: a) (y :: l) = true ↔ t x y = true ∧ all2 t a l = true := both_iff

theorem all2_eq {α : Type} {t : α → α → Bool} (ht : ∀ x y, t x y = true → x = y) :
    ∀ a l, all2 t a l = true → a = l
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | _ :: a, _ :: l, h => by rw [ht _ _ (all2_cons.1 h).1, all2_eq ht a l (all2_cons.1 h).2]

instance {α : Type} [Eqb α] : Eqb (List α) := ⟨all2 Eqb.test, all2_eq Eqb.sound⟩

instance {α β : Type} [Eqb α] [Eqb β] : Eqb (α × β) :=
  ⟨fun a l => both (Eqb.test a.1 l.1) (Eqb.test a.2 l.2), fun _ _ h =>
    Prod.ext (Eqb.sound _ _ (both_iff.1 h).1) (Eqb.sound _ _ (both_iff.1 h).2)⟩

def eqTerm (a l : Nat × Q) : Bool :=
  Prod.rec (fun v c => Prod.rec (fun w d => cond (Nat.beq v w) (eqQ c d) false) l) a

instance (priority := high) : Eqb (List (Nat × Q)) := ⟨all2 eqTerm, all2_eq fun a l h =>
  Prod.ext (Nat.eq_of_beq_eq_true (both_iff.1 h).1) (Eqb.sound a.2 l.2 (both_iff.1 h).2)⟩

def opt2 {α : Type} (t : α → α → Bool) : Option α → Option α → Bool
  | none, none => true
  | some x, some y => t x y
  | _, _ => false

instance {α : Type} [Eqb α] : Eqb (Option α) := ⟨opt2 Eqb.test, fun a l h => by
  cases a <;> cases l <;> first | rfl | exact congrArg some (Eqb.sound _ _ h) | exact nomatch h⟩

instance : Eqb (Top.Weights Q) where
  test | .eq a, .eq l => Eqb.test a l | .table a, .table l => Eqb.test a l | _, _ => false
  sound a l h := by
    cases a <;> cases l <;> first | exact congrArg _ (Eqb.sound _ _ h) | exact nomatch h

instance : Eqb (Hx Q) where
  test | .lin a, .lin l => Eqb.test a l
       | .prod a b, .prod l m => both (Eqb.test a l) (Eqb.test b m) | _, _ => false
  sound a l h := by
    cases a <;> cases l <;> first
      | exact congrArg _ (Eqb.sound _ _ h)
      | exact congr (congrArg _ (Eqb.sound _ _ (both_iff.1 h).1)) (Eqb.sound _ _ (both_iff.1 h).2)
      | exact nomatch h

instance (priority := high) ofEqb {α : Type} [Eqb α] : Lit α :=
  ⟨fun _ l => l, Eqb.test, fun _ _ h => (Eqb.sound _ _ h).symm⟩

instance litProd {α β : Type} [Lit α] [Lit β] : Lit (α × β) :=
  ⟨fun a l => (Lit.put a.1 l.1, Lit.put a.2 l.2),
    fun a l => both (Lit.test a.1 l.1) (Lit.test a.2 l.2), fun _ _ h =>
    Prod.ext (Lit.sound _ _ (both_iff.1 h).1) (Lit.sound _ _ (both_iff.1 h).2)⟩

def putList {α : Type} (f : α → α → α) (l : List α) : List α → List α :=
  List.rec (fun _ => []) (fun y _ ih a => f (a.headD y) y :: ih a.tail) l

instance litList {α : Type} [Lit α] : Lit (List α) where
  put a l := putList Lit.put l a
  test := all2 Lit.test
  sound a := by
    induction a with
    | nil => intro l h; cases l <;> first | rfl | exact nomatch h
    | cons x a ih =>
      intro l h
      cases l with
      | nil => exact nomatch h
      | cons y l =>
        show Lit.put x y :: putList Lit.put l a = x :: a
        rw [Lit.sound _ _ (all2_cons.1 h).1, ih l (all2_cons.1 h).2]

instance {α : Type} [Lit α] : Lit (Option α) where
  put a l := l.map fun y => Lit.put (a.getD y) y
  test := opt2 Lit.test
  sound a l h := by
    cases a <;> cases l <;> first | rfl | exact congrArg some (Lit.sound _ _ h) | exact nomatch h

def upTo (t : Nat → Bool) (n : Nat) : Bool := Nat.rec true (fun i r => cond (t i) r false) n

theorem upTo_lt {t : Nat → Bool} : ∀ {n}, upTo t n = true → ∀ i, i < n → t i = true
  | 0, _, _, h => nomatch h
  | n + 1, h, i, hi => by
    have h' : t n = true ∧ upTo t n = true := both_iff.1 h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with a | a
    · exact upTo_lt h'.2 i a
    · exact a ▸ h'.1

def bound (l : Nat → List (Nat × Q)) : Nat := ((l 1000).headD (0, q0)).1

instance : Lit (Nat → List (Nat × Q)) where
  put a l := fun i => cond (Nat.ble (bound l) i) (a i) (l i)
  test a l := upTo (fun i => Eqb.test (a i) (l i)) (bound l)
  sound a l h := funext fun i => by
    cases e : Nat.ble (bound l) i with
    | true => rfl
    | false => exact (Eqb.sound _ _ (upTo_lt h i (Nat.lt_of_not_le fun x => by
        rw [Nat.ble_eq_true_of_le x] at e; exact nomatch e))).symm

end

abbrev L : Type := List (Nat × Q)
abbrev LL : Type := List L

def ofL (n : Nat) (l : List (Lc Q)) (i : Nat) : List (Nat × Q) :=
  cond (Nat.beq i 1000) [(n, q0)] (l.getD i [(9223372036854775808, q1)])

def wd64 (n : Nat) : UInt64 := mk64 (Nat.mod n 18446744073709551616) (Nat.mod_lt _ (by decide))
def q4 (a b c d : Nat) : Q := ⟨wd64 a, wd64 b, wd64 c, wd64 d⟩

noncomputable section

instance : Shf Nat := ⟨fun _ a => a⟩
instance : Shf Bool := ⟨fun _ a => a⟩
instance : Shf Unit := ⟨fun _ a => a⟩
instance : Shf Q := ⟨fun _ a => a⟩

def onto {α : Type} (f : α → α) (l rest : List α) : List α :=
  @List.rec _ (fun _ => List α) rest (fun x _ r => f x :: r) l

instance {α : Type} [Shf α] : Shf (List α) := ⟨fun g l => onto (Shf.sh g) l []⟩
instance {α : Type} [Shf α] : Shf (Option α) := ⟨fun g => Option.map (Shf.sh g)⟩
instance {α β : Type} [Shf α] [Shf β] : Shf (α × β) := ⟨fun g a => (Shf.sh g a.1, Shf.sh g a.2)⟩

def shLc (g : Nat → Nat) (l : L) : L :=
  @List.rec _ (fun _ => L) [] (fun t _ r => @Prod.rec _ _ (fun _ => L) (fun v c => (g v, c) :: r) t) l

instance (priority := high) : Shf (List (Nat × Q)) := ⟨shLc⟩
instance : Shf (Nat → List (Nat × Q)) := ⟨fun g a i => cond (Nat.beq i 1000) (a i) (shLc g (a i))⟩
instance : Shf (Top.Weights Q) := ⟨fun g => fun | .eq a => .eq (Shf.sh g a) | .table a => .table (Shf.sh g a)⟩
instance : Shf (Hx Q) := ⟨fun g => fun | .lin a => .lin (shLc g a) | .prod a b => .prod (shLc g a) (shLc g b)⟩

def mv (up : Bool) (w u a s v : Nat) : Nat :=
  @Bool.rec (fun _ => Nat → Nat) (Nat.sub v) (Nat.add v) up
    (@Bool.rec (fun _ => Nat) (@Bool.rec (fun _ => Nat) w u (Nat.ble (nat_lit 1152921504606846976) v))
      (@Bool.rec (fun _ => Nat) a s (Nat.ble (nat_lit 3458764513820540928) v))
      (Nat.ble (nat_lit 2305843009213693952) v))

def repWith {α : Type} (sh : (Nat → Nat) → α → α) (base : List α) (m : Nat) (up : Bool) (w u a s : Nat)
    (rest : List α) : List α :=
  @Nat.rec (fun _ => Nat → List α) (fun _ => rest) (fun _ ih k => @List.rec _ (fun _ => List α)
    (@Nat.rec (fun _ => List α) [] (fun j _ => ih (Nat.succ j)) (Nat.succ k))
    (fun x _ r => sh (mv up (Nat.mul k w) (Nat.mul k u) (Nat.mul k a) (Nat.mul k s)) x :: r) base) m 0

def rep {α : Type} [Shf α] := @repWith α Shf.sh
def rp := repWith shLc

end

def V (v : Nat) : List (Nat × Q) := [(v, q1)]
def J (v : Nat) : List (Nat × Q) := [(v, q1), (Nat.add v 1, qy), (Nat.add v 2, qy2), (Nat.add v 3, qy3)]

def Vc (v : Nat) (r : L) : L := (v, q1) :: r
def Jc (v : Nat) (r : L) : L := (v, q1) :: (Nat.add v 1, qy) :: (Nat.add v 2, qy2) :: (Nat.add v 3, qy3) :: r
def Kc (v : Nat) (r : L) : L := Jc (Nat.add 1152921504606846976 v) r
def S0 : L := [(3458764513820540928, q1)]

def U (v : Nat) : L := V (Nat.add 1152921504606846976 v)
def JU (v : Nat) : L := J (Nat.add 1152921504606846976 v)
abbrev E : LL := []
abbrev Z : L := []
abbrev ap {α : Type} (a b : List α) : List α := a ++ b
abbrev bM {α β : Type} (p : M Q α) (f : α → M Q β) : M Q β := p >>= f
abbrev bT {α β : Type} (p : Transcript.T Q α) (f : α → Transcript.T Q β) : Transcript.T Q β := p >>= f
abbrev pM {α : Type} (a : α) : M Q α := pure a
abbrev pT {α : Type} (a : α) : Transcript.T Q α := pure a

noncomputable section

class Spn (α : Type) where
  lit : Lit α

@[reducible] def sp1 : Lit LL := @litList _ (ghost L)
@[reducible] def sp2 : Lit (List LL) := @litList _ sp1
@[reducible] def sp3 : Lit (List (List LL)) := @litList _ sp2

@[reducible] def spTr : Lit (Transcript.Tr Q) where
  put a l := ⟨a.cap, a.msg, a.icap, a.src, a.id, a.slots, a.sq, a.j, a.called, Lit.put a.drawn l.drawn, (sp3).put a.log l.log⟩
  test a l := both (Lit.test a.drawn l.drawn) ((sp3).test a.log l.log)
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1⟩ := h
    exact congr (congr (congr (congr (congr (congr (congr (congr (congr (congr (congrArg Transcript.Tr.mk rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) (Lit.sound _ _ h0)) ((sp3).sound _ _ h1)

@[reducible] def spOpn : Lit (Opn Q) where
  put a l := ⟨a.tree, a.bits, (sp1).put a.row l.row, (sp2).put a.kids l.kids⟩
  test a l := both ((sp1).test a.row l.row) ((sp2).test a.kids l.kids)
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1⟩ := h
    exact congr (congr (congr (congrArg Opn.mk rfl) rfl) ((sp1).sound _ _ h0)) ((sp2).sound _ _ h1)

@[reducible] def spOpns : Lit (List (Opn Q)) := @litList _ spOpn

@[reducible] def spQv : Lit (Qv Q) where
  put a l := ⟨a.bits, a.sels, a.cur, a.parts, (sp2).put a.rows l.rows, (sp3).put a.kids l.kids⟩
  test a l := both ((sp2).test a.rows l.rows) ((sp3).test a.kids l.kids)
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1⟩ := h
    exact congr (congr (congr (congr (congr (congrArg Qv.mk rfl) rfl) rfl) rfl) ((sp2).sound _ _ h0)) ((sp3).sound _ _ h1)

@[reducible] def spQvs : Lit (List (Qv Q)) := @litList _ spQv

@[reducible] def spOut : Lit (Out Q) where
  put a l := ⟨a.capA, a.capB, (spQvs).put a.set0 l.set0, (spQvs).put a.setA l.setA, (spQvs).put a.set1 l.set1, (spQvs).put a.setB l.setB⟩
  test a l := both ((spQvs).test a.set0 l.set0) (both ((spQvs).test a.setA l.setA) (both ((spQvs).test a.set1 l.set1) ((spQvs).test a.setB l.setB)))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    exact congr (congr (congr (congr (congr (congrArg Out.mk rfl) rfl) ((spQvs).sound _ _ h0)) ((spQvs).sound _ _ h1)) ((spQvs).sound _ _ h2)) ((spQvs).sound _ _ h3)

@[reducible] def spInner : Lit (Top.Leaves Q (Out Q)) where
  put a l := ⟨a.table, a.wires, a.message, a.com, a.clear, a.spare, a.cap1, a.cap2, a.cap3, (spOpns).put a.opened l.opened, (spOut).put a.rest l.rest⟩
  test a l := both ((spOpns).test a.opened l.opened) ((spOut).test a.rest l.rest)
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1⟩ := h
    exact congr (congr (congr (congr (congr (congr (congr (congr (congr (congr (congrArg Top.Leaves.mk rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) ((spOpns).sound _ _ h0)) ((spOut).sound _ _ h1)

instance : Spn (Out Q) := ⟨spOut⟩
instance : Spn (Top.Leaves Q (Out Q) × L × LL × Transcript.Tr Q) :=
  ⟨@litProd _ _ spInner (@litProd _ _ (ghost L) (@litProd _ _ (ghost LL) spTr))⟩

instance : Lit (Transcript.Tr Q) where
  put a l := ⟨Lit.put a.cap l.cap, Lit.put a.msg l.msg, Lit.put a.icap l.icap, Lit.put a.src l.src, Lit.put a.id l.id, Lit.put a.slots l.slots, Lit.put a.sq l.sq, Lit.put a.j l.j, Lit.put a.called l.called, Lit.put a.drawn l.drawn, (sp3).put a.log l.log⟩
  test a l := both (Lit.test a.cap l.cap) (both (Lit.test a.msg l.msg) (both (Lit.test a.icap l.icap) (both (Lit.test a.src l.src) (both (Lit.test a.id l.id) (both (Lit.test a.slots l.slots) (both (Lit.test a.sq l.sq) (both (Lit.test a.j l.j) (both (Lit.test a.called l.called) (both (Lit.test a.drawn l.drawn) ((sp3).test a.log l.log))))))))))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
    exact congr (congr (congr (congr (congr (congr (congr (congr (congr (congr (congrArg Transcript.Tr.mk (Lit.sound _ _ h0)) (Lit.sound _ _ h1)) (Lit.sound _ _ h2)) (Lit.sound _ _ h3)) (Lit.sound _ _ h4)) (Lit.sound _ _ h5)) (Lit.sound _ _ h6)) (Lit.sound _ _ h7)) (Lit.sound _ _ h8)) (Lit.sound _ _ h9)) ((sp3).sound _ _ h10)

instance : Shf (Transcript.Tr Q) := ⟨fun g a => ⟨Shf.sh g a.cap, Shf.sh g a.msg, Shf.sh g a.icap, Shf.sh g a.src, Shf.sh g a.id, Shf.sh g a.slots, Shf.sh g a.sq, Shf.sh g a.j, Shf.sh g a.called, Shf.sh g a.drawn, a.log⟩⟩

instance {β : Type} [Lit β] : Lit (Paths.Path Q β) where
  put a l := ⟨Lit.put a.row l.row, Lit.put a.bits l.bits, Lit.put a.sels l.sels, Lit.put a.cur l.cur, Lit.put a.out l.out, (sp2).put a.kids l.kids⟩
  test a l := both (Lit.test a.row l.row) (both (Lit.test a.bits l.bits) (both (Lit.test a.sels l.sels) (both (Lit.test a.cur l.cur) (both (Lit.test a.out l.out) ((sp2).test a.kids l.kids)))))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    exact congr (congr (congr (congr (congr (congrArg Paths.Path.mk (Lit.sound _ _ h0)) (Lit.sound _ _ h1)) (Lit.sound _ _ h2)) (Lit.sound _ _ h3)) (Lit.sound _ _ h4)) ((sp2).sound _ _ h5)

instance {β : Type} [Shf β] : Shf (Paths.Path Q β) := ⟨fun g a => ⟨Shf.sh g a.row, Shf.sh g a.bits, Shf.sh g a.sels, Shf.sh g a.cur, Shf.sh g a.out, a.kids⟩⟩

instance : Lit (Qv Q) where
  put a l := ⟨Lit.put a.bits l.bits, Lit.put a.sels l.sels, Lit.put a.cur l.cur, Lit.put a.parts l.parts, (sp2).put a.rows l.rows, (sp3).put a.kids l.kids⟩
  test a l := both (Lit.test a.bits l.bits) (both (Lit.test a.sels l.sels) (both (Lit.test a.cur l.cur) (both (Lit.test a.parts l.parts) (both ((sp2).test a.rows l.rows) ((sp3).test a.kids l.kids)))))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    exact congr (congr (congr (congr (congr (congrArg Qv.mk (Lit.sound _ _ h0)) (Lit.sound _ _ h1)) (Lit.sound _ _ h2)) (Lit.sound _ _ h3)) ((sp2).sound _ _ h4)) ((sp3).sound _ _ h5)

instance : Shf (Qv Q) := ⟨fun g a => ⟨Shf.sh g a.bits, Shf.sh g a.sels, Shf.sh g a.cur, Shf.sh g a.parts, a.rows, a.kids⟩⟩

instance : Lit (Opn Q) where
  put a l := ⟨Lit.put a.tree l.tree, a.bits, Lit.put a.row l.row, (sp2).put a.kids l.kids⟩
  test a l := both (Lit.test a.tree l.tree) (both (Lit.test a.row l.row) ((sp2).test a.kids l.kids))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2⟩ := h
    exact congr (congr (congr (congrArg Opn.mk (Lit.sound _ _ h0)) rfl) (Lit.sound _ _ h1)) ((sp2).sound _ _ h2)

instance : Shf (Opn Q) := ⟨fun g a => ⟨Shf.sh g a.tree, a.bits, Shf.sh g a.row, a.kids⟩⟩

instance : Eqb (Opened Q) where
  test a l := both (Eqb.test a.wd l.wd) (both (Eqb.test a.cap l.cap) (both (Eqb.test a.col0 l.col0) (Eqb.test a.weights l.weights)))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    exact congr (congr (congr (congrArg Opened.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)

instance : Shf (Opened Q) := ⟨fun g a => ⟨Shf.sh g a.wd, Shf.sh g a.cap, Shf.sh g a.col0, Shf.sh g a.weights⟩⟩

instance : Eqb (QuerySet Q) where
  test a l := both (Eqb.test a.tag l.tag) (both (Eqb.test a.dl l.dl) (both (Eqb.test a.dn l.dn) (both (Eqb.test a.n l.n) (both (Eqb.test a.depth l.depth) (both (Eqb.test a.capb l.capb) (both (Eqb.test a.steps l.steps) (both (Eqb.test a.fam l.fam) (both (Eqb.test a.words l.words) (Eqb.test a.trees l.trees)))))))))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    exact congr (congr (congr (congr (congr (congr (congr (congr (congr (congrArg QuerySet.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)) (Eqb.sound _ _ h4)) (Eqb.sound _ _ h5)) (Eqb.sound _ _ h6)) (Eqb.sound _ _ h7)) (Eqb.sound _ _ h8)) (Eqb.sound _ _ h9)

instance : Shf (QuerySet Q) := ⟨fun g a => ⟨Shf.sh g a.tag, Shf.sh g a.dl, Shf.sh g a.dn, Shf.sh g a.n, Shf.sh g a.depth, Shf.sh g a.capb, Shf.sh g a.steps, Shf.sh g a.fam, Shf.sh g a.words, Shf.sh g a.trees⟩⟩

instance {β : Type} [Spn β] : Lit (Left Q β) where
  put a l := ⟨Lit.put a.claims l.claims, Lit.put a.slot l.slot, Lit.put a.row l.row, Lit.put a.value l.value, (Spn.lit).put a.rest l.rest⟩
  test a l := both (Lit.test a.claims l.claims) (both (Lit.test a.slot l.slot) (both (Lit.test a.row l.row) (both (Lit.test a.value l.value) ((Spn.lit).test a.rest l.rest))))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3, h4⟩ := h
    exact congr (congr (congr (congr (congrArg Left.mk (Lit.sound _ _ h0)) (Lit.sound _ _ h1)) (Lit.sound _ _ h2)) (Lit.sound _ _ h3)) ((Spn.lit).sound _ _ h4)

instance {β : Type} : Shf (Left Q β) := ⟨fun g a => ⟨Shf.sh g a.claims, Shf.sh g a.slot, Shf.sh g a.row, Shf.sh g a.value, a.rest⟩⟩

instance {β : Type} [Spn β] : Lit (InnerRows Q β) where
  put a l := ⟨(sp1).put a.hashed l.hashed, Lit.put a.digits l.digits, Lit.put a.bits l.bits, Lit.put a.digest l.digest, (sp2).put a.kids l.kids, Lit.put a.root l.root, Lit.put a.left l.left⟩
  test a l := both ((sp1).test a.hashed l.hashed) (both (Lit.test a.digits l.digits) (both (Lit.test a.bits l.bits) (both (Lit.test a.digest l.digest) (both ((sp2).test a.kids l.kids) (both (Lit.test a.root l.root) (Lit.test a.left l.left))))))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
    exact congr (congr (congr (congr (congr (congr (congrArg InnerRows.mk ((sp1).sound _ _ h0)) (Lit.sound _ _ h1)) (Lit.sound _ _ h2)) (Lit.sound _ _ h3)) ((sp2).sound _ _ h4)) (Lit.sound _ _ h5)) (Lit.sound _ _ h6)

instance {β : Type} : Shf (InnerRows Q β) := ⟨fun g a => ⟨a.hashed, Shf.sh g a.digits, Shf.sh g a.bits, Shf.sh g a.digest, a.kids, Shf.sh g a.root, Shf.sh g a.left⟩⟩

instance : Eqb (Top.PcsClaim Q) where
  test a l := both (Eqb.test a.wCol l.wCol) (both (Eqb.test a.wBit l.wBit) (both (Eqb.test a.pRow l.pRow) (Eqb.test a.value l.value)))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    exact congr (congr (congr (congrArg Top.PcsClaim.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)

instance : Shf (Top.PcsClaim Q) := ⟨fun g a => ⟨Shf.sh g a.wCol, Shf.sh g a.wBit, Shf.sh g a.pRow, Shf.sh g a.value⟩⟩

instance : Eqb (Top.Chal Q) where
  test a l := both (Eqb.test a.eta l.eta) (both (Eqb.test a.chi l.chi) (both (Eqb.test a.chip l.chip) (both (Eqb.test a.etap l.etap) (both (Eqb.test a.zeta l.zeta) (Eqb.test a.xi l.xi)))))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    exact congr (congr (congr (congr (congr (congrArg Top.Chal.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)) (Eqb.sound _ _ h4)) (Eqb.sound _ _ h5)

instance : Shf (Top.Chal Q) := ⟨fun g a => ⟨Shf.sh g a.eta, Shf.sh g a.chi, Shf.sh g a.chip, Shf.sh g a.etap, Shf.sh g a.zeta, Shf.sh g a.xi⟩⟩

instance : Eqb (Top.B2 Q) where
  test a l := both (Eqb.test a.pt l.pt) (both (Eqb.test a.lt l.lt) (both (Eqb.test a.ll l.ll) (both (Eqb.test a.nl l.nl) (both (Eqb.test a.rt l.rt) (Eqb.test a.rk l.rk)))))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    exact congr (congr (congr (congr (congr (congrArg Top.B2.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)) (Eqb.sound _ _ h4)) (Eqb.sound _ _ h5)

instance : Shf (Top.B2 Q) := ⟨fun g a => ⟨Shf.sh g a.pt, Shf.sh g a.lt, Shf.sh g a.ll, Shf.sh g a.nl, Shf.sh g a.rt, Shf.sh g a.rk⟩⟩

instance : Eqb (Top.Wire Q) where
  test a l := both (Eqb.test a.row l.row) (both (Eqb.test a.col l.col) (Eqb.test a.value l.value))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2⟩ := h
    exact congr (congr (congrArg Top.Wire.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)

instance : Shf (Top.Wire Q) := ⟨fun g a => ⟨Shf.sh g a.row, Shf.sh g a.col, Shf.sh g a.value⟩⟩

instance : Eqb (Top.C3Claim Q) where
  test a l := both (Eqb.test a.wcol l.wcol) (both (Eqb.test a.wbit l.wbit) (both (Eqb.test a.prow l.prow) (Eqb.test a.value l.value)))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    exact congr (congr (congr (congrArg Top.C3Claim.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)

instance : Shf (Top.C3Claim Q) := ⟨fun g a => ⟨Shf.sh g a.wcol, Shf.sh g a.wbit, Shf.sh g a.prow, Shf.sh g a.value⟩⟩

instance : Eqb (Top.GClaims Q) where
  test a l := both (Eqb.test a.g l.g) (Eqb.test a.gk l.gk)
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1⟩ := h
    exact congr (congrArg Top.GClaims.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)

instance : Shf (Top.GClaims Q) := ⟨fun g a => ⟨Shf.sh g a.g, Shf.sh g a.gk⟩⟩

instance : Eqb (Top.RowsOut Q) where
  test a l := both (Eqb.test a.c3 l.c3) (Eqb.test a.wires l.wires)
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1⟩ := h
    exact congr (congrArg Top.RowsOut.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)

instance : Shf (Top.RowsOut Q) := ⟨fun g a => ⟨Shf.sh g a.c3, Shf.sh g a.wires⟩⟩

instance : Eqb (Top.BitClaim Q) where
  test a l := both (Eqb.test a.row l.row) (both (Eqb.test a.word l.word) (both (Eqb.test a.bit l.bit) (Eqb.test a.value l.value)))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    exact congr (congr (congr (congrArg Top.BitClaim.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)

instance : Shf (Top.BitClaim Q) := ⟨fun g a => ⟨Shf.sh g a.row, Shf.sh g a.word, Shf.sh g a.bit, Shf.sh g a.value⟩⟩

instance : Eqb (Top.LinkOut Q) where
  test a l := both (Eqb.test a.l l.l) (both (Eqb.test a.kKey l.kKey) (both (Eqb.test a.kU l.kU) (both (Eqb.test a.kPi l.kPi) (both (Eqb.test a.kValue l.kValue) (both (Eqb.test a.gPt l.gPt) (both (Eqb.test a.gValue l.gValue) (both (Eqb.test a.gkPt l.gkPt) (both (Eqb.test a.gkValue l.gkValue) (both (Eqb.test a.kHalf l.kHalf) (Eqb.test a.omega l.omega))))))))))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
    exact congr (congr (congr (congr (congr (congr (congr (congr (congr (congr (congrArg Top.LinkOut.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)) (Eqb.sound _ _ h4)) (Eqb.sound _ _ h5)) (Eqb.sound _ _ h6)) (Eqb.sound _ _ h7)) (Eqb.sound _ _ h8)) (Eqb.sound _ _ h9)) (Eqb.sound _ _ h10)

instance : Shf (Top.LinkOut Q) := ⟨fun g a => ⟨Shf.sh g a.l, Shf.sh g a.kKey, Shf.sh g a.kU, Shf.sh g a.kPi, Shf.sh g a.kValue, Shf.sh g a.gPt, Shf.sh g a.gValue, Shf.sh g a.gkPt, Shf.sh g a.gkValue, Shf.sh g a.kHalf, Shf.sh g a.omega⟩⟩

instance : Eqb (Top.Link Q) where
  test a l := both (Eqb.test a.tau l.tau) (both (Eqb.test a.base l.base) (both (Eqb.test a.logLen l.logLen) (Eqb.test a.value l.value)))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    exact congr (congr (congr (congrArg Top.Link.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)

instance : Shf (Top.Link Q) := ⟨fun g a => ⟨Shf.sh g a.tau, Shf.sh g a.base, Shf.sh g a.logLen, Shf.sh g a.value⟩⟩

instance : Eqb (Top.Binding Q) where
  test a l := both (Eqb.test a.tau l.tau) (both (Eqb.test a.pJ l.pJ) (Eqb.test a.value l.value))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2⟩ := h
    exact congr (congr (congrArg Top.Binding.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)

instance : Shf (Top.Binding Q) := ⟨fun g a => ⟨Shf.sh g a.tau, Shf.sh g a.pJ, Shf.sh g a.value⟩⟩

instance : Eqb (Top.Session Q) where
  test a l := both (Eqb.test a.root l.root) (both (Eqb.test a.bind l.bind) (Eqb.test a.pub l.pub))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2⟩ := h
    exact congr (congr (congrArg Top.Session.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)

instance : Shf (Top.Session Q) := ⟨fun g a => ⟨Shf.sh g a.root, Shf.sh g a.bind, Shf.sh g a.pub⟩⟩

instance : Eqb (Top.TableClaim Q) where
  test a l := both (Eqb.test a.row l.row) (both (Eqb.test a.col l.col) (both (Eqb.test a.lambda l.lambda) (Eqb.test a.value l.value)))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    exact congr (congr (congr (congrArg Top.TableClaim.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)

instance : Shf (Top.TableClaim Q) := ⟨fun g a => ⟨Shf.sh g a.row, Shf.sh g a.col, Shf.sh g a.lambda, Shf.sh g a.value⟩⟩

instance : Eqb (Top.MessageClaim Q) where
  test a l := both (Eqb.test a.slot l.slot) (both (Eqb.test a.row l.row) (Eqb.test a.value l.value))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2⟩ := h
    exact congr (congr (congrArg Top.MessageClaim.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)

instance : Shf (Top.MessageClaim Q) := ⟨fun g a => ⟨Shf.sh g a.slot, Shf.sh g a.row, Shf.sh g a.value⟩⟩

instance : Eqb (Top.Closed Q) where
  test a l := both (Eqb.test a.main l.main) (both (Eqb.test a.table l.table) (Eqb.test a.message l.message))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2⟩ := h
    exact congr (congr (congrArg Top.Closed.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)

instance : Shf (Top.Closed Q) := ⟨fun g a => ⟨Shf.sh g a.main, Shf.sh g a.table, Shf.sh g a.message⟩⟩

instance {β : Type} [Spn β] : Lit (Top.Leaves Q β) where
  put a l := ⟨Lit.put a.table l.table, Lit.put a.wires l.wires, Lit.put a.message l.message, a.com, a.clear, a.spare, a.cap1, a.cap2, a.cap3, (spOpns).put a.opened l.opened, (Spn.lit).put a.rest l.rest⟩
  test a l := both (Lit.test a.table l.table) (both (Lit.test a.wires l.wires) (both (Lit.test a.message l.message) (both ((spOpns).test a.opened l.opened) ((Spn.lit).test a.rest l.rest))))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3, h4⟩ := h
    exact congr (congr (congr (congr (congr (congr (congr (congr (congr (congr (congrArg Top.Leaves.mk (Lit.sound _ _ h0)) (Lit.sound _ _ h1)) (Lit.sound _ _ h2)) rfl) rfl) rfl) rfl) rfl) rfl) ((spOpns).sound _ _ h3)) ((Spn.lit).sound _ _ h4)

instance {β : Type} : Shf (Top.Leaves Q β) := ⟨fun g a => ⟨Shf.sh g a.table, Shf.sh g a.wires, Shf.sh g a.message, a.com, a.clear, a.spare, a.cap1, a.cap2, a.cap3, a.opened, a.rest⟩⟩

instance : Eqb (Red Q) where
  test a l := both (Eqb.test a.h l.h) (both (Eqb.test a.rho l.rho) (both (Eqb.test a.ch l.ch) (Eqb.test a.col l.col)))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    exact congr (congr (congr (congrArg Red.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)

instance : Shf (Red Q) := ⟨fun g a => ⟨Shf.sh g a.h, Shf.sh g a.rho, Shf.sh g a.ch, Shf.sh g a.col⟩⟩

instance : Eqb (Rung Q) where
  test a l := both (Eqb.test a.s l.s) (both (Eqb.test a.x0 l.x0) (Eqb.test a.x1 l.x1))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2⟩ := h
    exact congr (congr (congrArg Rung.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)

instance : Shf (Rung Q) := ⟨fun g a => ⟨Shf.sh g a.s, Shf.sh g a.x0, Shf.sh g a.x1⟩⟩

instance : Eqb (Drawn Q) where
  test a l := both (Eqb.test a.words l.words) (both (Eqb.test a.gamma l.gamma) (Eqb.test a.ms l.ms))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2⟩ := h
    exact congr (congr (congrArg Drawn.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)

instance : Shf (Drawn Q) := ⟨fun g a => ⟨Shf.sh g a.words, Shf.sh g a.gamma, Shf.sh g a.ms⟩⟩

instance : Eqb (Commit Q) where
  test a l := both (Eqb.test a.cap l.cap) (both (Eqb.test a.z l.z) (both (Eqb.test a.v l.v) (Eqb.test a.d l.d)))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    exact congr (congr (congr (congrArg Commit.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)

instance : Shf (Commit Q) := ⟨fun g a => ⟨Shf.sh g a.cap, Shf.sh g a.z, Shf.sh g a.v, Shf.sh g a.d⟩⟩

instance : Eqb (Tape Q) where
  test a l := both (Eqb.test a.b0 l.b0) (both (Eqb.test a.b1 l.b1) (both (Eqb.test a.zj l.zj) (both (Eqb.test a.fin l.fin) (Eqb.test a.b2 l.b2))))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3, h4⟩ := h
    exact congr (congr (congr (congr (congrArg Tape.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)) (Eqb.sound _ _ h4)

instance : Shf (Tape Q) := ⟨fun g a => ⟨Shf.sh g a.b0, Shf.sh g a.b1, Shf.sh g a.zj, Shf.sh g a.fin, Shf.sh g a.b2⟩⟩

instance : Eqb (Fixed Q) where
  test a l := both (Eqb.test a.r0 l.r0) (both (Eqb.test a.r1 l.r1) (both (Eqb.test a.r2 l.r2) (both (Eqb.test a.col0 l.col0) (Eqb.test a.col1 l.col1))))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3, h4⟩ := h
    exact congr (congr (congr (congr (congrArg Fixed.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)) (Eqb.sound _ _ h4)

instance : Shf (Fixed Q) := ⟨fun g a => ⟨Shf.sh g a.r0, Shf.sh g a.r1, Shf.sh g a.r2, Shf.sh g a.col0, Shf.sh g a.col1⟩⟩

instance : Eqb (Scales Q) where
  test a l := both (Eqb.test a.los l.los) (both (Eqb.test a.q l.q) (both (Eqb.test a.gv l.gv) (both (Eqb.test a.igv l.igv) (both (Eqb.test a.x l.x) (both (Eqb.test a.d l.d) (Eqb.test a.id l.id))))))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
    exact congr (congr (congr (congr (congr (congr (congrArg Scales.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)) (Eqb.sound _ _ h4)) (Eqb.sound _ _ h5)) (Eqb.sound _ _ h6)

instance : Shf (Scales Q) := ⟨fun g a => ⟨Shf.sh g a.los, Shf.sh g a.q, Shf.sh g a.gv, Shf.sh g a.igv, Shf.sh g a.x, Shf.sh g a.d, Shf.sh g a.id⟩⟩

instance : Lit (Out Q) := spOut

instance : Shf (Out Q) := ⟨fun _ a => ⟨a.capA, a.capB, a.set0, a.setA, a.set1, a.setB⟩⟩

instance : Lit (Rows.Cells Q) where
  put a l := ⟨Lit.put a.v l.v, Lit.put a.va l.va, Lit.put a.xp l.xp, Lit.put a.pa l.pa, Lit.put a.lp l.lp, Lit.put a.d l.d⟩
  test a l := both (Lit.test a.v l.v) (both (Lit.test a.va l.va) (both (Lit.test a.xp l.xp) (both (Lit.test a.pa l.pa) (both (Lit.test a.lp l.lp) (Lit.test a.d l.d)))))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    exact congr (congr (congr (congr (congr (congrArg Rows.Cells.mk (Lit.sound _ _ h0)) (Lit.sound _ _ h1)) (Lit.sound _ _ h2)) (Lit.sound _ _ h3)) (Lit.sound _ _ h4)) (Lit.sound _ _ h5)

instance : Shf (Rows.Cells Q) := ⟨fun g a => ⟨Shf.sh g a.v, Shf.sh g a.va, Shf.sh g a.xp, Shf.sh g a.pa, Shf.sh g a.lp, Shf.sh g a.d⟩⟩

instance : Lit (Link.Tail Q) where
  put a l := ⟨Lit.put a.row l.row, Lit.put a.bit l.bit, Lit.put a.word l.word, Lit.put a.vL l.vL, Lit.put a.vK l.vK, Lit.put a.gPt l.gPt, Lit.put a.half l.half, Lit.put a.gVal l.gVal, Lit.put a.gkVal l.gkVal⟩
  test a l := both (Lit.test a.row l.row) (both (Lit.test a.bit l.bit) (both (Lit.test a.word l.word) (both (Lit.test a.vL l.vL) (both (Lit.test a.vK l.vK) (both (Lit.test a.gPt l.gPt) (both (Lit.test a.half l.half) (both (Lit.test a.gVal l.gVal) (Lit.test a.gkVal l.gkVal))))))))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    exact congr (congr (congr (congr (congr (congr (congr (congr (congrArg Link.Tail.mk (Lit.sound _ _ h0)) (Lit.sound _ _ h1)) (Lit.sound _ _ h2)) (Lit.sound _ _ h3)) (Lit.sound _ _ h4)) (Lit.sound _ _ h5)) (Lit.sound _ _ h6)) (Lit.sound _ _ h7)) (Lit.sound _ _ h8)

instance : Shf (Link.Tail Q) := ⟨fun g a => ⟨Shf.sh g a.row, Shf.sh g a.bit, Shf.sh g a.word, Shf.sh g a.vL, Shf.sh g a.vK, Shf.sh g a.gPt, Shf.sh g a.half, Shf.sh g a.gVal, Shf.sh g a.gkVal⟩⟩

instance : Eqb (Link.Point Q) where
  test a l := both (Eqb.test a.pl l.pl) (both (Eqb.test a.cw l.cw) (both (Eqb.test a.lo l.lo) (Eqb.test a.blk l.blk)))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    exact congr (congr (congr (congrArg Link.Point.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)

instance : Shf (Link.Point Q) := ⟨fun g a => ⟨Shf.sh g a.pl, Shf.sh g a.cw, Shf.sh g a.lo, Shf.sh g a.blk⟩⟩

instance : Lit (Tree.BotOut Q) where
  put a l := ⟨Lit.put a.row l.row, Lit.put a.word l.word, Lit.put a.bit l.bit, Lit.put a.value l.value, Lit.put a.rb l.rb, Lit.put a.tp l.tp, Lit.put a.rt l.rt, Lit.put a.dv l.dv⟩
  test a l := both (Lit.test a.row l.row) (both (Lit.test a.word l.word) (both (Lit.test a.bit l.bit) (both (Lit.test a.value l.value) (both (Lit.test a.rb l.rb) (both (Lit.test a.tp l.tp) (both (Lit.test a.rt l.rt) (Lit.test a.dv l.dv)))))))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact congr (congr (congr (congr (congr (congr (congr (congrArg Tree.BotOut.mk (Lit.sound _ _ h0)) (Lit.sound _ _ h1)) (Lit.sound _ _ h2)) (Lit.sound _ _ h3)) (Lit.sound _ _ h4)) (Lit.sound _ _ h5)) (Lit.sound _ _ h6)) (Lit.sound _ _ h7)

instance : Shf (Tree.BotOut Q) := ⟨fun g a => ⟨Shf.sh g a.row, Shf.sh g a.word, Shf.sh g a.bit, Shf.sh g a.value, Shf.sh g a.rb, Shf.sh g a.tp, Shf.sh g a.rt, Shf.sh g a.dv⟩⟩

instance : Eqb (Rows Q) where
  test a l := both (Eqb.test a.lag l.lag) (both (Eqb.test a.al l.al) (both (Eqb.test a.rt l.rt) (both (Eqb.test a.zt l.zt) (both (Eqb.test a.zy l.zy) (Eqb.test a.wb1 l.wb1)))))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    exact congr (congr (congr (congr (congr (congrArg Rows.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)) (Eqb.sound _ _ h4)) (Eqb.sound _ _ h5)

instance : Shf (Rows Q) := ⟨fun g a => ⟨Shf.sh g a.lag, Shf.sh g a.al, Shf.sh g a.rt, Shf.sh g a.zt, Shf.sh g a.zy, Shf.sh g a.wb1⟩⟩

instance : Eqb (Link Q) where
  test a l := both (Eqb.test a.tau l.tau) (both (Eqb.test a.base l.base) (both (Eqb.test a.logLen l.logLen) (Eqb.test a.value l.value)))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    exact congr (congr (congr (congrArg Link.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)

instance : Shf (Link Q) := ⟨fun g a => ⟨Shf.sh g a.tau, Shf.sh g a.base, Shf.sh g a.logLen, Shf.sh g a.value⟩⟩

instance : Eqb (Zerocheck Q) where
  test a l := both (Eqb.test a.what l.what) (both (Eqb.test a.rt l.rt) (both (Eqb.test a.zo l.zo) (both (Eqb.test a.zt l.zt) (both (Eqb.test a.zy l.zy) (both (Eqb.test a.f l.f) (both (Eqb.test a.moved l.moved) (Eqb.test a.cb l.cb)))))))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact congr (congr (congr (congr (congr (congr (congr (congrArg Zerocheck.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)) (Eqb.sound _ _ h4)) (Eqb.sound _ _ h5)) (Eqb.sound _ _ h6)) (Eqb.sound _ _ h7)

instance : Shf (Zerocheck Q) := ⟨fun g a => ⟨Shf.sh g a.what, Shf.sh g a.rt, Shf.sh g a.zo, Shf.sh g a.zt, Shf.sh g a.zy, Shf.sh g a.f, Shf.sh g a.moved, Shf.sh g a.cb⟩⟩

instance : Eqb (Closed Q) where
  test a l := both (Eqb.test a.zo l.zo) (both (Eqb.test a.pt l.pt) (both (Eqb.test a.zc l.zc) (both (Eqb.test a.v l.v) (both (Eqb.test a.lam l.lam) (both (Eqb.test a.value l.value) (Eqb.test a.mv l.mv))))))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
    exact congr (congr (congr (congr (congr (congr (congrArg Closed.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)) (Eqb.sound _ _ h4)) (Eqb.sound _ _ h5)) (Eqb.sound _ _ h6)

instance : Shf (Closed Q) := ⟨fun g a => ⟨Shf.sh g a.zo, Shf.sh g a.pt, Shf.sh g a.zc, Shf.sh g a.v, Shf.sh g a.lam, Shf.sh g a.value, Shf.sh g a.mv⟩⟩

instance : Eqb (Start Q) where
  test a l := both (Eqb.test a.tk l.tk) (both (Eqb.test a.sel l.sel) (both (Eqb.test a.e0 l.e0) (both (Eqb.test a.se l.se) (Eqb.test a.claim l.claim))))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3, h4⟩ := h
    exact congr (congr (congr (congr (congrArg Start.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)) (Eqb.sound _ _ h4)

instance : Shf (Start Q) := ⟨fun g a => ⟨Shf.sh g a.tk, Shf.sh g a.sel, Shf.sh g a.e0, Shf.sh g a.se, Shf.sh g a.claim⟩⟩

end

end Aggregate.Iop.Fidelity.Kernel
