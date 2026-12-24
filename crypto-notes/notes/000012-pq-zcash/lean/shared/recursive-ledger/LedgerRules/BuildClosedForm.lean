import LedgerRules.StaticEquivalenceTransfer
import LedgerRules.CoreGame
/-! Join to the code: Build in closed form. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace LedgerRules.Priv.PlanLayout
open LedgerRules.ChainCircuits LedgerRules.Priv
abbrev Itm := Act Term × Term × HX Term
abbrev Fe := Term × Term × U × U
/-- an item's kind, value and clearing bit: all that numAt reads to get s and owed after cell k -/
def shade (a : Itm) : Bool × U × Bool := (a.1.sp, a.1.nt.v, a.2.2.2.2)
def numAt (w : U) : U → Bool → List (List (Bool × U × Bool)) → Nat → U × Bool
  | s, ow, [], _ => (s, ow)
  | s, ow, l :: r, k =>
    let s := l.foldl (fun s a => if a.1 then s + a.2.1 else s - a.2.1) s - (if r.isEmpty then w else 0)
    let ow := ow && !l.any (·.2.2)
    match k with | 0 => (s, ow) | k + 1 => numAt w s ow r k
variable (P : Par)
def cellAt (co : Nat → Term) (rho : Term) (x1 : U) (f : Option Fe) (j : Nat) (l : List Itm) (nm : U × Bool) (last : Prop) [Decidable last] : Cell Term :=
  ⟨l.map (·.1), l.map (·.2.1) ++ (List.range (P.C - l.length)).map (fun i => co (8 * i + 6)), co (8 * j + 5), rho, nm.1, x1, nm.2,
    if last then f else none⟩
theorem mkCells_eq (co rho x1) (f : Option Fe) (ls : List (List Itm)) : ∀ j s ow, mkCells P co rho x1 f j s ow ls =
    (List.range ls.length).map fun k => cellAt P co rho x1 f (j + k) (ls.getD k []) (numAt ((f.map (·.2.2.1)).getD 0) s ow (ls.map (·.map shade)) k) (k + 1 = ls.length) := by
  induction ls with
  | nil => intros; rfl
  | cons l r ih =>
    intro j s ow
    have e1 : ∀ s : U, (l.map shade).foldl (fun s a => if a.1 then s + a.2.1 else s - a.2.1) s = l.foldl (fun s a => if a.1.sp then s + a.1.nt.v else s - a.1.nt.v) s :=
      fun s => by rw [List.foldl_map]; rfl
    have e2 : (l.map shade).any (·.2.2) = l.any (·.2.2.2.2) := by rw [List.any_map]; rfl
    rw [mkCells, ih, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · cases r <;> simp [cellAt, numAt, e1, e2]
    · refine List.map_congr_left fun k m => ?_
      have : r ≠ [] := by intro h; simp [h] at m
      have e3 : r.isEmpty = false := by cases r <;> simp_all
      simp [cellAt, numAt, e1, e2, e3, this, Nat.add_assoc, Nat.add_comm 1 k]
theorem chunks_eq' {α : Type} (c : Nat) : ∀ all : List α, chunks P.C c all = (List.range c).map fun k => (all.drop (k * P.C)).take P.C := by
  induction c with
  | zero => intro; rfl
  | succ c ih =>
    intro all; rw [chunks, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp [Nat.succ_mul, Nat.add_comm]

variable (lt : Term → Term → Bool)
/-- what close and part make from the actions in wire order -/
structure Lay (p : Plan Term) (co : Nat → Term) (tau : Option Term) (au : Term) (x1 s : U) (ow : Bool) (f : Option Fe) (n : Nat) (all : List Itm) : Prop where
  cells : p.q.cells = mkCells P co p.dr.rho x1 f 0 s ow (chunks P.C (P.cells n) all)
  q : p.q.conds = [] ∧ p.q.tau = tau ∧ p.au = tau.getD au ∧ p.tmp = co 2
  hx : p.hx = (chunks P.C (P.cells n) all).map (·.map (·.2.2))
def lks (p : Plan Term) := p.q.cells.map (·.link (symOps lt) P p.au (.ofNat p.q.lo) (.ofNat p.q.hi))
/-- before any exchange: the head lists the run's own cell words, prev opens its last cell -/
def Own (p : Plan Term) : Prop := p.q.hd.As = (lks P lt p).map (·.cell (val (symOps lt)) P) ∧ (lks P lt p).getLast? = some p.prev
theorem guard_some {c : Prop} [Decidable c] {x : Unit} (h : (if c then some () else failure) = some x) : c := by
  split at h
  · assumption
  · cases h
theorem ite_some {α : Type} {c : Prop} [Decidable c] {a b : Option α} {x} (h : (if c then a else b) = some x) :
    (c ∧ a = some x) ∨ (¬c ∧ b = some x) := by split at h <;> simp_all
def ordT (d : Draft Term) (ord : List Nat) : Term := H DomainTagNumber.dig (d.rc.getD d.ck :: ord.map fun i : Nat => .num i)
def coC (ck od : Term) (i : Nat) : Term := H DomainTagNumber.co [ck, od, n2 (uu i) 0]
def coD (ck : Term) (i : Nat) : Term := H DomainTagNumber.co [ck, n2 (uu i) 0]
def wire (d : Draft Term) (ord : List Nat) : List Itm := ord.filterMap fun i => (d.acts[i]?).join
def tauOf (b : Bool) (co : Nat → Term) : Option Term := if b then some (H 0 [H DomainTagNumber.key [co 2]]) else none
theorem close_lay {low d ord p} (h : Draft.close (symOps lt) P box low d ord = some p) : let co := coC d.ck (ordT d ord)
    ord.Perm (List.range d.acts.length) ∧ p.dr = { d with hd.memo := [] } ∧ p.q.hd = { d.hd with As := p.q.hd.As } ∧ p.q.lo = 0 ∧ p.nw = true ∧ Own P lt p ∧
    Lay P p co (tauOf ((wire d ord).all fun y => y.1.vr.isNone && !y.1.sp) co) d.au d.x1 (low (co 1) - d.hd.vbal) (d.hd.coin == 0)
      (some (d.chg, d.rc.getD (co 0), d.w, d.cap)) d.hd.n.toNat (wire d ord) := by
  simp only [Draft.close, bind, Option.bind_eq_some_iff, guard, pure, Option.some.injEq] at h
  obtain ⟨_, g, pv, e, rfl⟩ := h
  refine ⟨List.isPerm_iff.1 (guard_some g), rfl, rfl, rfl, rfl, ?_, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  simp only [Own, lks, SReq.hi, Nat.zero_add]; exact ⟨rfl, e⟩
end LedgerRules.Priv.PlanLayout
