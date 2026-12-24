import LedgerRules.BuildClosedForm
/-! Join to the code: a plan laid from the words of a world; its cells and cell words in closed form. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.PlanLayout
open LedgerRules.ChainCircuits LedgerRules.Priv
namespace LeakWd
variable (X : LeakWd)
def kn (m : Nt) : Note Term := ⟨X.pkw m, X.psi m.cls, X.rcm m.cls, uu m.v⟩
def cw (r : Nat) (q : Role) : Term := X.co r (X.ci r q)
def acc (r t : Nat) : Acct := (X.at_ r t).n.key.getD (0, 0)
def itm (r t : Nat) : Itm := (⟨(X.at_ r t).spend, X.kn (X.at_ r t).n, X.cw r (.th t), none⟩,
  if (X.at_ r t).spend then keyT (X.acc r t).1 1 (X.acc r t).2 else X.cw r (.bo t),
  if (X.at_ r t).spend then n2 0 0 else X.cw r (.s t), if (X.at_ r t).spend then (X.acc r t).2 else 0, (X.at_ r t).spend && X.gnd r == some t)
def fe (r : Nat) : Fe := (X.pkw (X.pl r).chg, X.cw r .rf, uu (X.pl r).cap, uu (X.kc r))
def feo (r : Nat) : Option Fe := if X.hf r then some (X.fe r) else none
/-- wire positions of cell j -/
def idx (r j : Nat) : List Nat := List.range' (j * X.C) (min X.C (X.n r - j * X.C))
def run_ (r : Nat) (s : U) (ow : Bool) (j : Nat) : U × Bool :=
  numAt (((X.feo r).map (·.2.2.1)).getD 0) s ow ((List.range (X.c r)).map fun k => (X.idx r k).map fun t => shade (X.itm r t)) j
def bl (r t : Nat) : Term := if t < X.n r then (X.itm r t).2.1 else X.cw r (.bo t)
def cellOf (r : Nat) (x1 s : U) (ow : Bool) (j : Nat) : Cell Term :=
  ⟨(X.idx r j).map fun t => (X.itm r t).1, (X.slots j).map (X.bl r), X.cw r (.z j), X.rho r, (X.run_ r s ow j).1, x1,
    (X.run_ r s ow j).2, if j + 1 = X.c r then X.feo r else none⟩
def bw (r j : Nat) : Term := H DomainTagNumber.B ((X.slots j).map (X.aw r) ++ [if j + 1 = X.c r ∧ X.hf r = true then X.val (.aF r (X.ci r .rf)) else n2 0 0])
def lk (r : Nat) (x1 s : U) (ow : Bool) (j : Nat) : Link Term U Bool :=
  ⟨X.rk r (X.ci r (.z j)), X.bw r j, X.rho r, (X.run_ r s ow j).1, x1, (X.run_ r s ow j).2⟩
/-- the clauses of WF that define a run's words -/
structure Loc (r : Nat) : Prop where
  au : X.au r = if X.tf r then X.val (.tau r (X.ci r .tm)) else auT (X.own r)
  act : ∀ t, t < X.n r → X.act r (X.ci r (.th t)) = ((X.at_ r t).spend, X.val (X.cmN (X.at_ r t).n))
  cell : ∀ j, j < X.c r → X.cell r (X.ci r (.z j)) = (.num (X.rng r), (X.slots j).map (X.hdl r), H DomainTagNumber.L [X.bw r j, X.rho r, .num (X.nums r j)])
  fee : X.fee r (X.ci r .rf) = (X.pkw (X.pl r).chg, n2 (uu (X.pl r).cap) (uu (X.kc r)))
theorem WF.loc {X : LeakWd} (w : X.WF) (r) : X.Loc r := ⟨w.au r, w.act r, w.cell r, w.fee r⟩
theorem lt_n {r j} (l : j < X.c r) : j * X.C < X.n r := by
  unfold c at l
  rcases Nat.eq_zero_or_pos X.C with e | e
  · simp [e] at l
  · have := (Nat.le_div_iff_mul_le e).1 (Nat.succ_le_of_lt l); rw [Nat.succ_mul] at this; omega
theorem slots_split {α : Type} {r j} (l : j < X.c r) (F G : Nat → α) :
    (X.slots j).map (fun t => if t < X.n r then F t else G (t - X.n r)) = (X.idx r j).map F ++ (List.range (X.C - (X.idx r j).length)).map G := by
  have := X.lt_n l
  apply List.ext_getElem
  · simp [slots, idx]; omega
  · intro i a b
    simp only [slots, List.length_map, List.length_range] at a
    simp only [slots, idx, List.getElem_map, List.getElem_range, List.getElem_append, List.length_map, List.length_range', List.getElem_range']
    split <;> split <;> first | omega | (congr 1; omega)
theorem chunk_eq {α : Type} (r j) (F : Nat → α) : ((((List.range (X.n r)).map F).drop (j * X.C)).take X.C) = (X.idx r j).map F := by
  apply List.ext_getElem
  · simp [idx]
  · intro i a b; simp [idx]
end LeakWd

variable (P : Par) (lt : Term → Term → Bool)
def LeakWd.tau (X : LeakWd) (r : Nat) : Option Term := if X.tf r then some (X.val (.tau r (X.ci r .tm))) else none
/-- head coin nonzero and its u equals the plan's gr -/
def cu0 (p : Plan Term) : Bool := p.q.hd.coin != 0 && p.dr.gr == p.q.hd.u (symOps lt)
/-- p is laid out from the words of run r; s, ow: sum and owed before its first cell -/
structure Laid (X : LeakWd) (r : Nat) (x1 s : U) (ow : Bool) (p : Plan Term) : Prop where
  C : X.C = P.C
  own : ∀ t, X.sp r t → (X.acc r t).1 = X.own r ∧ X.tf r = false
  nums : ∀ j, X.nums r j = limbs (X.run_ r s ow j).1 (uu (X.run_ r s ow j).2.toNat) x1 0
  n : 0 < X.n r ∧ X.n r < 2 ^ 16
  w : (X.pl r).chg.v = (X.pl r).cap ∧ ∀ f, (X.cf r f).v = (X.pl r).cap - f
  rng : X.rng r = limbs (uu p.q.lo) (uu (p.q.lo + X.c r)) 0 0
  dr : p.dr.rho = X.rho r ∧ p.dr.tr = X.cw r .tr ∧ (X.rs r = some r → p.dr.gr = X.gr r)
  sup : cu0 lt p = true ∨ (X.gnd r).isSome → X.rs r = some r
  eq : ∃ co : Nat → Term, (∀ j, j < X.c r → co (8 * j + 5) = X.cw r (.z j)) ∧
    (∀ t, X.n r ≤ t → t < X.c r * X.C → co (8 * (t - X.n r) + 6) = X.cw r (.bo t)) ∧ co 2 = X.cw r .tm ∧
    Lay P p co (X.tau r) (auT (X.own r)) x1 s ow (X.feo r) (X.n r) ((List.range (X.n r)).map (X.itm r))

variable {P lt} {X : LeakWd} {r : Nat} {x1 s : U} {ow : Bool} {p : Plan Term}
theorem slot_lt {j t} (l : j < X.c r) (m : t ∈ X.slots j) : t < X.c r * X.C := by
  simp only [LeakWd.slots, List.mem_map, List.mem_range] at m; obtain ⟨i, hi, rfl⟩ := m
  have := Nat.mul_le_mul_right X.C (Nat.succ_le_of_lt l); rw [Nat.succ_mul] at this; omega
theorem idx_lt {j t} (m : t ∈ X.idx r j) : t < X.n r := by simp [LeakWd.idx] at m; omega
theorem kn_cm (n : Nt) : (X.kn n).cm (symOps lt) = X.val (X.cmN n) := rfl
theorem val_a (W : Wd) (r i) : W.val (.a r i) = if (W.act r i).1 then H DomainTagNumber.as [W.co r i, (W.act r i).2] else H DomainTagNumber.ao [W.co r i, (W.act r i).2] := rfl
theorem val_A (W : Wd) (r i) : W.val (.A r i) = H DomainTagNumber.A [W.rk r i, (W.cell r i).2.2] := rfl
theorem val_aF (W : Wd) (r i) : W.val (.aF r i) = H DomainTagNumber.f [kT (W.co r i) (W.fee r i).1, (W.fee r i).2] := rfl
theorem act_a (hP : P.Ok) (L : X.Loc r) {t} (l : t < X.n r) (k) : (X.itm r t).1.a (symOps lt) P k = X.val (.a r (X.ci r (.th t))) := by
  have on := hP.on
  have e := L.act t l
  rw [val_a, e]; simp only [LeakWd.itm, Act.a, desc, u, on]
  rcases Bool.eq_false_or_eq_true (X.at_ r t).spend with s | s <;> simp only [s] <;> rfl
theorem c_pos (hP : P.Ok) (h : Laid P lt X r x1 s ow p) : 0 < X.c r ∧ X.c r < 2 ^ 16 := by
  have := h.n; have c := hP.C.1; rw [← h.C] at c
  refine ⟨Nat.div_pos (by omega) c, ?_⟩
  rcases Nat.eq_zero_or_pos (X.c r) with e | e
  · omega
  · have := X.lt_n (r := r) (j := X.c r - 1) (by omega); have := Nat.le_mul_of_pos_right (X.c r - 1) c; omega
theorem hdl_eq (L : X.Loc r) (h : Laid P lt X r x1 s ow p) (t) : owOf (val (symOps lt)) (X.au r) (X.bl r t) = X.hdl r t := by
  simp only [LeakWd.hdl, LeakWd.bl, LeakWd.itm]
  by_cases s : X.sp r t
  · rw [if_pos s, if_pos s.1, if_pos s.2, L.au, ← (h.own t s).1, (h.own t s).2]; rfl
  · rw [if_neg s]; by_cases l : t < X.n r
    · rw [if_pos l, if_neg fun e => s ⟨l, e⟩]; rfl
    · rw [if_neg l]; rfl
theorem link_A (hP : P.Ok) (L : X.Loc r) (h : Laid P lt X r x1 s ow p) {j} (l : j < X.c r) :
    let k := (X.cellOf r x1 s ow j).link (symOps lt) P (X.au r) (uu p.q.lo) (uu (p.q.lo + X.c r))
    k = X.lk r x1 s ow j ∧ (X.lk r x1 s ow j).cell (val (symOps lt)) P = X.val (.A r (X.ci r (.z j))) := by
  intro k
  have on := hP.on
  have a : k.rk = X.rk r (X.ci r (.z j)) := by
    simp only [k, Cell.link, rkOf, alOf, LeakWd.cellOf, Wd.rk, Wd.al, L.cell j l, h.rng, u, on, List.map_map]
    refine congrArg (fun l => H DomainTagNumber.rk (_ :: l)) (List.map_congr_left fun t _ => ?_)
    simp only [Function.comp, u, on, hdl_eq L h]; rfl
  have b : k.b = X.bw r j := by
    have := X.slots_split l (fun t => X.val (.a r (X.ci r (.th t)))) fun _ => n2 0 0
    simp only [k, Cell.link, Cell.as, LeakWd.cellOf, List.map_map, List.length_map]
    refine congrArg (H DomainTagNumber.B) ?_
    congr 1
    · unfold LeakWd.aw; rw [this, List.map_const', List.length_range, h.C]
      refine congrArg (· ++ _) (List.ext_getElem (by simp) fun i a b => ?_)
      simp only [List.getElem_map, List.getElem_zipIdx]
      exact act_a hP L (idx_lt (List.getElem_mem _)) _
    · by_cases e : j + 1 = X.c r <;> cases f : X.hf r <;>
        simp only [e, f, LeakWd.feo, if_true, if_false, and_self, and_false, false_and, Bool.false_eq_true, val_aF, L.fee, feeDesc, u, uN, on] <;> rfl
  refine ⟨by unfold LeakWd.lk; rw [← a, ← b]; rfl, ?_⟩
  simp only [Link.cell, cellOf, Link.rest, u, uN, on, val_A, L.cell j l, h.nums, LeakWd.lk]
  cases (X.run_ r s ow j).2 <;> rfl
/-- the plan in closed form -/
theorem laid_eq (hP : P.Ok) (L : X.Loc r) (h : Laid P lt X r x1 s ow p) :
    p.q.cells = (List.range (X.c r)).map (X.cellOf r x1 s ow) ∧ p.au = X.au r ∧
    p.hx = ((List.range (X.c r)).map fun j => (X.idx r j).map fun t => (X.itm r t).2.2) ∧ p.q.hi = p.q.lo + X.c r ∧
    lks P lt p = (List.range (X.c r)).map (X.lk r x1 s ow) ∧ p.q.conds = [] ∧ p.q.tau = X.tau r ∧ p.tmp = X.cw r .tm := by
  obtain ⟨co, hz, hu, ht, e⟩ := h.eq
  have cc : P.cells (X.n r) = X.c r := by simp [Par.cells, LeakWd.c, h.C]
  have ls : chunks P.C (P.cells (X.n r)) ((List.range (X.n r)).map (X.itm r)) = (List.range (X.c r)).map fun j => (X.idx r j).map (X.itm r) := by
    rw [chunks_eq', cc, ← h.C]; exact List.map_congr_left fun j _ => X.chunk_eq r j _
  have cs : mkCells P co (X.rho r) x1 (X.feo r) 0 s ow
      ((List.range (X.c r)).map fun j => (X.idx r j).map (X.itm r)) = (List.range (X.c r)).map (X.cellOf r x1 s ow) := by
    rw [mkCells_eq]; simp only [List.length_map, List.length_range]
    refine List.map_congr_left fun j mj => ?_
    have l : j < X.c r := List.mem_range.1 mj
    have := X.slots_split l (fun t => (X.itm r t).2.1) fun i => co (8 * i + 6)
    have bb : (X.slots j).map (X.bl r) = (X.slots j).map fun t => if t < X.n r then (X.itm r t).2.1 else co (8 * (t - X.n r) + 6) :=
      List.map_congr_left fun t mt => by
        unfold LeakWd.bl; split
        · rfl
        · exact (hu t (by omega) (slot_lt l mt)).symm
    simp only [cellAt, LeakWd.cellOf, bb, this, LeakWd.run_, hz j l, ← h.C, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range l,
      Option.map_some, Option.getD_some, List.map_map, List.length_map, Nat.zero_add, Function.comp_def]
  have k := e.cells; rw [ls, h.dr.1, cs] at k
  have au : p.au = X.au r := by rw [e.q.2.2.1, L.au, LeakWd.tau]; split <;> rfl
  have hi : p.q.hi = p.q.lo + X.c r := by simp [SReq.hi, k]
  refine ⟨k, au, by rw [e.hx, ls]; simp [List.map_map, Function.comp_def], hi, ?_, e.q.1, e.q.2.1, e.q.2.2.2.trans ht⟩
  rw [lks, k, au, hi, List.map_map]; exact List.map_congr_left fun j mj => (link_A hP L h (List.mem_range.1 mj)).1
/-- the run's own cell words and the opening it hands on -/
theorem own_eq (hP : P.Ok) (L : X.Loc r) (h : Laid P lt X r x1 s ow p) (o : Own P lt p) :
    p.q.hd.As = ((List.range (X.c r)).map fun j => X.val (.A r (X.ci r (.z j)))) ∧ p.prev = X.lk r x1 s ow (X.c r - 1) := by
  have cp := (c_pos hP h).1; obtain ⟨a, b⟩ := o
  rw [(laid_eq hP L h).2.2.2.2.1] at a b
  refine ⟨by rw [a, List.map_map]; exact List.map_congr_left fun j mj => (link_A hP L h (List.mem_range.1 mj)).2, ?_⟩
  simpa [List.getLast?_eq_getElem?, show X.c r - 1 < X.c r by omega, eq_comm] using b
end LedgerRules.Priv.PlanLayout
