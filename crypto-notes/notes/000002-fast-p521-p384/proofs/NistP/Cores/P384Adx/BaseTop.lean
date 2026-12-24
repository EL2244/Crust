import NistP.Cores.P384Adx.BaseRecode
import NistP.Arith.CertSound
import NistP.Models.P384Adx.TableData
/-!
# The fixed-base core from its parts
-/
set_option exponentiation.threshold 400

namespace NistP.Cores.P384Adx
open Isa NistP.Word Isa.Word NistP.Models.P384Adx NistP.Shell NistP.Arith NistP.Arith.Net NistP.Formulas

/-! ## Recoding and table lookups together -/

def nodes (s n : Nat) : List Atom := (List.range' s n).map .n

def pickFn (r s n : Nat) : Fn := ⟨6, [.app r (nodes 0 6) 8, .app s (nodes 6 8) n], nodes 14 n⟩

theorem pick_meets {c : Form} {ls} {F : Calls} {r s : Nat} {sel : Fn} (wf : c.Wf) (h4 : ∀ i < c.n, (c.pos i).2 < 4)
    (hn : c.n ≤ 64) (ht : c.tablesOk ls = true) (h : c.Selects ls F sel) (hl : sel.outs.length = 12 * c.n)
    (hr : Recodes c (F.fn r)) (hs : ∀ x, F.fn s x = sel.eval F x) (twin : Bool) :
    Meets P384.p (baseIn P384.n fmt384) (rowsSide c.n) ((pickFn r s (12 * c.n)).eval F)
      fun a b => b = c.rows ls twin (a.getD 0 0).val := by
  intro x hx
  have hk := (sum_runs [(64, 0, 6, ⟨1, P384.n - 1⟩)] (by decide +kernel)).1 hx.2.1 _ (List.mem_singleton_self _)
  simp only at hk
  have hn' : P384.n = params384.n := rfl
  beta_reduce
  rw [Side.res_runs (d := baseIn P384.n fmt384) [(64, 0, 6)] (by decide +kernel), List.map, List.getD_cons_zero,
    ZMod.val_cast_of_lt (lt_trans (show val 64 (sub x 0 6) < P384.n by omega) P384.n_lt_p)]
  have hsat := (pickFn r s (12 * c.n)).nodes_sat F x (by simp [pickFn, wfBody, nodes, Stmt.atoms, Stmt.width, Atom.lt, List.range'])
  have hin : ∀ i < 6, _ := (pickFn r s (12 * c.n)).nodes_in F x
  set σ := (pickFn r s (12 * c.n)).nodes F.fn x
  obtain ⟨h1, h2, -⟩ := hsat
  have e0 : sub ((nodes 0 6).map (·.eval σ)) 0 6 = sub x 0 6 := by
    simp only [nodes, List.range', List.map, Atom.eval, sub, seg]
    simp [hin 0 (by decide), hin 1 (by decide), hin 2 (by decide), hin 3 (by decide), hin 4 (by decide), hin 5 (by decide)]
  obtain ⟨a, b, d⟩ := hr ((nodes 0 6).map (·.eval σ)) (by rw [e0]; omega) (by rw [e0]; omega)
  rw [e0] at a b d
  have e1 : ∀ j < 8, ((nodes 6 8).map (·.eval σ)).getD j 0 = (F.fn r ((nodes 0 6).map (·.eval σ))).getD j 0 := fun j hj => by
    rw [← h1 j hj]; simp [nodes, List.getD_eq_getElem?_getD, hj, Atom.eval, pickFn]
  have e2 : (pickFn r s (12 * c.n)).eval F x = sel.eval F ((nodes 6 8).map (·.eval σ)) := by
    apply List.ext_getElem (by simp [Fn.eval, pickFn, nodes, hl])
    intro j j1 j2
    have j3 : j < 12 * c.n := by simpa [Fn.eval, hl] using j2
    have := h2 j j3
    rw [hs, List.getD_eq_getElem _ _ j2] at this
    rw [← this]
    simp [Fn.eval, pickFn, nodes, Atom.eval, Stmt.width, σ]
  rw [e2]
  exact c.rows_ok F wf h4 hn ht h twin (a ▸ congrArg _ (seg_congr fun j hj => e1 _ (by omega)))
    ((e1 6 (by omega)).trans b) ((e1 7 (by omega)).trans d)

/-! ## The sequence of stages -/

/-- A formula applied to all inputs and some constants. -/
def oneApp (f : Slp) (n : Nat) (cs : List Int) : Chain :=
  ⟨n, [(f, (List.range n).map .var ++ cs.map .const)], (List.range' n f.outs.length).map .var⟩

theorem oneApp_eval {R : Type} [CommRing R] (f : Slp) (cs : List Int) (a : List R) :
    (oneApp f a.length cs).eval a = f.eval (a ++ cs.map Int.cast) := by
  have e : ((List.range a.length).map Expr.var ++ cs.map Expr.const).map (Expr.eval a) = a ++ cs.map Int.cast := by
    rw [List.map_append, List.map_map, List.map_map]
    congr 1
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [Expr.eval, List.getD_eq_getElem?_getD, h2]
  simp only [oneApp, Chain.eval, Chain.run]
  rw [show (fun x : Expr => x.eval a) = Expr.eval a from rfl, e, List.map_map]
  apply List.ext_getElem (by simp [Slp.eval])
  intro i h1 h2
  simp [Expr.eval, List.getD_eq_getElem?_getD, h2]

def vars (s n : Nat) : List Net.Lin := (List.range' s n).map Lin.var

theorem vars_eval {m : Nat} (v : Nat → ZMod m) (s n : Nat) : (vars s n).map (·.eval v) = (List.range' s n).map v := by
  simp [vars]

/-- With `n` entries, of which the first stage takes `n₀`, and `m` further columns; the stages have the numbers
`p`, `a`, `b`, `d`. -/
def steps (n n₀ m p a b d : Nat) : List FStep :=
  ⟨p, vars 0 1, 1, 2 * n⟩ :: ⟨a, vars 1 (2 * n₀), 1 + 2 * n, 5⟩ ::
    ((List.range m).map fun t => ⟨b, vars (1 + 2 * n + 5 * t) 5 ++ vars (1 + 2 * n₀ + 8 * t) 8, 1 + 2 * n + 5 * (t + 1), 5⟩) ++
    [⟨d, vars (1 + 2 * n + 5 * m) 5, 1 + 2 * n + 5 * (m + 1), 3⟩]

def noSide : Side := { words := [], sums := [], elems := [] }

def sidesOf (l : List (Nat × Side × Side)) (k : Nat) : List (Side × Side) :=
  (List.range k).map fun i => (l.lookup i).getD (noSide, noSide)

def hInt : Int := offset
def halfInt : Int := ((params384.p + 1) / 2 : Nat)

theorem length_entry (c : Comb P384.F) (t k j neg e) : (c.entry t k j neg e).length = 2 := rfl

theorem core_of {c : Form} {ls twin} {F : Calls} {p a b d n₀ m k : Nat} {ai ao bi bo di do' : Side} {lens g}
    {first : List P384.F → List P384.F}
    (hne : a ≠ p ∧ b ≠ p ∧ b ≠ a ∧ d ≠ p ∧ d ≠ a ∧ d ≠ b)
    (hp : Meets P384.p (baseIn P384.n fmt384) (rowsSide c.n) (F.fn p) fun a b => b = c.rows ls twin (a.getD 0 0).val)
    (ha : Meets P384.p ai ao (F.fn a) fun x y => y = first x)
    (hb : Meets P384.p bi bo (F.fn b) fun x y => y = (combOf ls twin).column (x.take 5) (x.drop 5))
    (hd : Meets P384.p di do' (F.fn d) fun x y => y = (combOf ls twin).last x)
    (hrow : ∀ k, ∀ t < m, ((c.rows ls twin k).drop (2 * n₀ + 8 * t)).take 8 = (combOf ls twin).row c.teeth k (m - 1 - t) true)
    (hn : c.n = n₀ + 4 * m)
    (h : checkFn P384.p (sidesOf [(p, baseIn P384.n fmt384, rowsSide c.n), (a, ai, ao), (b, bi, bo), (d, di, do')] k) lens
      (baseIn P384.n fmt384) (looseOut 3 fmt384) g (steps c.n n₀ m p a b d) (vars (1 + 2 * c.n + 5 * (m + 1)) 3) = true) :
    Meets P384.p (baseIn P384.n fmt384) (looseOut 3 fmt384) (g.eval F) fun x y =>
      y = (combOf ls twin).last ((combOf ls twin).state c.teeth (x.getD 0 0).val
        (first ((c.rows ls twin (x.getD 0 0).val).take (2 * n₀))) m m) := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hne
  let R : Nat → List P384.F → List P384.F → Prop := fun id x y =>
    if id = p then y = c.rows ls twin (x.getD 0 0).val else if id = a then y = first x
    else if id = b then y = (combOf ls twin).column (x.take 5) (x.drop 5) else if id = d then y = (combOf ls twin).last x else True
  refine (checkFn_sound (R := R) h fun id i o hio => ?_).mono ?_
  · simp only [sidesOf, List.getElem?_map, Option.map_eq_some_iff] at hio
    obtain ⟨j, hj, e⟩ := hio
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hj
    simp only [List.getElem_range, List.lookup_cons, List.lookup_nil] at e
    by_cases e1 : id = p
    · subst e1; simp at e; obtain ⟨rfl, rfl⟩ := e; simpa [R] using hp
    by_cases e2 : id = a
    · subst e2; simp [beq_eq_false_iff_ne.2 e1] at e; obtain ⟨rfl, rfl⟩ := e; simpa [R, e1] using ha
    by_cases e3 : id = b
    · subst e3; simp [beq_eq_false_iff_ne.2 e1, beq_eq_false_iff_ne.2 e2] at e; obtain ⟨rfl, rfl⟩ := e
      simpa [R, e1, e2] using hb
    by_cases e4 : id = d
    · subst e4; simp [beq_eq_false_iff_ne.2 e1, beq_eq_false_iff_ne.2 e2, beq_eq_false_iff_ne.2 e3] at e
      obtain ⟨rfl, rfl⟩ := e; simpa [R, e1, e2, e3] using hd
    simp [beq_eq_false_iff_ne.2 e1, beq_eq_false_iff_ne.2 e2, beq_eq_false_iff_ne.2 e3, beq_eq_false_iff_ne.2 e4] at e
    obtain ⟨rfl, rfl⟩ := e
    exact fun x _ => ⟨⟨nothing, nothing, nothing, nothing⟩, by simp [R, e1, e2, e3, e4]⟩
  · rintro x y hx - ⟨v, e, hs, rfl⟩
    have hx0 : x.getD 0 0 = v 0 := by rw [e, hx]; rfl
    rw [hx0]
    simp only [steps, List.mem_cons, List.mem_append, List.mem_map, List.mem_range, List.not_mem_nil, or_false,
      or_imp, forall_and, forall_eq, FStep.Holds, vars_eval, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, List.map_append] at hs
    obtain ⟨⟨s1, s2, s3⟩, s4⟩ := hs
    simp only [R, ite_true, n1, n2, n3, n4, n5, n6, ite_false] at s1 s2 s3 s4
    have s1' : (List.range' 1 (2 * c.n)).map v = c.rows ls twin (v 0).val := s1
    have part : ∀ o l, o + l ≤ 2 * c.n → (List.range' (1 + o) l).map v = ((c.rows ls twin (v 0).val).drop o).take l := by
      intro o l hl
      rw [← s1', ← List.map_drop, ← List.map_take, List.drop_range', List.take_range'_of_length_ge (by omega), Nat.mul_one]
    have st : ∀ t ≤ m, (List.range' (1 + 2 * c.n + 5 * t) 5).map v = (combOf ls twin).state c.teeth (v 0).val
        (first ((c.rows ls twin (v 0).val).take (2 * n₀))) m t := by
      intro t
      induction t with
      | zero => intro _; rw [Comb.state, ← List.drop_zero (l := c.rows ls twin _), ← part 0 _ (by omega)]; exact s2
      | succ t ih =>
        intro ht
        rw [s3 t ht, List.take_left' (by simp), List.drop_left' (by simp), ih (by omega), Comb.state, Nat.add_assoc 1,
          part _ _ (by omega), hrow _ t ht]
    rw [vars_eval, s4, st m le_rfl]

theorem meets_oneApp {i o : Side} {f P s n cs} (h : Refines P384.p i o f P (oneApp s n cs).eval) (hn : i.elems.length = n) :
    Meets P384.p i o f fun x y => y = s.eval (x ++ cs.map Int.cast) :=
  h.meets.mono fun x y hx _ e => by rw [e, ← hn, ← hx, oneApp_eval]

theorem restate {F : Calls} {id i o f t t'} (h : Refines params384.p i o (Fn.eval F f) (f.Pre F) (Chain.eval t))
    (e : Exact F id f) (ht : t = t') : Refines P384.p i o (F.fn id) (f.Pre F) (Chain.eval t') :=
  (funext fun x => (e x).1 : F.fn id = _) ▸ ht ▸ h

def topChain (twin : Bool) : Chain :=
  if twin then oneApp offset_top_twin.prog 10 [hInt] else oneApp offset_top.prog 10 [hInt, halfInt]
def firstChain : Chain := oneApp offset_first.prog 8 [hInt]
def columnChain (twin : Bool) : Chain := oneApp (if twin then offset_column_twin.prog else offset_column.prog) 13 [hInt, halfInt]
def lastChain : Chain := oneApp pair_minus_sum.prog 5 [halfInt]

theorem consts (ls twin) : ((hInt : Int) : P384.F) = (combOf ls twin).H ∧ ((halfInt : Int) : P384.F) = (combOf ls twin).half :=
  ⟨Int.cast_natCast _, Int.cast_natCast _⟩

theorem column_meets {ls twin i o f P} (h : Refines P384.p i o f P (columnChain twin).eval) (hn : i.elems.length = 13) :
    Meets P384.p i o f fun x y => y = (combOf ls twin).column (x.take 5) (x.drop 5) :=
  (meets_oneApp h hn).mono fun x y _ _ e => by
    rw [e, Comb.column, List.take_append_drop, ← (consts ls twin).1, ← (consts ls twin).2]; rfl

theorem last_meets {ls twin i o f P} (h : Refines P384.p i o f P lastChain.eval) (hn : i.elems.length = 5) :
    Meets P384.p i o f fun x y => y = (combOf ls twin).last x :=
  (meets_oneApp h hn).mono fun x y _ _ e => by rw [e, Comb.last, ← (consts ls twin).2]; rfl

theorem scalar_range {x : List W} (hx : (baseIn P384.n fmt384).InRange x) :
    0 < (((baseIn P384.n fmt384).res P384.p x).getD 0 0).val ∧ (((baseIn P384.n fmt384).res P384.p x).getD 0 0).val < P384.n := by
  have hk := (sum_runs [(64, 0, 6, ⟨1, P384.n - 1⟩)] (by decide +kernel)).1 hx.2.1 _ (List.mem_singleton_self _)
  simp only at hk
  rw [Side.res_runs (d := baseIn P384.n fmt384) [(64, 0, 6)] (by decide +kernel), List.map, List.getD_cons_zero,
    ZMod.val_cast_of_lt (lt_trans (show val 64 (sub x 0 6) < P384.n by omega) P384.n_lt_p)]
  omega

/-- The parts of a fixed-base core: numbers of the functions, and the sides of the stages. -/
structure Parts where
  recode : Nat
  select : Nat
  pick : Nat
  first : Nat × Side × Side
  column : Nat × Side × Side
  last : Nat × Side × Side
  lens : List Nat

def Parts.check (q : Parts) (c : Form) (n₀ m : Nat) (pick core : Fn) : Bool :=
  pick == pickFn q.recode q.select (12 * c.n) &&
  decide (q.first.1 ≠ q.pick ∧ q.column.1 ≠ q.pick ∧ q.column.1 ≠ q.first.1 ∧ q.last.1 ≠ q.pick ∧ q.last.1 ≠ q.first.1 ∧
    q.last.1 ≠ q.column.1) &&
  q.first.2.1.elems.length == 2 * n₀ && q.column.2.1.elems.length == 13 && q.last.2.1.elems.length == 5 &&
  checkFn P384.p (sidesOf [(q.pick, baseIn P384.n fmt384, rowsSide c.n), q.first, q.column, q.last] q.lens.length) q.lens
    (baseIn P384.n fmt384) (looseOut 3 fmt384) core (steps c.n n₀ m q.pick q.first.1 q.column.1 q.last.1)
    (vars (1 + 2 * c.n + 5 * (m + 1)) 3)

variable {q : Parts} {F : Calls} {twin : Bool} {sel pick core : Fn} {Pa Pb Pd : List W → Prop}

theorem small_rows (ls twin k) : ∀ t < 12, ((smallForm.rows ls twin k).drop (2 * 5 + 8 * t)).take 8 =
    (combOf ls twin).row smallForm.teeth k (12 - 1 - t) true := fun t ht => by interval_cases t <;> rfl

theorem large_rows (ls twin k) : ∀ t < 11, ((largeForm.rows ls twin k).drop (2 * 4 + 8 * t)).take 8 =
    (combOf ls twin).row largeForm.teeth k (11 - 1 - t) true := fun t ht => by interval_cases t <;> rfl

def topFn (c : Comb P384.F) (x : List P384.F) : List P384.F :=
  if c.twin then offset_top_twin.prog.eval (x ++ [c.H]) else offset_top.prog.eval (x ++ [c.H] ++ [c.half])

def firstFn (c : Comb P384.F) (x : List P384.F) : List P384.F := offset_first.prog.eval (x ++ [c.H])

theorem top_meets {ls twin i o f P} (h : Refines P384.p i o f P (topChain twin).eval) (hn : i.elems.length = 10) :
    Meets P384.p i o f fun x y => y = topFn (combOf ls twin) x := by
  cases twin
  · exact (meets_oneApp (s := offset_top.prog) (cs := [hInt, halfInt]) h hn).mono fun x y _ _ e => by
      rw [e, topFn, ← (consts ls false).1, ← (consts ls false).2, List.append_assoc]; rfl
  · exact (meets_oneApp (s := offset_top_twin.prog) (cs := [hInt]) h hn).mono fun x y _ _ e => by
      rw [e, topFn, ← (consts ls true).1]; rfl

theorem first_meets {ls twin i o f P} (h : Refines P384.p i o f P firstChain.eval) (hn : i.elems.length = 8) :
    Meets P384.p i o f fun x y => y = firstFn (combOf ls twin) x :=
  (meets_oneApp h hn).mono fun x y _ _ e => by rw [e, firstFn, ← (consts ls twin).1]; rfl

theorem small_model (ls twin k) : (combOf ls twin).last ((combOf ls twin).state smallForm.teeth k
    (topFn (combOf ls twin) ((smallForm.rows ls twin k).take (2 * 5))) 12 12) = (combOf ls twin).coreBase k := by
  have : (smallForm.rows ls twin k).take (2 * 5) =
    (combOf ls twin).entry small k 13 false 3 ++ (combOf ls twin).row small k 12 true := rfl
  rw [this, Comb.coreBase, Comb.firstSmall, topFn]; rfl

theorem large_model (ls twin k) : (combOf ls twin).last ((combOf ls twin).state largeForm.teeth k
    (firstFn (combOf ls twin) ((largeForm.rows ls twin k).take (2 * 4))) 11 11) = (combOf ls twin).coreBaseLarge k := by
  have : (largeForm.rows ls twin k).take (2 * 4) = (combOf ls twin).row large k 11 false := rfl
  rw [this, Comb.coreBaseLarge, Comb.firstLarge, firstFn]; rfl

theorem small_tables : smallForm.tablesOk smallTables = true := by decide +kernel
theorem large_tables : largeForm.tablesOk largeTables = true := by decide +kernel

theorem coreBase_small (h : q.check smallForm 5 12 pick core = true)
    (hsel : smallForm.selectOk smallTables sel = true) (hl : sel.outs.length = 636)
    (hr : ∀ x, F.fn q.recode x = ref.small.eval F x) (hs : ∀ x, F.fn q.select x = sel.eval F x)
    (hp : ∀ x, F.fn q.pick x = pick.eval F x)
    (ha : Refines P384.p q.first.2.1 q.first.2.2 (F.fn q.first.1) Pa (topChain twin).eval)
    (hb : Refines P384.p q.column.2.1 q.column.2.2 (F.fn q.column.1) Pb (columnChain twin).eval)
    (hd : Refines P384.p q.last.2.1 q.last.2.2 (F.fn q.last.1) Pd lastChain.eval) :
    CoreBase P384 fmt384 (core.eval F) := by
  simp only [Parts.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨rfl, hne⟩, l1⟩, l2⟩, l3⟩, h⟩ := h
  have p := pick_meets (r := q.recode) (s := q.select) (show smallForm.Wf by unfold Form.Wf; decide) (by decide) (by decide)
    small_tables (Form.selects hsel F) hl (funext hr ▸ recodes_small F) hs twin
  have := core_of (n₀ := 5) (m := 12) hne (funext hp ▸ p) (top_meets (ls := smallTables) ha l1) (column_meets hb l2) (last_meets hd l3)
    (small_rows _ _) rfl h
  intro x hx
  obtain ⟨h0, h1⟩ := scalar_range hx
  obtain ⟨X, Y, Z, e, j⟩ := coreBase_shipped twin h0 h1
  refine ⟨(this x hx).1, ?_⟩
  have e' := (this x hx).2.trans ((small_model ..).trans e)
  beta_reduce
  rw [e']
  exact j

theorem coreBase_large (h : q.check largeForm 4 11 pick core = true)
    (hsel : largeForm.selectOk largeTables sel = true) (hl : sel.outs.length = 576)
    (hr : ∀ x, F.fn q.recode x = ref.large.eval F x) (hs : ∀ x, F.fn q.select x = sel.eval F x)
    (hp : ∀ x, F.fn q.pick x = pick.eval F x)
    (ha : Refines P384.p q.first.2.1 q.first.2.2 (F.fn q.first.1) Pa firstChain.eval)
    (hb : Refines P384.p q.column.2.1 q.column.2.2 (F.fn q.column.1) Pb (columnChain twin).eval)
    (hd : Refines P384.p q.last.2.1 q.last.2.2 (F.fn q.last.1) Pd lastChain.eval) :
    CoreBase P384 fmt384 (core.eval F) := by
  simp only [Parts.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨rfl, hne⟩, l1⟩, l2⟩, l3⟩, h⟩ := h
  have p := pick_meets (r := q.recode) (s := q.select) (show largeForm.Wf by unfold Form.Wf; decide) (by decide) (by decide)
    large_tables (Form.selects hsel F) hl (funext hr ▸ recodes_large F) hs twin
  have := core_of (n₀ := 4) (m := 11) hne (funext hp ▸ p) (first_meets (ls := largeTables) (twin := twin) ha l1) (column_meets hb l2) (last_meets hd l3)
    (large_rows _ _) rfl h
  intro x hx
  obtain ⟨h0, h1⟩ := scalar_range hx
  obtain ⟨X, Y, Z, e, j⟩ := coreBaseLarge_shipped twin h0 h1
  refine ⟨(this x hx).1, ?_⟩
  have e' := (this x hx).2.trans ((large_model ..).trans e)
  beta_reduce
  rw [e']
  exact j

end NistP.Cores.P384Adx
