import Aggregate.Kernel.Proof.Follows.Base
open Aggregate.Iop.Fidelity.Fast

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Fidelity.Kernel

variable {R : Type} [Add R] [Mul R] [Ck R]

theorem addIn_eq (O : Ops R) (v : Nat) (c : R) (a : Lc R) (rest : Lc R → Lc R) (h : ∀ b, rest b = add O a b) (b : Lc R) :
    addIn O v c a rest b = add O ((v, c) :: a) b := by
  induction b with
  | nil => simp [addIn, add]
  | cons z b ih =>
    obtain ⟨w, d⟩ := z
    rw [addIn, add, ih, h, h]
    simp only [Bool.cond_eq_ite, Nat.ble_eq]
    by_cases h1 : v < w
    · rw [if_neg (Nat.not_le.2 h1), if_pos h1]
    · rw [if_pos (Nat.not_lt.1 h1), if_neg h1]
      by_cases h2 : w < v
      · rw [if_neg (Nat.not_le.2 h2), if_pos h2]
      · rw [if_pos (Nat.not_lt.1 h2), if_neg h2]; rfl

theorem cons_ok {γ : Type} {P : γ → Prop} {x : γ} {l : List γ} (h : P x) (k : ∀ r ∈ l, P r) : ∀ r ∈ x :: l, P r :=
  List.forall_mem_cons.2 ⟨h, k⟩

theorem eq_unitCol :
    (@Fast.unitCol ) = (@unitCol ) := by
  first | rfl | (funext; unfold Fast.unitCol unitCol; try dsimp only)

theorem eq_andCol :
    (@Fast.andCol ) = (@andCol ) := by
  first | rfl | (funext; unfold Fast.andCol andCol; try dsimp only)

theorem eq_stmt :
    (@Fast.stmt ) = (@stmt ) := by
  first | rfl | (funext; unfold Fast.stmt stmt; try dsimp only)

theorem eq_add {O : Ops R} :
    (@Fast.add R _ O) = (@add R _ O) := by
  rw [add_eq]
  funext a b
  induction a generalizing b with
  | nil => simp [addS, add]
  | cons x a ih => exact addIn_eq O x.1 x.2 a _ ih b

theorem eq_scale {O : Ops R} :
    (@Fast.scale R _ O) = (@scale R _ O) := by
  rw [scale_eq]
  funext a e
  induction a with
  | nil => rfl
  | cons x a ih =>
    obtain ⟨v, c⟩ := x
    rw [scaleS, ih]
    show cond (O.isZero (c * e)) _ _ = _
    cases h : O.isZero (c * e) <;> simp [scale, h] <;> rfl

theorem eq_var {O : Ops R} :
    (@Fast.var R O) = (@var R O) := by
  first | rfl | (funext; unfold Fast.var var; try dsimp only)

theorem eq_kv {O : Ops R} :
    (@Fast.kv R O) = (@kv R O) := by
  rw [kv_eq]
  funext a
  induction a with
  | nil => rfl
  | cons x a ih => obtain ⟨v, c⟩ := x; rw [kvS, ih]; cases h : O.isK c <;> simp [kv, h]

theorem eq_joinAt {O : Ops R} :
    (@Fast.joinAt R _ _ O) = (@joinAt R _ _ O) := by
  funext w l p s
  induction l generalizing p s with
  | nil => rfl
  | cons x l ih => cases x <;> simp only [Fast.joinAt, joinAt, ih, eq_add, eq_scale]

theorem kvo_eq {O : Ops R} (x : Option (Lc R)) : kvo O x = x.all (kv O) := by
  cases x <;> simp [kvo, eq_kv]

theorem eq_fits {O : Ops R} : (@Fast.fits R O) = (@fits R O) := by
  funext l
  match l with
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => simp [Fast.fits, fits, kvo_eq, Bool.cond_eq_ite]
  | _ :: _ :: _ :: _ :: _ :: _ => simp [Fast.fits, fits]

theorem sim_linAny {O : Ops R} {l : List (Option (Lc R))} : Sim (linRow O l) (linAny O l) := by
  refine Sim.prim (fun c => ?_) fun pl gr li pe ra an nP nG nL w u n o _ _ _ _ _ => ?_
  · cases c; unfold linAny putLin; cases l.all Option.isNone <;> simp only [cond_true, cond_false, imp_self]
    cases Fast.fits O l <;> cases Ck.lin (R := R) _ _ <;> simp [dead, lit_eq']
  · unfold linAny putLin linRow
    simp only [eq_fits, eq_joinAt, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure]
    cases l.all Option.isNone
    · cases h : fits O l <;> cases h' : Ck.lin nL (joinAt O O.y l 0 []) <;>
        simp only [cond_true, cond_false, dead, lit_eq', Bool.true_eq_false, false_imp_iff]
      intro _; exact ⟨trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, o.plain, o.grp, cons_ok h' o.lin, o.unit, o.ands, o.and⟩
    · intro _; exact ⟨trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, o⟩

theorem lin4_eq {O : Ops R} (a b c d : Option (Lc R)) : lin4 O a b c d = linAny O [a, b, c, d] := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem sim_lin4 {O : Ops R} {a b c d : Option (Lc R)} : Sim (linRow O [a, b, c, d]) (lin4 O a b c d) :=
  lin4_eq (O := O) a b c d ▸ sim_linAny

theorem sim_linRow {O : Ops R} {x4 : List (Option (Lc R))} : Sim (linRow O x4) (Fast.linRow O x4) := by
  unfold Fast.linRow
  split
  · exact sim_lin4
  · exact sim_linAny

theorem sim_flush {O : Ops R} :
    Sim (@flush R _ _ O) (@Fast.flush R _ _ _ O) := by
  refine Sim.prim (fun c => ?_) fun pl gr li pe ra an nP nG nL w u n o _ _ _ _ _ => ?_
  · obtain ⟨_, _, _, pe, _⟩ := c
    cases pe
    · exact id
    · exact (sim_linRow (O := O)).mono _
  · cases pe
    · intro _; exact ⟨by first | rfl | trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, o⟩
    · exact (sim_linRow (O := O)).step ⟨pl, gr, li, [], ra, an, nP, nG, nL, w, u, n, false⟩ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, o.plain, o.grp, o.lin, o.unit, o.ands, o.and⟩

theorem sim_zeroK {O : Ops R} {x4 : Lc R} :
    Sim (@zeroK R _ _ O x4) (@Fast.zeroK R _ _ _ O x4) := by
  refine Sim.prim (fun c => ?_) fun pl gr li pe ra an nP nG nL w u n o _ _ _ _ _ => ?_
  · obtain ⟨_, _, _, pe, _⟩ := c
    match pe with
    | [_, _, _] => exact (sim_linRow (O := O)).mono _
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => exact id
  · match pe with
    | [_, _, _] => exact (sim_linRow (O := O)).step ⟨pl, gr, li, [], ra, an, nP, nG, nL, w, u, n, false⟩ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, o.plain, o.grp, o.lin, o.unit, o.ands, o.and⟩
    | [] | [_] | [_, _] => intro _; exact ⟨by first | rfl | trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, o.plain, o.grp, o.lin, o.unit, o.ands, o.and⟩⟩
    | _ :: _ :: _ :: _ :: r =>
      intro _
      unfold zeroK
      rw [if_neg (by simp)]
      exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, o.plain, o.grp, o.lin, o.unit, o.ands, o.and⟩⟩

theorem sim_eqK {O : Ops R} {x4 : Lc R} {x5 : Lc R} :
    Sim (@eqK R _ _ O x4 x5) (@Fast.eqK R _ _ _ O x4 x5) := by
  unfold eqK Fast.eqK
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_zeroK
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_hintK {O : Ops R} :
    Sim (@hintK R O) (@Fast.hintK R O) := by
  exact Sim.prim (fun c => by cases c; exact id) fun pl gr li pe ra an nP nG nL w u n o _ _ _ _ _ _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, o.plain, o.grp, o.lin, o.unit, o.ands, o.and⟩⟩

theorem sim_assertMul {x1 : Lc R} {x2 : Lc R} {x3 : Lc R} :
    Sim (@assertMul R x1 x2 x3) (@Fast.assertMul R _ x1 x2 x3) := by
  refine Sim.prim (fun c => ?_) fun pl gr li pe ra an nP nG nL w u n o _ _ _ _ _ => ?_
  · cases c; simp only [Fast.assertMul]; cases Ck.plain _ x1 x2 x3 <;> simp [dead, lit_eq']
  · simp only [Fast.assertMul]; cases h : Ck.plain nP x1 x2 x3 <;> simp only [cond_true, cond_false, dead, lit_eq']
    · intro e; cases e
    · intro _; exact ⟨by first | rfl | trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, cons_ok h o.plain, o.grp, o.lin, o.unit, o.ands, o.and⟩

theorem sim_group {x1 : List (Lc R × Lc R)} {x2 : Lc R} :
    Sim (@group R x1 x2) (@Fast.group R _ x1 x2) := by
  refine Sim.prim (fun c => ?_) fun pl gr li pe ra an nP nG nL w u n o _ _ _ _ _ => ?_
  · cases c; simp only [Fast.group]; cases (Nat.ble x1.length 16 && Ck.grp _ x1 x2) <;> simp [dead, lit_eq']
  · simp only [Fast.group]; cases h : (Nat.ble x1.length 16 && Ck.grp nG x1 x2) <;> simp only [cond_true, cond_false, dead, lit_eq']
    · intro e; cases e
    · intro _; exact ⟨by first | rfl | trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        decide_eq_false (Nat.not_lt.2 (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.1 h).1)), o.plain,
        cons_ok (Bool.and_eq_true_iff.1 h).2 o.grp, o.lin, o.unit, o.ands, o.and⟩

theorem sim_mulKK {O : Ops R} {x2 : Lc R} {x3 : Lc R} :
    Sim (@mulKK R O x2 x3) (@Fast.mulKK R _ O x2 x3) := by
  unfold mulKK Fast.mulKK
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_hintK
     | with_reducible apply sim_assertMul | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_bitsAny {O : Ops R} {x4 : List (Lc R)} : Sim (assertBits O x4) (bitsAny O x4) := by
  refine ⟨fun c => ?_, fun s c hc o => ?_⟩
  · unfold bitsAny; cases x4.isEmpty <;> simp only [cond_true, cond_false, imp_self]
    cases Fast.fits O _ <;> simp only [cond_true, cond_false]
    · intro e; cases e
    · exact sim_assertMul.mono c
  · unfold bitsAny assertBits; simp only [eq_fits, eq_joinAt]
    cases x4.isEmpty <;> simp only [cond_true, cond_false]
    · cases h : fits O (x4.map some) <;> simp only [cond_true, cond_false]
      · intro e; cases e
      · simp only [Bool.false_eq_true, if_false, h]
        intro e
        exact ⟨trivial, (sim_assertMul.step { s with bad := s.bad || !true } c hc
          ⟨by simp [o.bad], o.plain, o.grp, o.lin, o.unit, o.ands, o.and⟩ e).2⟩
    · intro _; exact ⟨trivial, hc, o⟩

theorem sim_assertBits {O : Ops R} {x4 : List (Lc R)} : Sim (assertBits O x4) (Fast.assertBits O x4) := by
  unfold Fast.assertBits; split
  · rename_i b
    have e : bitsAny O [b] = cond (Fast.kv O b) (Fast.assertMul (Fast.scale O b (O.y 0)) (Fast.scale O b (O.y 0))
        (Fast.scale O b (O.y 0 * O.y 0))) fun _ => ((), dead) := by
      funext s; simp only [bitsAny, List.map, Fast.fits, kvo]; cases Fast.kv O b <;> rfl
    exact e ▸ sim_bitsAny
  · exact sim_bitsAny

theorem sim_andSlot :
    Sim (@andSlot R) (@Fast.andSlot R _) := by
  refine Sim.prim (fun c => ?_) fun pl gr li pe ra an nP nG nL w u n o _ _ _ _ _ => ?_
  · cases c; simp only [Fast.andSlot]; cases Ck.and R _ <;> simp [dead, lit_eq']
  · simp only [Fast.andSlot]; cases h : Ck.and R n <;> simp only [cond_true, cond_false, dead, lit_eq']
    · intro e; cases e
    · intro _; exact ⟨by first | rfl | trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, o.plain, o.grp, o.lin, o.unit,
        cons_ok (Nat.lt_succ_self n) fun m hm => Nat.lt_succ_of_lt (o.ands m hm),
        fun m hm => (Nat.lt_succ_iff_lt_or_eq.1 hm).elim (o.and m) fun e => e ▸ h⟩

theorem sim_and {O : Ops R} {x4 : Lc R} {x5 : Lc R} :
    Sim (@and R _ _ O x4 x5) (@Fast.and R _ _ _ O x4 x5) := by
  unfold and Fast.and
  try simp only [len_eq, eq_andCol, eq_var]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_eqK
     | with_reducible apply sim_andSlot | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_each {O : Ops R} {x4 : Type} {x5 : Type} {x6 : List x4} {x7 : x4 → M R x5} {x7' : x4 → M R x5} (hx7 : ∀ y0, Sim (x7 y0) (x7' y0)) :
    Sim (@each R _ _ O x4 x5 x6 x7) (@Fast.each R _ _ _ O x4 x5 x6 x7') := by
  unfold each Fast.each
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_flush | with_reducible apply hx7
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_openUnit :
    Sim (@openUnit R) (@Fast.openUnit R _) := by
  refine Sim.prim (fun c => ?_) fun pl gr li pe ra an nP nG nL w u n o _ _ _ _ _ => ?_
  · cases c; simp only [Fast.openUnit]; cases Ck.unit R _ <;> simp [dead, lit_eq']
  · simp only [Fast.openUnit]; cases h : Ck.unit R u <;> simp only [cond_true, cond_false, dead, lit_eq']
    · intro e; cases e
    · intro _; exact ⟨by first | rfl | trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, o.plain, o.grp, o.lin, cons_ok h o.unit, o.ands, o.and⟩

theorem absorbedFrom_eq {O : Ops R} (id : Nat) (m : List (Option (Lc R))) (k : Nat) :
    absorbedFrom O m (unitCol id k) = (m.zipIdx k).map fun x => x.1.getD (var O (unitCol id x.2)) := by
  induction m generalizing k with
  | nil => rfl
  | cons x m ih => cases x <;> exact congrArg _ (ih (k + 1))

theorem eq_absorbed {O : Ops R} : (@Fast.absorbed R O) = (@absorbed R O) := by
  funext id m; exact absorbedFrom_eq id m 0

theorem lane_eq {O : Ops R} (id : Nat) (m : List (Option (Lc R))) (i : Nat) :
    tie O id m i = lane O (unitCol id i) m[i]? := by
  unfold tie lane; simp only [eq_add, eq_var]; cases m[i]? with
  | none => rfl
  | some x => cases x <;> rfl

theorem cond_same {γ : Type} {b : Bool} {x y : γ} (h : b = true → x = y) : cond b x y = y := by
  cases b
  · rfl
  · exact h rfl

theorem lt_of_ble {a b : Nat} (h : Nat.ble (Nat.succ a) b = true) : a < b := Nat.le_of_ble_eq_true h

theorem add_nil_left {O : Ops R} (b : Lc R) : add O [] b = b := by rw [add]

theorem add_nil_right {O : Ops R} (x : Nat × R) (a : Lc R) : add O (x :: a) [] = x :: a := by rw [add]; simp

theorem add_lt {O : Ops R} {v w : Nat} {c d : R} {a b : Lc R} (h : v < w) :
    add O ((v, c) :: a) ((w, d) :: b) = (v, c) :: add O a ((w, d) :: b) := by rw [add, if_pos h]

theorem add_gt {O : Ops R} {v w : Nat} {c d : R} {a b : Lc R} (h : w < v) :
    add O ((v, c) :: a) ((w, d) :: b) = (w, d) :: add O ((v, c) :: a) b := by
  rw [add, if_neg (Nat.lt_asymm h), if_pos h]

theorem add_one_below {O : Ops R} {v : Nat} {c : R} {b : Lc R} (h : v < firstVar b) : add O [(v, c)] b = (v, c) :: b := by
  cases b with
  | nil => rw [add]; simp
  | cons z b => rw [add_lt (w := z.1) (d := z.2) h, add_nil_left]

theorem add_below {O : Ops R} {v : Nat} {c : R} {a b : Lc R} (h : v < firstVar a) :
    add O a ((v, c) :: b) = (v, c) :: add O a b := by
  cases a with
  | nil => simp only [add_nil_left]
  | cons z a => exact add_gt (v := z.1) (c := z.2) h

theorem fine4_spec {O : Ops R} {a b c d : R} (h : fine4 O a b c d = true) :
    O.isK a = true ∧ O.isK b = true ∧ O.isK c = true ∧ O.isK d = true ∧ O.isZero (Mul.mul a (O.y 0)) = false ∧
      O.isZero (Mul.mul b (O.y 1)) = false ∧ O.isZero (Mul.mul c (O.y 2)) = false ∧
      O.isZero (Mul.mul d (O.y 3)) = false := by simpa [fine4, and_assoc] using h

theorem ones_spec {O : Ops R} (h : plainOnes O = true) :
    O.isK (O.ck 1) = true ∧ O.isZero (Mul.mul (O.ck 1) (O.y 0)) = false ∧ O.isZero (Mul.mul (O.ck 1) (O.y 1)) = false ∧
      O.isZero (Mul.mul (O.ck 1) (O.y 2)) = false ∧ O.isZero (Mul.mul (O.ck 1) (O.y 3)) = false := by
  simpa [plainOnes, and_assoc] using h

theorem scale_cons {O : Ops R} {v : Nat} {c e : R} {a : Lc R} (h : O.isZero (Mul.mul c e) = false) :
    Fast.scale O ((v, c) :: a) e = (v, Mul.mul c e) :: Fast.scale O a e := by
  show (Bool.rec _ _ (O.isZero (Mul.mul c e)) : Lc R) = _
  rw [h]; rfl

theorem kv_cons {O : Ops R} {v : Nat} {c : R} {a : Lc R} (h : O.isK c = true) : Fast.kv O ((v, c) :: a) = Fast.kv O a := by
  show (Bool.rec _ _ (O.isK c) : Bool) = _
  rw [h]; rfl

theorem capHigh_eq {O : Ops R} (o : plainOnes O = true) (c : Nat) (x0 x1 x2 x3 : Lc R) :
    capHigh O c x0 x1 x2 x3 = capAny O c x0 x1 x2 x3 := by
  obtain ⟨k, z0, z1, z2, z3⟩ := ones_spec o
  refine cond_same fun h => funext fun s => ?_
  have h := lt_of_ble h
  simp only [floor4, Nat.lt_min, eq_add, Nat.add_eq] at h
  obtain ⟨⟨⟨a0, a1⟩, a2, a3⟩, b0, b1, b2⟩ := h
  simp only [capAny, lin4, joinOne, kvo, Fast.var, lit_eq', eq_add, Option.isSome, cond_true, Nat.add_eq]
  rw [add_one_below (by omega), add_one_below (by omega), add_one_below (by omega), add_one_below (by omega)]
  simp only [kv_cons k, scale_cons z0, scale_cons z1, scale_cons z2, scale_cons z3, add_nil_left]
  simp (disch := omega) only [add_lt, add_below]
  cases Fast.kv O x0 <;> cases Fast.kv O x1 <;> cases Fast.kv O x2 <;> rfl

theorem capRow_eq {O : Ops R} (c : Nat) (x0 x1 x2 x3 : Lc R) : capRow O c x0 x1 x2 x3 = capAny O c x0 x1 x2 x3 := by
  refine cond_same fun o => ?_
  split
  · rename_i v0 e0 v1 e1 v2 e2 v3 e3
    cases h3 : Nat.ble (Nat.succ v3) c
    · exact capHigh_eq o ..
    refine cond_same fun h0 => cond_same fun h1 => cond_same fun h2 => cond_same fun f => funext fun s => ?_
    obtain ⟨k, y0, y1, y2, y3⟩ := ones_spec o
    obtain ⟨k0, k1, k2, k3, z0, z1, z2, z3⟩ := fine4_spec f
    have := lt_of_ble h0; have := lt_of_ble h1; have := lt_of_ble h2; have := lt_of_ble h3
    simp only [capLow, capAny, lin4, joinOne, kvo, Fast.var, lit_eq', eq_add, Option.isSome, cond_true, Nat.add_eq]
    simp (disch := omega) only [add_gt, add_one_below, add_nil_right]
    simp only [Fast.kv, Fast.scale, k, k0, k1, k2, k3, y0, y1, y2, y3, z0, z1, z2, z3, cond_true]
    simp (disch := omega) only [add_lt, add_gt, add_nil_left, add_nil_right]
  · exact capHigh_eq o ..

theorem rate4_eq {O : Ops R} (c : Nat) (m : List (Option (Lc R))) (k : List (Option (Lc R)) → M R Unit) :
    rate4 O c m k = andThen (rateAny O c m) (k (tail4 m)) := by
  unfold rate4; split
  · rfl
  · rw [cond_same]; · rfl
    intro o
    obtain ⟨k, -, -, z2, z3⟩ := ones_spec o
    funext s
    simp only [rateAny, lin4, lane, joinOne, kvo, Fast.var, lit_eq', eq_add, Option.isSome, cond_true, cond_false,
      Nat.add_eq, List.head?, List.tail, Fast.kv, Fast.scale, k, z2, z3]
    simp (disch := omega) only [add_lt, add_nil_left]
  · rfl

theorem Sim.andThen {α : Type} {p q : M R Unit} {p' q' : M R α} (h : Sim p q) (k : Sim p' q') :
    Sim (p >>= fun _ => p') (Fast.andThen q q') := Sim.bind h fun _ => k

theorem sim_unitRows {O : Ops R} {α : Type} (id : Nat) (m : List (Option (Lc R))) (cap : Nat → Lc R) (a : α) :
    Sim (do
      let _ ← seq (fun g => linRow O ((List.range 4).map fun p =>
        some (add O (var O (unitCol id (16 + (4 * g + p)))) (cap (4 * g + p))))) (List.range 2)
      let _ ← seq (fun g => linRow O ((List.range 4).map fun p => tie O id m (4 * g + p))) (List.range 4)
      pure a)
    (andThen (unitRows O (unitCol id 0) m (cap 0) (cap 1) (cap 2) (cap 3) (cap 4) (cap 5) (cap 6) (cap 7))
      fun s => (a, s)) := by
  simp only [lane_eq]
  unfold unitRows
  simp only [lit_eq', capRow_eq, rate4_eq]
  unfold capAny rateAny tail4
  simp only [eq_add, eq_var, List.head?_eq_getElem?, List.getElem?_tail]
  exact Sim.andThen sim_lin4 (Sim.andThen sim_lin4 (Sim.andThen sim_lin4 (Sim.andThen sim_lin4
    (Sim.andThen sim_lin4 (Sim.andThen sim_lin4 (Sim.pure a))))))

theorem sim_unitA {O : Ops R} {x4 : List (Option (Lc R))} {x5 : Nat → Lc R} : Sim (unitA O x4 x5) (Fast.unitA O x4 x5) :=
  Sim.bind sim_openUnit fun id => sim_unitRows id x4 x5 id

theorem sim_flushIf {O : Ops R} {x4 : Bool} :
    Sim (@flushIf R _ _ O x4) (@Fast.flushIf R _ _ _ O x4) := by
  unfold flushIf Fast.flushIf
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_flush
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_calls {O : Ops R} {x4 : Bool} {x5 : Nat} {x6 : List (Option (Lc R))} {x7 : Nat → Lc R} :
    Sim (@calls R _ _ O x4 x5 x6 x7) (@Fast.calls R _ _ _ O x4 x5 x6 x7) := by
  fun_induction calls O x4 x5 x6 x7
  all_goals
    unfold Fast.calls
    try simp +zetaDelta only [*, if_true, if_false, ↓reduceIte, eq_unitCol, eq_var, eq_absorbed]
    repeat' first
       | intro _ | with_reducible assumption | with_reducible apply Sim.pure
       | with_reducible apply SimT.pure | with_reducible apply Sim.bind
       | with_reducible apply SimT.bind | with_reducible apply SimT.lift
       | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
       | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
       | with_reducible apply SimT.turnsT | with_reducible apply sim_flush
       | with_reducible apply sim_unitA | with_reducible apply sim_flushIf
       | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
       | apply SimT.mk

theorem eq_firstCap {O : Ops R} :
    (@Fast.firstCap R O) = (@firstCap R O) := by
  first | rfl | (funext; unfold Fast.firstCap firstCap; try dsimp only)

theorem sim_hashIn {O : Ops R} {x4 : Nat → Lc R} {x5 : Nat} {x6 : List (Option (Lc R))} :
    Sim (@hashIn R _ _ O x4 x5 x6) (@Fast.hashIn R _ _ _ O x4 x5 x6) := by
  unfold hashIn Fast.hashIn
  try simp only [len_eq, eq_unitCol, eq_var, eq_firstCap]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_calls
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_climb {O : Ops R} {x4 : Nat → Lc R} {x5 : List (Lc R)} {x6 : Nat → Lc R} :
    Sim (@climb R _ _ O x4 x5 x6) (@Fast.climb R _ _ _ O x4 x5 x6) := by
  fun_induction climb O x4 x5 x6
  all_goals
    unfold Fast.climb
    try simp +zetaDelta only [*, if_true, if_false, ↓reduceIte, eq_add]
    repeat' first
       | intro _ | with_reducible assumption | with_reducible apply Sim.pure
       | with_reducible apply SimT.pure | with_reducible apply Sim.bind
       | with_reducible apply SimT.bind | with_reducible apply SimT.lift
       | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
       | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
       | with_reducible apply SimT.turnsT | with_reducible apply sim_group
       | with_reducible apply sim_hashIn | with_reducible apply_assumption -exfalso -symm | split
       | with_reducible apply SimT.run | apply SimT.mk

theorem eq_salt {O : Ops R} :
    (@Fast.salt R O) = (@salt R O) := by
  delta Fast.salt salt
  try simp only [eq_stmt, eq_var]
  all_goals rfl

end Aggregate.Iop.Fidelity.Kernel
