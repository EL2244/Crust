import Aggregate.Kernel.Proof.Fast.Gadgets
import Aggregate.Kernel.Proof.Follows.Recorder
open Aggregate.Iop.Fidelity.Fast

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Fidelity.Kernel

variable {R : Type} [Add R] [Mul R] [Ck R]

theorem eq_one {O : Ops R} :
    (@Fast.one R O) = (@one R O) := by
  first | rfl | (funext; unfold Fast.one one; try dsimp only)

theorem eq_compl {O : Ops R} :
    (@Fast.compl R _ O) = (@compl R _ O) := by
  delta Fast.compl compl
  try simp only [eq_add, eq_one]
  all_goals rfl

theorem eq_eq1 {O : Ops R} :
    (@Fast.eq1 R _ O) = (@eq1 R _ O) := by
  delta Fast.eq1 eq1
  try simp only [eq_add, eq_one]
  all_goals rfl

theorem eq_pairUp {O : Ops R} :
    (@Fast.pairUp R _ O) = (@pairUp R _ O) := by
  have h : ∀ l, Fast.pairUp O l = pairUp O l := by
    intro l
    induction l using List.rec with
    | nil => rfl
    | cons a l _ =>
      suffices t : ∀ (n : Nat) (m : List (Lc R)), m.length ≤ n → Fast.pairUp O m = pairUp O m from t _ _ (Nat.le_refl _)
      intro n
      induction n with
      | zero => intro m hm; cases m with | nil => rfl | cons _ _ => exact nomatch hm
      | succ n ih =>
        intro m hm
        rcases m with _ | ⟨x, _ | ⟨y, m⟩⟩
        · rfl
        · rfl
        · show Fast.add O x y :: Fast.pairUp O m = add O x y :: pairUp O m
          rw [eq_add, ih m (by simp only [List.length_cons] at hm; omega)]
  exact funext h

theorem eq_sumFuel {O : Ops R} (n : Nat) (l : List (Lc R)) (h : l.length ≤ n) : Fast.sumFuel O n l = sum O l := by
  induction n generalizing l with
  | zero =>
    rcases l with _ | ⟨x, l⟩
    · rw [sum]; rfl
    · simp at h
  | succ n ih =>
    rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
    · rw [sum]; rfl
    · rw [sum]; rfl
    · show Fast.sumFuel O n (Fast.pairUp O (x :: y :: l)) = _
      rw [eq_pairUp, sum, ih _ (by rw [pairUp_length]; simp only [List.length_cons] at h ⊢; omega)]

theorem eq_sum {O : Ops R} :
    (@Fast.sum R _ O) = (@sum R _ O) :=
  funext fun xs => eq_sumFuel xs.length xs (Nat.le_refl _)

theorem eq_lincombK {O : Ops R} :
    (@Fast.lincombK R _ _ O) = (@lincombK R _ _ O) := by
  delta Fast.lincombK lincombK
  try simp only [eq_scale, eq_sum]
  all_goals rfl

theorem sim_need {x1 : Bool} :
    Sim (@need R x1) (@Fast.need R x1) := by
  cases x1
  · exact ⟨fun _ e => (nomatch e), fun _ _ _ _ e => nomatch e⟩
  · exact Sim.prim (fun _ => id) fun pl gr li pe ra an nP nG nL w u n o _ _ _ _ _ _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, o.plain, o.grp, o.lin, o.unit, o.ands, o.and⟩⟩

theorem sim_needK {O : Ops R} {x2 : List (Lc R)} :
    Sim (@needK R O x2) (@Fast.needK R O x2) := by
  unfold needK Fast.needK
  try simp only [len_eq, eq_kv]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_need
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem join3Any_eq {O : Ops R} (a b c : Lc R) : join3Any O a b c = joinAny O [a, b, c] := by
  funext s; unfold join3Any joinAny Fast.need
  simp only [List.map, Fast.fits, kvo, bind, StateT.bind]
  cases Fast.kv O a <;> cases Fast.kv O b <;> cases Fast.kv O c <;> rfl

theorem join4Any_eq {O : Ops R} (a b c d : Lc R) : join4Any O a b c d = joinAny O [a, b, c, d] := by
  funext s; unfold join4Any joinAny Fast.need
  simp only [List.map, Fast.fits, kvo, bind, StateT.bind]
  cases Fast.kv O a <;> cases Fast.kv O b <;> cases Fast.kv O c <;> cases Fast.kv O d <;> rfl

theorem join3_eq {O : Ops R} (a b c : Lc R) : join3 O a b c = joinAny O [a, b, c] := by
  rw [← join3Any_eq]; unfold join3; split
  · refine cond_same fun h0 => cond_same fun h1 => cond_same fun f => funext fun s => ?_
    obtain ⟨k0, k1, k2, -, z0, z1, z2, -⟩ := fine4_spec f
    have := lt_of_ble h0; have := lt_of_ble h1
    simp only [join3Any, Fast.kv, Fast.scale, k0, k1, k2, z0, z1, z2, eq_add, cond_true]
    simp (disch := omega) only [add_lt, add_nil_left]
  · rfl

theorem join4_eq {O : Ops R} (a b c d : Lc R) : join4 O a b c d = joinAny O [a, b, c, d] := by
  rw [← join4Any_eq]; unfold join4; split
  · refine cond_same fun h0 => cond_same fun h1 => cond_same fun h2 => cond_same fun f => funext fun s => ?_
    obtain ⟨k0, k1, k2, k3, z0, z1, z2, z3⟩ := fine4_spec f
    have := lt_of_ble h0; have := lt_of_ble h1; have := lt_of_ble h2
    simp only [join4Any, Fast.kv, Fast.scale, k0, k1, k2, k3, z0, z1, z2, z3, eq_add, cond_true]
    simp (disch := omega) only [add_lt, add_nil_left]
  · rfl

theorem join_any {O : Ops R} (w : List (Lc R)) : Fast.join O w = joinAny O w := by
  unfold Fast.join; split
  · exact join3_eq ..
  · exact join4_eq ..
  · rfl

theorem sim_join {O : Ops R} {x4 : List (Lc R)} : Sim (join O x4) (Fast.join O x4) := by
  rw [join_any]; unfold join joinAny
  simp only [eq_fits, eq_joinAt]
  exact Sim.bind sim_need fun _ => Sim.pure _

theorem sim_combK {O : Ops R} {x4 : List (Lc R)} {x5 : List Nat} :
    Sim (@combK R _ _ O x4 x5) (@Fast.combK R _ _ O x4 x5) := by
  unfold combK Fast.combK
  try simp only [len_eq, eq_lincombK]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_needK
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_eachFold {O : Ops R} {x4 : Type} {x5 : Type} {x6 : List x4} {x7 : x5} {x8 : x5 → x4 → M R x5} {x8' : x5 → x4 → M R x5} (hx8 : ∀ y0 y1, Sim (x8 y0 y1) (x8' y0 y1)) :
    Sim (@eachFold R _ _ O x4 x5 x6 x7 x8) (@Fast.eachFold R _ _ _ O x4 x5 x6 x7 x8') := by
  unfold eachFold Fast.eachFold
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_flush | with_reducible apply hx8
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_scope {O : Ops R} {x4 : Type} {x5 : M R x4} {x5' : M R x4} (hx5 : Sim x5 x5') :
    Sim (@scope R _ _ O x4 x5) (@Fast.scope R _ _ _ O x4 x5') := by
  unfold scope Fast.scope
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_flush | with_reducible apply hx5
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_hintE {O : Ops R} :
    Sim (@hintE R O) (@Fast.hintE R O) := by
  exact Sim.prim (fun c => by cases c; exact id) fun pl gr li pe ra an nP nG nL w u n o _ _ _ _ _ _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, o.plain, o.grp, o.lin, o.unit, o.ands, o.and⟩⟩

theorem sim_assertZero {x1 : Lc R} :
    Sim (@assertZero R x1) (@Fast.assertZero R _ x1) := by
  refine Sim.prim (fun c => ?_) fun pl gr li pe ra an nP nG nL w u n o _ _ _ _ _ => ?_
  · cases c; simp only [Fast.assertZero]; cases Ck.lin _ x1 <;> simp [dead, lit_eq']
  · simp only [Fast.assertZero]; cases h : Ck.lin nL x1 <;> simp only [cond_true, cond_false, dead, lit_eq']
    · intro e; cases e
    · intro _; exact ⟨by first | rfl | trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, o.plain, o.grp, cons_ok h o.lin, o.unit, o.ands, o.and⟩

theorem sim_assertEq {O : Ops R} {x3 : Lc R} {x4 : Lc R} :
    Sim (@assertEq R _ O x3 x4) (@Fast.assertEq R _ _ O x3 x4) := by
  unfold assertEq Fast.assertEq
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_assertZero
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_assertMulKE {O : Ops R} {x2 : Lc R} {x3 : Lc R} {x4 : Lc R} :
    Sim (@assertMulKE R O x2 x3 x4) (@Fast.assertMulKE R _ O x2 x3 x4) := by
  unfold assertMulKE Fast.assertMulKE
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_assertMul
     | with_reducible apply sim_needK | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_mul {O : Ops R} {x2 : Lc R} {x3 : Lc R} :
    Sim (@mul R O x2 x3) (@Fast.mul R _ O x2 x3) := by
  unfold mul Fast.mul
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_assertMul
     | with_reducible apply sim_hintE | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_sq {O : Ops R} {x2 : Lc R} :
    Sim (@sq R O x2) (@Fast.sq R _ O x2) := by
  unfold sq Fast.sq
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mul
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_mulAdd {O : Ops R} {x3 : Lc R} {x4 : Lc R} {x5 : Lc R} :
    Sim (@mulAdd R _ O x3 x4 x5) (@Fast.mulAdd R _ _ O x3 x4 x5) := by
  unfold mulAdd Fast.mulAdd
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_assertMul
     | with_reducible apply sim_hintE | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_chainFrom {O : Ops R} {x3 : Lc R} {x4 : Nat} {x5 : List (Lc R × Lc R)} {x6 : Lc R} (h : x5.length ≤ x4) :
    Sim (@chainFrom R _ O x3 x5 x6) (@Fast.chainFrom R _ _ O x3 x4 x5 x6) := by
  induction x4 generalizing x5 x6 with
  | zero =>
    rw [chainFrom, if_pos (by omega), Fast.chainFrom, eq_add]
    exact sim_group
  | succ n ih =>
    rw [chainFrom, Fast.chainFrom]
    replace ih := fun p => @ih (x5.drop 16) p (by rw [List.length_drop]; omega)
    simp +zetaDelta only [eq_add]
    repeat' first
       | intro _ | with_reducible assumption | with_reducible apply Sim.pure
       | with_reducible apply SimT.pure | with_reducible apply Sim.bind
       | with_reducible apply SimT.bind | with_reducible apply SimT.lift
       | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
       | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
       | with_reducible apply SimT.turnsT | with_reducible apply sim_group
       | with_reducible apply sim_hintE | with_reducible apply_assumption -exfalso -symm | split
       | with_reducible apply SimT.run | apply SimT.mk

theorem sim_assertDot {O : Ops R} {x3 : List (Lc R)} {x4 : List (Lc R)} {x5 : Lc R} :
    Sim (@assertDot R _ O x3 x4 x5) (@Fast.assertDot R _ _ O x3 x4 x5) := by
  unfold assertDot Fast.assertDot
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_need
     | exact sim_chainFrom (by rw [List.length_zip]; exact Nat.min_le_left _ _) | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_assertGroup {O : Ops R} {x3 : List (Lc R)} {x4 : List (Lc R)} {x5 : Lc R} :
    Sim (@assertGroup R _ O x3 x4 x5) (@Fast.assertGroup R _ _ O x3 x4 x5) := by
  unfold assertGroup Fast.assertGroup
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_need
     | with_reducible apply sim_assertDot | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_dot {O : Ops R} {x3 : List (Lc R)} {x4 : List (Lc R)} :
    Sim (@dot R _ O x3 x4) (@Fast.dot R _ _ O x3 x4) := by
  unfold dot Fast.dot
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_hintE
     | with_reducible apply sim_assertDot | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_fix {O : Ops R} {x3 : Lc R} :
    Sim (@fix R _ O x3) (@Fast.fix R _ _ O x3) := by
  unfold fix Fast.fix
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_hintE
     | with_reducible apply sim_assertEq | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_split {O : Ops R} {x3 : R → Nat → R} {x4 : Lc R} :
    Sim (@split R _ O x3 x4) (@Fast.split R _ _ O x3 x4) := by
  unfold split Fast.split
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_fix
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_inv {O : Ops R} {x2 : Lc R} :
    Sim (@inv R O x2) (@Fast.inv R _ O x2) := by
  unfold inv Fast.inv
  try simp only [len_eq, eq_one]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_assertMul
     | with_reducible apply sim_hintE | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_sqrtHint {O : Ops R} {x2 : Lc R} :
    Sim (@sqrtHint R O x2) (@Fast.sqrtHint R _ O x2) := by
  unfold sqrtHint Fast.sqrtHint
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_assertMul
     | with_reducible apply sim_hintE | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_allBits {O : Ops R} {x4 : List (Lc R)} :
    Sim (@allBits R _ _ O x4) (@Fast.allBits R _ _ _ O x4) := by
  unfold allBits Fast.allBits
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_assertBits
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_bits {O : Ops R} {x4 : Lc R} :
    Sim (@bits R _ _ O x4) (@Fast.bits R _ _ _ O x4) := by
  unfold bits Fast.bits
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_zeroK
     | with_reducible apply sim_hintK | with_reducible apply sim_combK
     | with_reducible apply sim_allBits | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_prod {O : Ops R} {x2 : List (Lc R)} :
    Sim (@prod R O x2) (@Fast.prod R _ O x2) := by
  unfold prod Fast.prod
  try simp only [len_eq, eq_one]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mul
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_eqEval {O : Ops R} {x3 : List (Lc R)} {x4 : List (Lc R)} :
    Sim (@eqEval R _ O x3 x4) (@Fast.eqEval R _ _ O x3 x4) := by
  unfold eqEval Fast.eqEval
  try simp only [len_eq, eq_eq1]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_need
     | with_reducible apply sim_prod | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_lerp {O : Ops R} {x3 : Lc R} {x4 : Lc R} {x5 : Lc R} :
    Sim (@lerp R _ O x3 x4 x5) (@Fast.lerp R _ _ O x3 x4 x5) := by
  unfold lerp Fast.lerp
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mul
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_nextClaim {O : Ops R} {x3 : Lc R} {x4 : Lc R} {x5 : Lc R} {x6 : Lc R} :
    Sim (@nextClaim R _ O x3 x4 x5 x6) (@Fast.nextClaim R _ _ O x3 x4 x5 x6) := by
  unfold nextClaim Fast.nextClaim
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mul
     | with_reducible apply sim_mulAdd | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_halves {O : Ops R} {x4 : Lc R → Lc R → M R (Lc R)} {x4' : Lc R → Lc R → M R (Lc R)} {x5 : Nat → Nat}
    {hc : ∀ n, 2 < n → 0 < x5 n ∧ x5 n < n} {x6 : Nat} {x7 : List (Lc R)} (h : x7.length ≤ x6) (hx4 : ∀ y0 y1, Sim (x4 y0 y1) (x4' y0 y1)) :
    Sim (@halves R _ _ O x4 x5 hc x7) (@Fast.halves R _ _ _ O x4' x5 x6 x7) := by
  induction x6 generalizing x7 <;> rcases x7 with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  case zero.cons.cons.cons => simp at h
  case' succ.cons.cons.cons n ih =>
    have k := hc (a :: b :: c :: l).length (by simp)
    have lo := @ih ((a :: b :: c :: l).take (x5 (a :: b :: c :: l).length)) (by rw [List.length_take]; omega)
    have hi := @ih ((a :: b :: c :: l).drop (x5 (a :: b :: c :: l).length)) (by rw [List.length_drop]; omega)
  all_goals
    rw [halves.eq_def, Fast.halves.eq_def]
    dsimp only
    try simp +zetaDelta only [if_true, if_false, ↓reduceIte, eq_add, eq_one, eq_sum]
    repeat' first
       | intro _ | with_reducible assumption | with_reducible apply Sim.pure
       | with_reducible apply SimT.pure | with_reducible apply Sim.bind
       | with_reducible apply SimT.bind | with_reducible apply SimT.lift
       | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
       | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
       | with_reducible apply SimT.turnsT | with_reducible apply sim_each
       | with_reducible apply sim_need | with_reducible apply hx4
       | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
       | apply SimT.mk

theorem sim_eqWires {O : Ops R} {x4 : List (Lc R)} :
    Sim (@eqWires R _ _ O x4) (@Fast.eqWires R _ _ _ O x4) := by
  unfold eqWires Fast.eqWires
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mul
     | with_reducible apply sim_halves (Nat.le_refl _) | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_onehot {O : Ops R} {x4 : List (Lc R)} :
    Sim (@onehot R _ _ O x4) (@Fast.onehot R _ _ _ O x4) := by
  unfold onehot Fast.onehot
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mulKK
     | with_reducible apply sim_halves (Nat.le_refl _) | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_grow {O : Ops R} {x3 : List (Lc R)} {x4 : Lc R} :
    Sim (@grow R _ O x3 x4) (@Fast.grow R _ _ O x3 x4) := by
  unfold grow Fast.grow
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mul
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_eqTabScaled {O : Ops R} {x3 : Option (Lc R)} {x4 : List (Lc R)} :
    Sim (@eqTabScaled R _ O x3 x4) (@Fast.eqTabScaled R _ _ O x3 x4) := by
  unfold eqTabScaled Fast.eqTabScaled
  try simp only [len_eq, eq_add, eq_one]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_grow
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_eqTab {O : Ops R} {x3 : List (Lc R)} :
    Sim (@eqTab R _ O x3) (@Fast.eqTab R _ _ O x3) := by
  unfold eqTab Fast.eqTab
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_eqTabScaled
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_eqFirst {O : Ops R} {x4 : List (Lc R)} {x5 : Nat} :
    Sim (@eqFirst R _ _ O x4 x5) (@Fast.eqFirst R _ _ _ O x4 x5) := by
  unfold eqFirst Fast.eqFirst
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_each
     | with_reducible apply sim_need | with_reducible apply sim_mul | with_reducible apply sim_eqTab
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_eqAt {O : Ops R} {x3 : List (Lc R)} {x4 : Nat} :
    Sim (@eqAt R _ O x3 x4) (@Fast.eqAt R _ _ O x3 x4) := by
  unfold eqAt Fast.eqAt
  try simp only [len_eq, eq_compl]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_prod
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_eqTabs {O : Ops R} {x4 : List (Lc R)} :
    Sim (@eqTabs R _ _ O x4) (@Fast.eqTabs R _ _ _ O x4) := by
  unfold eqTabs Fast.eqTabs
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_eqWires
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_tensor {O : Ops R} {x4 : List (Lc R × Lc R)} :
    Sim (@tensor R _ _ O x4) (@Fast.tensor R _ _ _ O x4) := by
  unfold tensor Fast.tensor
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_each
     | with_reducible apply sim_need | with_reducible apply sim_mul
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_fold16 {O : Ops R} {x4 : List (Lc R)} {x5 : List (List (Lc R))} :
    Sim (@fold16 R _ _ O x4 x5) (@Fast.fold16 R _ _ _ O x4 x5) := by
  unfold fold16 Fast.fold16
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_each
     | with_reducible apply sim_need | with_reducible apply sim_dot
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_monomials {O : Ops R} {x2 : List (Lc R)} {x3 : Lc R} :
    Sim (@monomials R O x2 x3) (@Fast.monomials R _ O x2 x3) := by
  unfold monomials Fast.monomials
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mulKK
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_selectors {O : Ops R} {x4 : List (Lc R)} :
    Sim (@selectors R _ _ O x4) (@Fast.selectors R _ _ _ O x4) := by
  unfold selectors Fast.selectors
  try simp only [len_eq, eq_one]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_onehot
     | with_reducible apply sim_monomials | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem eq_corners {O : Ops R} :
    (@Fast.corners R _ O) = (@corners R _ O) := by
  funext v k s
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp only [Fast.corners, corners, ih, eq_add]

theorem joinOf_eq {O : Ops R} (o : Nat) : joinOf O o = fun w => Fast.join O (((w.take 7).drop o).take 4) := by
  funext w; unfold joinOf; split
  · by_cases h : o = 0
    · subst h; rfl
    · by_cases h' : o = 4
      · subst h'; rfl
      · rw [Bool.eq_false_iff.2 fun e => h (Nat.eq_of_beq_eq_true e), Bool.eq_false_iff.2 fun e => h' (Nat.eq_of_beq_eq_true e)]; rfl
  · rfl

theorem sim_selectedAny {O : Ops R} {x4 : Nat} {x5 : List (Lc R)} {x6 : List (List (Lc R))} {x7 : List (Lc R)} {x8 : Nat} :
    Sim (selectedAt O x4 x5 x6 x7 x8) (selectedAny O x4 x5 x6 x7 x8) := by
  unfold selectedAt selectedAny
  simp only [joinOf_eq, eq_add, eq_corners]
  exact Sim.bind (Sim.seq (fun _ => sim_join) _) fun _ => Sim.bind sim_join fun _ =>
    Sim.ite sim_assertDot (Sim.ite sim_assertMulKE sim_assertGroup)

theorem sim_selectedAt {O : Ops R} {x4 : Nat} {x5 : List (Lc R)} {x6 : List (List (Lc R))} {x7 : List (Lc R)} {x8 : Nat} :
    Sim (selectedAt O x4 x5 x6 x7 x8) (Fast.selectedAt O x4 x5 x6 x7 x8) := by
  unfold Fast.selectedAt; split
  · rename_i b l r
    have e : selectedTwo O b l r x7 x8 = selectedAny O 1 [b] [l, r] x7 x8 := by
      funext s; unfold selectedTwo selectedAny Fast.assertMulKE Fast.needK Fast.need
      simp only [seq, bind, StateT.bind, pure, StateT.pure, List.all_cons, List.all_nil, Bool.and_true, eq_kv,
        List.getD_cons_zero, show ¬ (3 < 1) by decide, if_false, if_true]
      cases kv O b <;> rfl
    rw [e]; exact sim_selectedAny
  · exact sim_selectedAny

theorem sim_selected {O : Ops R} {x4 : Nat} {x5 : List (Lc R)} {x6 : List (List (Lc R))} {x7 : List (Lc R)} :
    Sim (@selected R _ _ O x4 x5 x6 x7) (@Fast.selected R _ _ _ O x4 x5 x6 x7) := by
  unfold selected Fast.selected
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_eqK
     | with_reducible apply sim_selectedAt | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_twoBits {O : Ops R} {x4 : Lc R} {x5 : Lc R} :
    Sim (@twoBits R _ _ O x4 x5) (@Fast.twoBits R _ _ _ O x4 x5) := by
  unfold twoBits Fast.twoBits
  try simp only [len_eq, eq_add, eq_scale]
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

theorem sim_newSel {O : Ops R} {x4 : Nat} {x5 : List (Lc R)} :
    Sim (@newSel R _ _ O x4 x5) (@Fast.newSel R _ _ _ O x4 x5) := by
  unfold newSel Fast.newSel
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_allBits
     | with_reducible apply sim_selectors | with_reducible apply sim_twoBits
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_selectAny {O : Ops R} {x4 : Nat} {x5 : List (List (Lc R))} {x6 : List (Lc R)} :
    Sim (selectNew O x4 x5 x6) (selectAny O x4 x5 x6) :=
  Sim.bind sim_need fun _ => Sim.bind (Sim.seq (fun _ => sim_hintK) _) fun _ => Sim.bind sim_newSel fun _ =>
    Sim.bind sim_selected fun _ => Sim.pure _

theorem sim_selectNew {O : Ops R} {x4 : Nat} {x5 : List (List (Lc R))} {x6 : List (Lc R)} :
    Sim (selectNew O x4 x5 x6) (Fast.selectNew O x4 x5 x6) := by
  unfold Fast.selectNew; split
  · exact sim_selectAny
  · exact sim_selectAny

theorem sim_correlate {O : Ops R} {x4 : List (Lc R)} {x5 : List (Lc R)} :
    Sim (@correlate R _ _ O x4 x5) (@Fast.correlate R _ _ _ O x4 x5) := by
  unfold correlate Fast.correlate
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_each
     | with_reducible apply sim_eachFold | with_reducible apply sim_mulAdd
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_hornerStep {O : Ops R} {x3 : Lc R} {x4 : Lc R} {x5 : Hx R} :
    Sim (@hornerStep R _ O x3 x4 x5) (@Fast.hornerStep R _ _ O x3 x4 x5) := by
  unfold hornerStep Fast.hornerStep
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_hintE
     | with_reducible apply sim_mulAdd | with_reducible apply sim_assertGroup
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_hornerTop {O : Ops R} {x2 : Hx R} :
    Sim (@hornerTop R O x2) (@Fast.hornerTop R _ O x2) := by
  unfold hornerTop Fast.hornerTop
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mul
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_horner {O : Ops R} {x4 : Nat} {x5 : List (Lc R)} {x6 : Nat → Hx R} :
    Sim (@horner R _ _ O x4 x5 x6) (@Fast.horner R _ _ _ O x4 x5 x6) := by
  unfold horner Fast.horner
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_eachFold
     | with_reducible apply sim_sq | with_reducible apply sim_hornerStep
     | with_reducible apply sim_hornerTop | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_rsTarget {O : Ops R} {x4 : Nat} {x5 : Nat → List Nat} {x6 : List (Lc R)} {x7 : List (Lc R)} :
    Sim (@rsTarget R _ _ O x4 x5 x6 x7) (@Fast.rsTarget R _ _ _ O x4 x5 x6 x7) := by
  unfold rsTarget Fast.rsTarget
  try simp only [len_eq, eq_lincombK]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_each
     | with_reducible apply sim_fix | with_reducible apply sim_horner
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

end Aggregate.Iop.Fidelity.Kernel
