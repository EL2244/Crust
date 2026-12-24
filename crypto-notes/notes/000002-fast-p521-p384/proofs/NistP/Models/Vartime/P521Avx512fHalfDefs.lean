import NistP.Models.Vartime.P521Ifma512HalfRules
import NistP.Models.P521Avx512f.Mul
import NistP.Models.Specs.PlaneFourMultiples
import NistP.Models.Specs.WindowTwicePlusFrame
import NistP.Models.Specs.JacNLift
import NistP.Models.Specs.SlopeAddSym
import NistP.Models.Specs.SlopeSubSym
/-!
# P-521, AVX-512F design: rules and script for `[u]A + [w]B + [t]G` with public data

The numbers are written with signs `±1`, 265 for `A` and `B`, twice 265 for `G`; five signs make a digit.  For each of 53 places the
three points of the digits are added in lanes, and the sums are joined by `32 R + S`.  The result's `Z` is assumed not to be zero;
then no factor of it is, and no addition was exceptional.  The four numbers whose bits are the signs stand 300 bits apart in the number
whose bits the rules read.
-/
namespace NistP.Models.Vartime.P521Avx512f
open NistP.Link NistP.Sched NistP.Arith.Net
open NistP.Models.P521Ifma512 (five odd16 lem E.number)
open NistP.Models.Vartime.P521Ifma512 (assume assume_sound apartPost apartPost_holds apart_of_x linE)

variable {C : Curve} {I : Interp C.Point C.F} {x : Nat}

/-- Points over one denominator with different x-coordinates are neither equal nor opposite. -/
def apart : Link.Spec :=
  { Specs.jacN_diff.spec with pre := Specs.jacN_diff.spec.pre ++ Specs.jacN_diff.spec.post, forbid := [], post := apartPost }

theorem apart_sound (hj : Has I (E.jacN C) := by rfl) (hn : Has I (E.nz C) := by rfl) (hp : Has I (E.pnz C) := by rfl) :
    Lemma I x apart := by
  refine .of rfl rfl rfl fun a P y _ hP hpre => ?_
  obtain ⟨Q, S, rfl⟩ := List.length_eq_two.1 hP
  obtain ⟨p0, p1, p2⟩ := List.forall_iff_forall_mem.2 hpre
  obtain ⟨u, w, q, -, e, -⟩ := hj.elim (Q' := Q) p0 (by simp [Sched.Lin.eval]) rfl
  obtain ⟨u', w', s, -, e', -⟩ := hj.elim (Q' := S) p1 (by simp [Sched.Lin.eval]) rfl
  have h : Expr.eval a (.var 0) - Expr.eval a (.var 3) ≠ 0 := hn.elim p2 rfl rfl
  exact apartPost_holds hp (apart_of_x q s fun h' => h (by rw [e, e', h', sub_self]))

/-- `2 R + T`, which is right if its denominator is not zero. -/
def twicePlus : Link.Spec :=
  { Specs.window_twice_plus_frame.spec with
    pre := Specs.window_twice_plus_frame.spec.pre.reverse
    forbid := []
    post := [{ rep := condId Id.jacL, pt := [(2, 0), (1, 1)], args := [.var 8, .var 6, .var 7, .mul (.var 8) (.var 5), .var 9] }] }

theorem twicePlus_sound (hj : Has I (E.jacN C) := by rfl) (hc : Has I (E.cond (E.jacL C)) := by rfl) :
    twicePlus.Sound I x fun a b => Formulas.window_twice_plus_frame.prog.eval a = b := by
  intro a g b P y ha hg hb hP _ hR hpre _
  obtain ⟨R, T, rfl⟩ := List.length_eq_two.1 hP
  obtain ⟨F, rfl⟩ := List.length_eq_one_iff.1 hg
  obtain ⟨X', N', Z', L', rfl⟩ := list_four hb
  obtain ⟨X, a, rfl, ha'⟩ := cons_of_len (n := 4) ha
  obtain ⟨Y, Z, u, w, rfl⟩ := list_four ha'
  obtain ⟨p1, p0⟩ := List.forall_iff_forall_mem.2 hpre
  have q0 : Rep.jacN R X (2 * Y) (Z * F) :=
    hj.elim (Q' := R) (l' := [X, 2 * Y, Z * F]) p0 (by simp [Sched.Lin.eval]) (show [X, ((2 : ℤ) : C.F) * Y, Z * F] = _ by simp)
  have q1 : Rep.jacN T u (2 * w) F :=
    hj.elim (Q' := T) (l' := [u, 2 * w, F]) p1 (by simp [Sched.Lin.eval]) (show [u, ((2 : ℤ) : C.F) * w, F] = _ by simp)
  refine ⟨[], rfl, List.forall_iff_forall_mem.1 (hc.intro (Q' := (2 : ℤ) • R + T) (l' := [Z', X', N', Z' * F, L'])
    (by simp [Sched.Lin.eval]) rfl fun hz => ?_)⟩
  have c := fun χ => hz (Formulas.window_twice_plus_frame.case1 (two_ne C) (three_ne C) q0 q1 hR χ)
  exact Formulas.window_twice_plus_frame.correct (two_ne C) (three_ne C) q0 q1 hR (fun h => c (.inl h))
    (fun h => c (.inr (.inl h))) fun h => c (.inr (.inr h))

/-- The condition holds. -/
def release : Link.Spec where
  nArg := 5
  nPt := 1
  pre := [{ rep := condId Id.jacL, pt := [(1, 0)], args := vars 0 5 }, { rep := 1, args := [.var 0] }]
  post := [{ rep := Id.jacL, pt := [(1, 0)], args := vars 1 4 }]

theorem release_sound (hc : Has I (E.cond (E.jacL C)) := by rfl) (hn : Has I (E.nz C) := by rfl)
    (hl : Has I (E.jacL C) := by rfl) : Lemma I x release := by
  refine .of rfl rfl rfl fun a P y _ _ hpre => ?_
  obtain ⟨p0, p1⟩ := List.forall_iff_forall_mem.2 hpre
  exact List.forall_iff_forall_mem.1 (hl.intro rfl rfl (hc.elim p0 rfl rfl (hn.elim p1 rfl rfl)))

/-- `jacN_lift` that finds the factor from the new denominator. -/
def liftTo : Link.Spec := { Specs.jacN_lift.spec with pre := [0, 4, 2, 3, 1].map (Specs.jacN_lift.spec.pre.getD · default) }

theorem liftTo_sound (hj : Has I (E.jacN C) := by rfl) (hn : Has I (E.nz C) := by rfl) (he : Has I (E.eq C) := by rfl) :
    Lemma I x liftTo := fun a g b P y h1 h2 h3 h4 h5 h6 h7 =>
  Specs.jacN_lift.sound C I x hj hn he a g b P y h1 h2 h3 h4 h5 h6 fun f hf => h7 f (by revert f; decide)

/-- Coordinates of one point over one denominator are equal. -/
def equal : Link.Spec where
  nArg := 5
  nPt := 1
  pre := [{ rep := Id.jac, pt := [(1, 0)], args := vars 0 3 }, { rep := Id.jac, pt := [(1, 0)], args := [.var 3, .var 4, .var 2] }]
  post := [{ rep := 0, args := [.var 0, .var 3] }, { rep := 0, args := [.var 1, .var 4] }]

theorem equal_sound (hj : Has I (E.jac C) := by rfl) (he : Has I (E.eq C) := by rfl) : Lemma I x equal := by
  refine .of rfl rfl rfl fun a P y _ _ hpre => ?_
  obtain ⟨p0, p1⟩ := List.forall_iff_forall_mem.2 hpre
  obtain ⟨u, w, q, -, e1, e2⟩ := hj.elim p0 rfl rfl
  obtain ⟨u', w', q', -, e1', e2'⟩ := hj.elim p1 rfl rfl
  obtain ⟨rfl, rfl⟩ := q.unique q'
  exact List.forall_iff_forall_mem.1 ⟨he.intro rfl rfl (e1.trans e1'.symm), he.intro rfl rfl (e2.trans e2'.symm)⟩

/-- There are 56 lanes; the last three repeat the first three places, and are listed first. -/
def places : List Nat := [0, 1, 2] ++ List.range 53

def laneOuts : List (List (Int × Nat)) := (List.range 112).map fun i => [(1, (i + 6) % 112)]

/-- Arguments: the number of signs, which stands at bit `o`, and the coordinates of the sixteen odd multiples. -/
def picks (id o : Nat) : Gather where
  nArg := 33
  pre := [{ rep := id, args := [.var 0] }]
  tabs := [⟨odd16, (List.range 16).map fun e => .var (1 + 2 * e), some ((List.range 16).map fun e => .var (2 + 2 * e))⟩]
  picks := places.map fun i => ⟨0, (five (o + 5 * i)).headD .one, (five (o + 5 * i)).tail⟩
  outs := laneOuts

def lookAt (r i : Nat) : Look := ⟨odd16, [(1, r)], (five (300 * r + 5 * i)).headD .one, (five (300 * r + 5 * i)).tail⟩

def tableG : Table := ⟨2 ^ 269, [1, 2, 4, 8, 16, 2 ^ 265, 2 ^ 266, 2 ^ 267, 2 ^ 268]⟩

def lookG (r i : Nat) : Look :=
  ⟨tableG, [(1, r)], .bit (904 + 5 * i), (List.range 5).map (fun j => .bit (600 + 5 * i + j)) ++ (five (900 + 5 * i)).tail⟩

def storedG : Stored where
  nArg := 2
  pre := [{ rep := 62, args := [.var 0] }, { rep := 63, args := [.var 1] }]
  looks := places.map (lookG 0)
  outs := laneOuts

structure Ids where
  pickA : Nat
  pickB : Nat
  look : Nat
  window : Nat
  /-- a number that no stage has -/
  free : Nat

/-- Rules 11 to 38. -/
def halfRules (s : Ids) : List Rule :=
  [Specs.plane_entry_with_scale.rule, Specs.plane_dbl_with_scale.rule, Specs.planeEta_plane.rule,       -- 11 12 13
    Specs.plane_four_multiples.rule, Specs.jacN_nz.rule, Specs.jacN_scale.rule,                          -- 14 15 16
    Specs.slope_add.rule, Specs.slope_add_sep.rule, Specs.slope_add_sym.rule,                            -- 17 18 19
    Specs.slope_sub.rule, Specs.slope_sub_sep.rule, Specs.slope_sub_sym.rule,                            -- 20 21 22
    .real s.pickA (picks 60 0).spec, .real s.pickB (picks 61 300).spec, .real s.look storedG.spec,       -- 23 24 25
    .real s.free assume, lem apart, Specs.jacN_jacL.rule, Specs.jacL_jacN.rule,                          -- 26 .. 29
    Specs.window_double_frame.rule, Specs.window_double_even_frame.rule, Specs.ladder_double_4m4s.rule,  -- 30 31 32
    .virt Formulas.window_twice_plus_frame.prog twicePlus, lem release,                                  -- 33 34
    .virt ⟨3, [], [2]⟩ (P521Avx512f.values 3 1 1 Specs.jacN_nz.spec.pre),                                -- 35
    .virt ⟨2, [], [0, 1]⟩ (P521Avx512f.values 2 2 0 []), lem liftTo, lem equal]                          -- 36 37 38

def sumsBy (diff : Nat) : Act :=
  .auto { over := Id.jacN, diff := diff, lift := 1, plus := 2, minus := 3, addSym := 4, subSym := 5,
          slopePlus := [17, 18, 19], slopeMinus := [20, 21, 22], near := false }

/-- `1, 3` and `8, 16, 24, 32` times each point from the slope plane, then their sums; `k` local values are there before. -/
def tableActs (k : Nat) : List Act :=
  [0, 1].flatMap (fun r =>
    let read := [Act.use { rule := 13 }, .use { rule := 14 }, .use { rule := 15 }]
    .use { rule := 11, pts := [some [(1, r)]] } :: read ++ List.replicate 3 (.use { rule := 12 }) ++ read ++
      [.spread, .use { rule := 37, pts := [some [(3, r)]], vars := List.replicate 6 none ++ at' [k + 38 * r + 37] }]) ++
  [sumsBy 0]

/-- The point whose coordinates are `u, w`, over the denominator that makes them so. -/
def exact (glob : Bool) (u w : Expr) : Act :=
  .each { rule := 16, glob := glob, like := some u, vars := [none, none, none, some u, some (.smul 2 w)] } Id.jacN 8

def entryActs (r : Nat) : List Act :=
  (List.range 16).flatMap fun e => [exact false (.var (1 + 2 * e)) (.var (2 + 2 * e)),
    .use { rule := 7, pts := [some [(2 * e + 1, r)]], vars := at' [1 + 2 * e, 2 + 2 * e] }]

/-- The steps that begin the slope of a sum in one of the three repeated lanes.  They are left out, so that the search follows
the first lanes; nothing more is needed of the others than that their factors of the denominator are not zero. -/
def repeated (s : Ids) (code : Code) : List Nat :=
  let base := fun (id : Nat) => ((code.steps.find? (·.id = id)).map (·.base)).getD 0
  [1, 3, 5].flatMap fun j =>
    let is := fun (id v : Nat) => v == base id + j || v == base id + j + 106
    ((code.steps.zipIdx.filter fun e => e.1.args.any fun a =>
      match a.terms with
      | [u, w] => u.2 + w.2 == 0 && (is s.pickA u.1 && is s.pickB w.1 || is s.pickB u.1 && is s.pickA w.1)
      | _ => false).map (·.2)).tail

def halfScript (s : Ids) (left : List Nat) : Script := fun i f =>
  let k := f.args.length
  let points := [0, 2, 4].map (fun i => Act.use { rule := 38, vars := (at' [k + i, k + i + 1, 0, k + i + 106, k + i + 107]).set 2 none }) ++
    [.all { rule := 6 } Id.jac 56]
  if f.id = s.pickA then [tableActs (f.args.length + f.n) ++ entryActs 0 ++ [.use { rule := 23, pts := [some [(1, 0)]] }] ++ points]
  else if f.id = s.pickB then [entryActs 1 ++ [.use { rule := 24, pts := [some [(1, 1)]] }] ++ points]
  else if f.id = s.look then [.use { rule := 25 } :: points]
  else if f.id = s.free then [[.use { rule := 26 }, .spread]]
  else if left.contains i then [] else [[.inline]]

/-- After all steps: the sums of the places, the windows, the end.  A window takes `N, X, L, Z` and `x, y`; local value 0
is the common denominator. -/
def halfLast (s : Ids) (code : Code) : List Act :=
  let ws := code.steps.filter (·.id = s.window)
  let arg := fun (f : FStep) (i : Nat) => linE (f.args.getD i default)
  let r := fun (i : Nat) => linE (code.res.getD i default)
  let double := Act.try ([(30, 0), (31, 0), (32, 0), (32, 2)].map fun d =>
    { rule := d.1, max := d.2, vars := [none, none, none, none, some (.var 0)] })
  let half : Int := (params521.p + 1) / 2
  [sumsBy 27, exact true (arg (ws.headD default) 1) (.smul half (arg (ws.headD default) 0)), .use { rule := 35 },
    .use { rule := 28 }] ++
  ws.zipIdx.flatMap (fun (f, w) => [exact true (arg f 4) (arg f 5),
    .use { rule := 36, glob := true, vars := [some (arg f 4), some (arg f 5)] }, double, double, double, double,
    .use { rule := 29 }, .use { rule := 33, max := 3, vars := [none, none, none] ++ at' [1 + 22 * w, 2 + 22 * w, 0] },
    .use { rule := 34 }]) ++
  [.use { rule := 29 }, exact true (r 0) (r 1), .use { rule := 7, glob := true, vars := [some (r 0), some (r 1), some (r 2)] }]

/-- The points are `A, B, G`, then their look-ups; the inputs are the four numbers whose bits are the signs, and the coordinates. -/
def halfSpec : Link.Spec where
  nArg := 8
  nOut := 3
  nPt := 3
  abs := true
  looks := (List.range 53).map (lookAt 0) ++ (List.range 53).map (lookAt 1) ++ (List.range 53).map (lookG 2)
  pre := (List.range 4).map (fun i => { rep := 60 + i, args := [.var i] }) ++
    [{ rep := Id.aff, pt := [(1, 0)], args := [.var 4, .var 5] }, { rep := Id.aff, pt := [(1, 1)], args := [.var 6, .var 7] },
      { rep := 7, pt := [(1, 2)] }]
  forbid := [[(1, 0)], [(1, 1)], [(1, 2)]]
  post := [{ rep := Id.jac, args := vars 8 3
             pt := (List.range 53).flatMap fun i => [(32 ^ i, 3 + i), (32 ^ i, 56 + i), (32 ^ i, 109 + i)] }]

def halfSteps (s : Ids) (code : Code) : List FStep := code.steps ++ [⟨s.free, [code.res.getD 2 default], 0, 0⟩]

def halfCfg (s : Ids) (code : Code) : Cfg :=
  code.cfg params521 (halfRules s) [Id.jac, Id.jacN, Id.jacL, Id.aff, Id.plane, Id.planeEta] [odd16, tableG]

def halfCheck (s : Ids) (code : Code) : Bool :=
  P521Ifma512.arities code && code.steps.all (·.id != s.free) && code.progs.all (·.1 != s.free) && code.res.length == 3 &&
    !([s.pickA, s.pickB, s.look].contains s.free) &&
    halfSpec.check (halfCfg s code) (halfScript s (repeated s code)) [] (halfLast s code) (halfSteps s code) code.res

end NistP.Models.Vartime.P521Avx512f
