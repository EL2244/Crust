import NistP.Models.Link.ReplaySound
import NistP.Models.Link.Code
import NistP.Models.Specs.PlaneEntryWithScale
import NistP.Models.Specs.PlaneDblWithScale
import NistP.Models.Specs.PlaneEtaPlane
import NistP.Models.Specs.PlaneOddMultiples15
import NistP.Models.Specs.JacNz
import NistP.Models.Specs.JacNNz
import NistP.Models.Specs.JacNJacL
import NistP.Models.Specs.JacLJacN
import NistP.Models.Specs.LadderDouble4m4s
import NistP.Models.Specs.WindowAddFrame
import NistP.Models.Specs.WindowAddLastFrame
import NistP.Models.Specs.WindowDoubleFrame
import NistP.Models.Specs.WindowDoubleEvenFrame
import NistP.Scalar.RecodeThm
import NistP.Spec.Module
import NistP.Spec.P521
/-!
# P-521 on eight AVX-512 lanes: `[k]P`

`K` is `k` or `n - k`, below `2 ^ 520`; the bits of `x = K / 2` are the signs of the digits of
`K ||| 1 = 2 x + 1`, the top one being `+`.  A chain of consecutive doublings in the slope plane gives `2 ^ (64 j) P`; their odd multiples up to 15 are added in columns, and
the columns are joined by windows of four doublings.  The four cases (`K = n - k` or not, `K` odd or even) are checked
one by one.
-/
namespace NistP.Models.P521Avx512f
open NistP.Link NistP.Sched

/-- The numbers of the stages that run no program, the steps and the programs. -/
structure Stages where
  select : Nat
  recode : Nat
  pick : Nat
  steps : List Arith.Net.FStep
  res : List Arith.Net.Lin
  progs : List (Nat × Slp)

/-- For each of `n` inputs the product of the others. -/
def others (n : Nat) : Slp :=
  ⟨n, (List.range (n + 1)).map (fun i => if i = 0 then .const 1 else .mul (.var (n + i - 1)) (.var (i - 1))) ++
    (List.range (n + 1)).map (fun i => if i = 0 then .const 1 else .mul (.var (2 * n + i)) (.var (n - i))) ++
    (List.range n).map fun i => .mul (.var (n + i)) (.var (3 * n - i)),
    List.range' (3 * n + 2) n⟩

/-- A rule without conclusion, by which a program is run on values that the premises find. -/
def values (nArg nOut nPt : Nat) (pre : List Pat) : Spec := { nArg, nOut, nPt, pre, post := [] }

theorem values_sound {I : Interp P521.Point P521.F} {x a b c pre R} : (values a b c pre).Sound I x R :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨[], rfl, fun _ h => by cases h⟩

def mulRules : List Rule :=
  [Specs.plane_entry_with_scale.rule, Specs.plane_dbl_with_scale.rule, Specs.planeEta_plane.rule,      -- 11 12 13
    Specs.plane_odd_multiples_15.rule, Specs.jac_nz.rule, Specs.jacN_nz.rule, Specs.window_double_frame.rule,  -- 14 15 16 17
    Specs.jacN_jacL.rule, Specs.jacL_jacN.rule, Specs.ladder_double_4m4s.rule, Specs.window_add_frame.rule,  -- 18 19 20 21
    .virt ⟨5, [], [0, 1, 2]⟩ (values 5 3 1 Specs.planeEta_plane.spec.pre),                             -- 22
    .virt (others 8) (values 8 8 0 []),                                                                -- 23
    .virt ⟨3, [], [2]⟩ (values 3 1 1 Specs.jacN_nz.spec.pre),                                          -- 24
    Specs.window_double_even_frame.rule, Specs.window_add_last_frame.rule]                             -- 25 26

def globE (l : Arith.Net.Lin) : Expr := l.terms.foldr (fun e r => .add (.smul e.2 (.var e.1)) r) (.const l.c)

def part (j : Nat) : Int := 2 ^ (64 * j)

/-- The odd multiples of lane `j`. -/
def tableOf' (j : Nat) : Table := tblScale (part j) ⟨8, [1, 2, 4]⟩

/-- The run in the plane, then the tables: first each lane alone, which shows that its factor of the denominator is not zero, then over the common
denominator.  `k` is the number of local values. -/
def tableActs (k : Nat) : List Act :=
  let k := k + 5 * 451
  let tab := fun (j : Nat) (g : Expr) => Act.use
    { rule := 14, pts := [some [(part j, 0)], some [(4 * part j, 0)]]
      vars := [none, none, none] ++ at' (List.range' (k + 20 * j) 3) ++ [none, none, none, none, some g] }
  .use { rule := 11 } :: List.replicate 450 (.use { rule := 12 }) ++
  (List.range 8).flatMap (fun j => [.use { rule := 13, pts := [some [(part j, 0)]] },
    .use { rule := 22, pts := [some [(2 * part j, 0)]] }, tab j (.const 1), .use { rule := 15 }]) ++
  .use { rule := 23, vars := at' ((List.range 8).map fun j => k + 20 * j + 19) } ::
  (List.range 8).map fun j => tab j (.var (k + 160 + j))

def mulScript (S : Stages) (code : Code) : Script := fun _ f =>
  if f.id = S.select then
    [tableActs (f.args.length + f.n) ++ [.try (code.uses mulRules f.id), .all { rule := 6 } Id.jac 130,
      .use { rule := 6, pts := [some [(1, 0)]] }]]
  else if (code.progs.lookup f.id).isSome then [[.inline]]
  else [[.try (code.uses mulRules f.id)]]

/-- After all steps: the columns, the windows from the top digit (table lookup 130) on, the last addition, the end.  Local
value 0 is the common denominator. -/
def mulActs (res : List Arith.Net.Lin) (flip odd : Bool) : List Act :=
  let r := fun (i : Nat) => globE (res.getD i default)
  let double := Act.try ([(17, 0), (25, 0), (20, 0), (20, 2)].map fun d =>
    { rule := d.1, max := d.2, vars := [none, none, none, none, some (.var 0)] })
  [sums, .use { rule := 24, pts := [some [(1, 130)]] }, .use { rule := 18, pts := [some [(1, 130)]] }] ++
  (List.replicate 17 [double, double, double, double, .each { rule := 21, max := 0 } Id.jacN 48]).flatten ++
  (if odd then [.use { rule := 19 }] else [.use { rule := 8, pts := [some [(1, 0)]] }, .each { rule := 26 } Id.jacN 1]) ++
  [.use { rule := 16 }] ++ (if flip then [.use { rule := 8 }] else []) ++
  [.use { rule := 9, glob := true, vars := [none, none, none, some (r 0), some (.smul 2 (r 1)), some (r 2)] },
    .use { rule := 7 }]

def mulJob (code : Code) (flip odd : Bool) : Job :=
  { nIn := 3
    init := { rep := Id.aff, pt := [(1, 0)], args := [.var 1, .var 2] } :: code.init
    last := mulActs code.res flip odd
    rep := Id.jac }

def mulCfg (code : Code) : Cfg :=
  code.cfg params521 mulRules [Id.jac, Id.jacN, Id.jacL, Id.aff, Id.plane, Id.planeEta] ((List.range 8).map tableOf')

/-- Arguments: `K`, then for each lane the coordinates of the eight entries.  Results: the 130 points. -/
def picks : Gather where
  nArg := 129
  pre := [{ rep := 61, args := [.var 0] }]
  tabs := (List.range 8).map fun j => ⟨tableOf' j, (List.range 8).map fun r => .var (1 + 16 * j + 2 * r),
    some ((List.range 8).map fun r => .var (2 + 16 * j + 2 * r))⟩
  picks := (List.range 130).map fun i =>
    ⟨min (i / 16) 7, if i = 129 then .one else .bit (4 * i + 3), (List.range 3).map fun u => .bit (4 * i + u)⟩
  outs := (List.range 260).map fun i => [(1, i)]

def up : Sel → Sel
  | .bit i => .bit (i + 1)
  | .nbit i => .nbit (i + 1)
  | s => s

/-- The same with the bits read from `K`, as the method does. -/
def picksK : Gather := { picks with picks := picks.picks.map fun p => ⟨p.tab, up p.top, p.low.map up⟩ }

theorem picksK_result (K : Nat) (env : List P521.F) : picksK.result K env = picks.result (K / 2) env := by
  have e : ∀ s, (up s).eval K = s.eval (K / 2) := fun s => by cases s <;> simp [up, Sel.eval, Nat.testBit_div_two]
  have i : ∀ b l, index K b (List.map up l) = index (K / 2) b l := fun b l => by
    induction l with
    | nil => rfl
    | cons s l ih => simp only [List.map_cons, index, e, ih]
  simp only [Gather.result, picksK, List.flatMap_map, Gather.coords, Gather.tab, e, i]
  rfl

def short (k : Nat) : Nat := (makeShort 520 P521.n k).1

/-- From `k`: `K`, whether `K` is even, and `4` or `-4`. -/
def recoded (k : Nat) : List P521.F :=
  [short k, (1 - short k % 2 : Nat), if k < 2 ^ 520 then 4 else -4]

def recodeSpec (flip odd : Bool) : Spec where
  nArg := 1
  nOut := 3
  pre := [{ rep := 60, args := [.var 0] }]
  post := [{ rep := 61, args := [.var 1] }, { rep := 0, args := [.var 2, .const (if odd then 0 else 1)] },
    { rep := 0, args := [.var 3, .const (if flip then -4 else 4)] }]

def choose (odd : Bool) : Fixed :=
  ⟨3, [{ rep := 0, args := [.var 0, .const (if odd then 0 else 1)] }], [.var (if odd then 1 else 2)]⟩

def Stages.code (S : Stages) (flip odd : Bool) : Code :=
  { steps := S.steps, res := S.res, progs := S.progs, init := [{ rep := 60, args := [.var 0] }]
    extra := [.real S.select picks.spec, .real S.pick (choose odd).spec, .real S.recode (recodeSpec flip odd)] }

/-- The check of one case. -/
def mulCase (S : Stages) (flip odd : Bool) : Bool :=
  (mulJob (S.code flip odd) flip odd).passes (mulCfg (S.code flip odd)) (mulScript S (S.code flip odd)) S.steps S.res
    (if odd then 0 else 1) (2 ^ 519 - 1) [⟨if odd then 0 else 1, 2 ^ 519 - 1, 519⟩]
    (sgn flip * 2) (sgn flip * odd.toNat) []

def mulCheck (S : Stages) : Bool := mulCase S false false && mulCase S false true && mulCase S true false && mulCase S true true

/-- What the stages do. -/
structure Stages.Meet (S : Stages) (R : Nat → List P521.F → List P521.F → Prop) : Prop where
  progs : ∀ e ∈ S.progs, ∀ a b, R e.1 a b → e.2.eval a = b
  recode : ∀ a b, R S.recode a b → b = recoded (a.headD 0).val
  select : ∀ a b, a.length = 129 → R S.select a b → ∀ f, b = picksK.result (a.headD 0).val (a ++ [f])
  pick : ∀ a b, R S.pick a b → b = [a.tail.getD (((a.headD 0).val >>> 0) % 2 ^ 1) 0]

/-- The element stands for the number `k`. -/
def E.number (id k : Nat) : Entry P521 := { id := id, pred := fun _ _ a => (a.headD 0).val = k }

def mulEntries (k : Nat) : List (Entry P521) :=
  [E.aff P521, E.jacL P521, E.plane P521, E.planeEta P521, E.jacX P521, E.number 60 k, E.number 61 (short k)]

theorem Stages.Meet.sound {S : Stages} {R} (h : S.Meet R) (P : P521.Point) {k : Nat} (hk : k < P521.n) :
    (S.code (makeShort 520 P521.n k).2 ((makeShort 520 P521.n k).1.testBit 0)).Sound
      (interp (commonEntries P521 P ++ mulEntries k)) (short k / 2) R := by
  refine ⟨h.progs, List.forall_iff_forall_mem.1 ⟨?_, ?_, ?_⟩⟩
  · refine Gather.sound P521 _ _ picks (by decide +kernel) fun a f b Q ha hab hp => ?_
    have hl : a.length = 129 := ha
    obtain ⟨u, a, rfl, -⟩ := cons_of_len ha
    have e : u.val = short k := hp _ (List.mem_singleton_self _)
    rw [← e, ← picksK_result]; exact h.select _ _ hl hab f
  · refine Fixed.sound P521 _ _ _ (by cases (makeShort 520 P521.n k).1.testBit 0 <;> rfl) fun a b Q ha hab hp => ?_
    change a.length = 3 at ha
    obtain ⟨u, s, t, rfl⟩ := List.length_eq_three.1 ha
    have e : u = _ := hp _ (List.mem_singleton_self _)
    rw [h.pick _ _ hab, List.headD_cons, e]
    cases (makeShort 520 P521.n k).1.testBit 0
    · simp [choose, Expr.eval, ZMod.val_one]
    · simp [choose, Expr.eval]
  · intro a g b Q y ha hg _ _ _ hab hp _
    obtain rfl := List.length_eq_zero_iff.1 hg
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 ha
    have e : u.val = k := hp _ (List.mem_singleton_self _)
    have hK := (makeShort_spec (t := 520) (n := P521.n) (by decide +kernel) hk).1
    have hb := h.recode _ _ hab
    rw [recoded] at hb
    generalize hz : (if ([u].headD 0).val < 2 ^ 520 then 4 else -4 : P521.F) = z at hb
    subst hb
    refine ⟨[], rfl, List.forall_iff_forall_mem.1 ⟨?_, ?_, ?_⟩⟩
    · show ((short u.val : ℕ) : P521.F).val = short k
      have : 2 ^ 520 < P521.p := by decide +kernel
      rw [e]; exact ZMod.val_natCast_of_lt (by unfold short; omega)
    · show ((1 - short u.val % 2 : ℕ) : P521.F) = ((_ : ℤ) : P521.F)
      rw [e, Nat.testBit_zero, short]
      rcases Nat.mod_two_eq_zero_or_one (makeShort 520 P521.n k).1 with h | h <;> simp [h]
    · show z = ((_ : ℤ) : P521.F)
      rw [← hz, List.headD_cons, e]; unfold makeShort; generalize 2 ^ 520 = T; split <;> simp

/-- STATUS: P-521 on eight AVX-512 lanes, variable base: if the stages meet their relations and the steps pass `mulCheck`, then for
`1 ≤ k < n` and a finite point `P` the results are Jacobian coordinates of `k P` with `Z ≠ 0`. -/
theorem mul_sound {S : Stages} (h : mulCheck S = true) {R} (hS : S.Meet R) {a b : List P521.F} (ha : a.length = 3)
    (hab : Arith.Net.Rel R S.steps S.res a b) (h0 : 0 < (a.getD 0 0).val) (hk : (a.getD 0 0).val < P521.n)
    {P : P521.Point} (hP : IsAff P (a.getD 1 0) (a.getD 2 0)) : uncurry 3 (Rep.jac ((a.getD 0 0).val • P)) b := by
  obtain ⟨v, hv, hs, rfl⟩ := hab
  rw [ha] at hv
  subst hv
  set k := (v 0).val with hk0
  change 0 < k at h0
  change k < P521.n at hk
  change IsAff P (v 1) (v 2) at hP
  have hc := hS.sound P hk
  simp only [mulCheck, Bool.and_eq_true] at h
  obtain ⟨hK, hK0, hd⟩ := makeShort_spec (t := 520) (n := P521.n) (by decide +kernel) hk
  have hx : short k = (makeShort 520 P521.n k).1 := rfl
  generalize makeShort 520 P521.n k = Kf at *
  obtain ⟨K, flip⟩ := Kf
  simp only at hK hK0 hd hc hx
  rw [hx] at hc
  have h : mulCase S flip (K.testBit 0) = true := by cases flip <;> cases K.testBit 0 <;> simp [h]
  have hb : K = 2 * (K / 2) + (K.testBit 0).toNat := by
    rw [Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one K with h | h <;> simp [h] <;> omega
  have := Job.passes_sound (x := K / 2) h (laws _ rfl rfl rfl)
    (hc.cfg (own := mulRules) (List.forall_iff_forall_mem.1
      ⟨Specs.plane_entry_with_scale.sound _ _ _, Specs.plane_dbl_with_scale.sound _ _ _,
        Specs.planeEta_plane.sound _ _ _, Specs.plane_odd_multiples_15.sound _ _ _, Specs.jac_nz.sound _ _ _,
        Specs.jacN_nz.sound _ _ _, Specs.window_double_frame.sound _ _ _, Specs.jacN_jacL.sound _ _ _, Specs.jacL_jacN.sound _ _ _,
        Specs.ladder_double_4m4s.sound _ _ _, Specs.window_add_frame.sound _ _ _, values_sound, values_sound,
        values_sound, Specs.window_double_even_frame.sound _ _ _, Specs.window_add_last_frame.sound _ _ _⟩) _ _)
    hs (P521.addOrderOf_eq hP.ne_zero) hP.ne_zero
    (List.forall_iff_forall_mem.1 ⟨⟨_, _, (show IsAff (Sched.Lin.eval [P] [(1, 0)]) (v 1) (v 2) by simpa [Sched.Lin.eval] using hP), rfl, rfl⟩, rfl⟩)
    (by revert hb; cases K.testBit 0 <;> simp <;> omega) (by omega) List.not_mem_nil
  have e : (sgn flip * 2 * ((K / 2 : ℕ) : ℤ) + sgn flip * ((K.testBit 0).toNat : ℕ)) • P = k • P := by
    rw [← natCast_zsmul, Curve.zsmul_eq_zsmul_iff hP.ne_zero]
    refine (Int.modEq_iff_dvd.2 ?_).symm
    convert hd using 2
    conv_rhs => rw [hb]
    push_cast; ring
  rwa [e] at this

end NistP.Models.P521Avx512f
