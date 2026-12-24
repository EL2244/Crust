import NistP.Models.P521Avx2.Mul
import NistP.Models.P521Avx2.BaseStages
import NistP.Models.P521Avx2.Ladder
import NistP.Models.Link.Run
/-!
# P-521 on four AVX2 lanes: `[k]P` as a function on field elements

The four-lane programs are those of the catalogue.
-/
namespace NistP.Models.P521Avx2
open NistP.Link NistP.Sched

namespace Model
open NistP.Arith.Net

local infixr:75 " ⬝ " => fun (c : Int) (a : Arith.Net.Lin) => c * a

def vars (s : Nat) : List Expr := (List.range' s 16).map .var

def scalarPre : List Pat := [scalarFact]

/-- Arguments: the scalar and the tables `x`, `x'`, `y`, `-y'`.  Results: `x' - x` and `y - y'` of the 52 windows. -/
def differences : Gather where
  nArg := 65
  mark := 1
  pre := scalarPre
  tabs := [⟨lowTable, vars 1, some (vars 33)⟩, ⟨highTable, vars 17, some ((vars 49).map .neg)⟩]
  picks := (List.range 52).flatMap fun w => [low w, high w]
  outs := (List.range 52).map (fun w => [(1, 4 * w + 2), (-1, 4 * w)]) ++
    (List.range 52).map fun w => [(1, 4 * w + 1), (-1, 4 * w + 3)]

/-- Arguments: the scalar and the tables `x`, `x'`, `y` over the new denominator.  Results: `-(x + x')`, `x`, `-y`. -/
def sums : Gather where
  nArg := 49
  mark := 2
  pre := scalarPre
  tabs := [⟨lowTable, vars 1, some (vars 33)⟩, ⟨highTable, vars 17, none⟩]
  picks := differences.picks
  outs := (List.range 52).flatMap fun w => [[(-1, 4 * w), (-1, 4 * w + 2)], [(1, 4 * w)], [(-1, 4 * w + 1)]]

/-- Arguments: the scalar, the sum and the sum less `P`. -/
def choose (flip even : Bool) : Fixed :=
  let o := if even then 4 else 1
  { nArg := 7, pre := scalarPre, outs := [.var o, if flip then .neg (.var (o + 1)) else .var (o + 1), .var (o + 2)] }

def ladder (s : State) (r : Sum) : List (Arith.Net.Lin × Arith.Net.Lin) → NetM Sum
  | [] => pure r
  | e :: l => do
    let r ← add (← double 10 s) e.1 e.2
    if l.isEmpty then pure r else ladder (← afterAdd r) r l

def mulNet : List FStep × List Arith.Net.Lin := NetM.build 3 fun a => do
  let k := a.getD 0 default
  let t ← app 1 (a.drop 1) 67
  let part := fun (i : Nat) => (t.drop (16 * i)).take 16
  let d ← app 2 (k :: part 0 ++ part 2 ++ part 1 ++ (part 3).map (- ·)) 104
  let o ← app 3 (d ++ [t.getD 0 default, t.getD 16 default]) 57
  let xs ← (part 0 ++ part 2).mapM (mul · (o.getD 53 default))
  let ys ← (part 1).mapM (mul · (o.getD 54 default))
  let s ← app 4 (k :: xs ++ ys) 156
  let e ← (List.range 52).mapM fun w => do
    let u := o.getD w default
    let x := (← sq u) + s.getD (3 * w) default
    pure (x, 2 ⬝ ((← mul (x - s.getD (3 * w + 1) default) u) + s.getD (3 * w + 2) default))
  let F ← mul (← mul (2 ⬝ t.getD 64 default) (t.getD 66 default)) (← mul (o.getD 52 default) (t.getD 65 default))
  let e₀ := e.headD default
  let r ← ladder (← start e₀.1 (half e₀.2) F) ⟨k, k, k, k, k, k⟩ e.tail
  let r' ← add (r.x, r.y, half r.z) (xs.headD default) ((-2) ⬝ ys.headD default)
  let c ← app 5 [k, r.x, r.y, r.z, r'.x, r'.y, r'.z] 3
  pure (c.take 2 ++ [← mul (c.getD 2 default) F])

def mulCode (N : List FStep × List Arith.Net.Lin) (flip even : Bool) : Code where
  steps := N.1
  res := N.2
  progs := [(0, product), (1, Formulas.odd_multiples_two_tables_four_lanes.prog),
    (3, Formulas.slopes_52_sums_four_lanes.prog)]
  init := scalarPre
  extra := [.real 2 differences.spec, .real 4 sums.spec, .real 5 (choose flip even).spec]

/-- The case that the scalar falls into. -/
def flipOf (k : Nat) : Bool := (makeShort 520 P521.n k).2
def evenOf (k : Nat) : Bool := (makeShort 520 P521.n k).1 % 2 == 0

def mulStage : Nat → List P521.F → List P521.F
  | 0, a => product.eval a
  | 1, a => Formulas.odd_multiples_two_tables_four_lanes.prog.eval a
  | 2, a => differences.result (signs (a.getD 0 0).val) a
  | 3, a => Formulas.slopes_52_sums_four_lanes.prog.eval a
  | 4, a => sums.result (signs (a.getD 0 0).val) a
  | _, a => (choose (flipOf (a.getD 0 0).val) (evenOf (a.getD 0 0).val)).outs.map (Expr.eval a)

def mulLen (id : Nat) : Nat := [1, 67, 104, 57, 156].getD id 3

/-- `X, Y, Z` for the scalar `k` and the point `(x, y)`. -/
def mulRun (k : Nat) (x y : P521.F) : List P521.F := evalNet mulStage mulNet.1 mulNet.2 [(k : P521.F), x, y]

def mulOk : Bool :=
  netOk mulLen mulNet.1 3 && [false, true].all fun f => [false, true].all fun e => mulCheck (mulCode mulNet f e) f e

theorem scalar_eq {I : Interp P521.Point P521.F} {k x : Nat} {P} {a c : List P521.F} (hk : k < P521.n) (ha : 0 < a.length)
    (h : ∀ p ∈ scalarPre, p.Holds I x P (a ++ c)) (h0 : Has I (scalar k) := by rfl) : (a.getD 0 0).val = k := by
  have := h0.elim (h _ (List.mem_singleton_self _)) rfl rfl
  obtain ⟨s, a, rfl⟩ := List.exists_cons_of_length_pos ha
  obtain rfl : s = k := by simpa [scalar, scalarFact, Expr.eval] using this
  exact ZMod.val_natCast_of_lt (hk.trans P521.n_lt_p)

theorem mulRun_sound (h : mulOk = true) {k : Nat} (h0 : 1 ≤ k) (hk : k < P521.n) {P : P521.Point} {x y : P521.F}
    (hP : IsAff P x y) : ∃ X Y Z, mulRun k x y = [X, Y, Z] ∧ Rep.jac (k • P) X Y Z := by
  simp only [mulOk, Bool.and_eq_true, List.all_eq_true] at h
  rw [mulRun]
  generalize mulNet = N at h ⊢
  have hc := h.2 (flipOf k) (by cases flipOf k <;> simp) (evenOf k) (by cases evenOf k <;> simp)
  obtain ⟨v, hv0, hv, e⟩ := rel_evalNet (fn := mulStage) (len := mulLen) (res := N.2) (a := [(k : P521.F), x, y])
    (fun id a => by
      match id with
      | 0 | 1 | 3 => exact List.length_map _
      | 2 | 4 => exact List.length_map _
      | _ + 5 => exact List.length_map _) h.1
  rw [e]
  obtain ⟨e0, e1, e2⟩ : (k : P521.F) = v 0 ∧ x = v 1 ∧ y = v 2 := by simpa [List.range_succ] using hv0
  refine three_of_uncurry <| mulAccepts_sound (mulCode N (flipOf k) (evenOf k)) h0 hk hc (more := [scalar k]) ⟨fun e he a b h => ?_, ?_⟩ hv
    (e1 ▸ e2 ▸ hP) fun f hf => ?_
  · simp only [mulCode, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact h
  · refine List.forall_iff_forall_mem.1 ⟨Gather.sound P521 _ _ differences (by decide +kernel) fun a f b Q ha h pre => ?_,
      Gather.sound P521 _ _ sums (by decide +kernel) fun a f b Q ha h pre => ?_,
      Fixed.sound P521 _ _ (choose _ _) (by cases flipOf k <;> cases evenOf k <;> rfl) fun a b Q ha h pre => ?_⟩
    · rw [Gather.result_append (by decide +kernel) (by decide +kernel) _ ha, ← h, mulStage,
        scalar_eq hk (ha ▸ by decide) pre]
    · rw [Gather.result_append (by decide +kernel) (by decide +kernel) _ ha, ← h, mulStage,
        scalar_eq hk (ha ▸ by decide) pre]
    · have : (a.getD 0 0).val = k := scalar_eq (c := []) hk (by rw [ha]; exact Nat.succ_pos 6) (by rw [List.append_nil]; exact pre)
      rw [← h]
      show List.map _ (choose (flipOf (a.getD 0 0).val) (evenOf (a.getD 0 0).val)).outs = _
      rw [this]
  · obtain rfl := List.mem_singleton.1 hf
    show [v 0] = [(k : P521.F)]
    rw [e0]

end Model
end NistP.Models.P521Avx2
