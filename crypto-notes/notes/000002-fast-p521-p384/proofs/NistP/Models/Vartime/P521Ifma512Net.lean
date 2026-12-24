import NistP.Models.Vartime.P521Ifma512
import NistP.Models.P521Ifma512.MulModel
import NistP.Models.Vartime.P521Witnesses
import NistP.Models.Link.Kernel
/-!
# P-521, IFMA on 512-bit registers: a model of `[a]G + [b]P` as a function

The steps of the model of `[k]P`, up to the last addition, on `k = b / 256`; then XYZZ coordinates and eight steps `2 H + A`.
The comb is a parameter; the hypothesis about it allows
lanes whose denominator is zero.
-/
set_option maxRecDepth 100000

namespace NistP.Models.Vartime.P521Ifma512.Model
open NistP.Link NistP.Arith.Net NistP.Models.P521Ifma512

def ids : Ids := ⟨16, 17, 18⟩

/-- The inputs `k, x, y` of `[k]P` are elements 4, 2, 3. -/
def moved (l : Lin) : Lin := { l with terms := l.terms.map fun e => (if e.1 = 0 then 4 else if e.1 < 3 then e.1 + 1 else e.1 + 2, e.2) }

def net : List FStep × List Lin :=
  let s := NistP.Models.P521Ifma512.Model.mul.steps.map fun f => { f with base := f.base + 2, args := f.args.map moved }
  let f := s.getLastD default
  let a := fun i => f.args.getD i default
  let v := fun i => Lin.var (f.base + i)
  let join := fun (j : Nat) => FStep.mk 18 ((if j = 0 then [v 6, v 7, v 4, v 5] else (List.range 4).map fun i => v (36 + 4 * j + i)) ++
    (List.range 4).map fun i => v (8 + 4 * (7 - j) + i)) (f.base + 40 + 4 * j) 4
  (⟨16, [.var 1], 4, 1⟩ :: s.dropLast ++
    [⟨4, [a 3, a 3, a 2, a 2], f.base, 2⟩, ⟨4, [v 1, v 1, v 1, v 1], f.base + 2, 2⟩, ⟨4, [v 2, v 3, ⟨[], 1⟩, v 1], f.base + 4, 2⟩,
      ⟨4, [⟨[], 12⟩, ⟨[], 12⟩, a 0, a 1], f.base + 6, 2⟩, ⟨17, [.var 0], f.base + 8, 32⟩] ++ (List.range 8).map join ++
    [⟨4, (List.range 4).map fun i => v (68 + i), f.base + 72, 2⟩], [v 72, v 73, v 70])

def mul2 : Code :=
  { steps := net.1, res := net.2, extra := [], progs := (18, Formulas.dadd_parabola_xyzz_18m3s.prog) :: NistP.Models.P521Ifma512.Model.progs }

/-- The inverse of 256 modulo `n`. -/
def inv256 : Nat := invMod 256 params521.n

variable (comb : Nat → Nat → P521.F)

def stage (id : Nat) (a : List P521.F) : List P521.F :=
  if id = 16 then [(((a.headD 0).val * inv256 % params521.n : ℕ) : P521.F)]
  else if id = 17 then (List.range 32).map (comb (a.headD 0).val)
  else if id = 18 then Formulas.dadd_parabola_xyzz_18m3s.prog.eval a else NistP.Models.P521Ifma512.Model.stage id a

def width (id : Nat) : Nat :=
  if id = 16 then 1 else if id = 17 then 32 else if id = 18 then 4 else NistP.Models.P521Ifma512.Model.width id

/-- `X, Y, Z` from `a, b, x, y`. -/
def coreMul2 (a b x y : P521.F) : List P521.F := evalNet (stage comb) mul2.steps mul2.res [a, b, x, y]

theorem stage_width (id : Nat) (a : List P521.F) : (stage comb id a).length = width id := by
  unfold stage width
  split_ifs
  · rfl
  · simp
  · exact List.length_map _
  · exact NistP.Models.P521Ifma512.Model.stage_width id a

theorem stages (hc : ∀ u < P521.n, Lanes (u • P521.G) ((List.range 32).map (comb u))) :
    Mul2Stages ids mul2 fun id a b => stage comb id a = b where
  progs := List.forall_iff_forall_mem.1 ⟨fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h,
    fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h,
    fun _ _ _ h => h, fun _ _ _ h => h⟩
  odd _ _ h := h.symm
  digits _ _ h := h.symm
  pick16 _ _ h := h.symm
  pick2 _ _ h := h.symm
  div u k _ h := by
    obtain rfl : ((u.val * inv256 % params521.n : ℕ) : P521.F) = k := (List.cons.inj h).1
    have l : u.val * inv256 % params521.n < params521.n := Nat.mod_lt _ (by decide +kernel)
    have e : 256 * inv256 ≡ 1 [MOD params521.n] := by decide +kernel
    rw [ZMod.val_natCast_of_lt (l.trans (by decide +kernel))]
    refine ⟨l, ((Nat.mod_modEq _ _).mul_left 256).trans ?_⟩
    have := e.mul_left u.val
    rwa [Nat.mul_left_comm, Nat.mul_one] at this
  comb u _ hu h := h ▸ hc u.val hu

for_replay mul2_sound

theorem mul2_ok : (mul2Check.replay ids mul2 && netOk width mul2.steps 4) = true := by link_replay

/-- STATUS: P-521, eight IFMA lanes, variable time: if the lanes of the comb are right, the function `coreMul2` gives `Z = 0` or Jacobian
coordinates of `a G + b P`, for `a, b < n` and a finite point `P`. -/
theorem coreMul2_correct (hc : ∀ u < P521.n, Lanes (u • P521.G) ((List.range 32).map (comb u))) {a b x y : P521.F}
    (ha : a.val < P521.n) (hb : b.val < P521.n) {P : P521.Point} (hP : IsAff P x y)
    (hz : (coreMul2 comb a b x y).getD 2 0 ≠ 0) :
    Rep.jac (a.val • P521.G + b.val • P) ((coreMul2 comb a b x y).getD 0 0) ((coreMul2 comb a b x y).getD 1 0)
      ((coreMul2 comb a b x y).getD 2 0) :=
  have h := Bool.and_eq_true_iff.1 mul2_ok
  mul2_sound.replay h.1 rfl (stages comb hc) (a := [a, b, x, y]) rfl (rel_evalNet (stage_width comb) h.2) ha hb hP hz

open Witnesses in
/-- On one input, with affine points in the lanes, the result has `Z ≠ 0` and is the point that affine arithmetic gives (native
evaluation).  These lanes stand in for the comb on this input only; they are not shown to meet the hypothesis above. -/
theorem witness :
    (let lanes := fun (u i : ℕ) =>
      let e := multiple (if i < 4 then u - 254 * a else a)
      [e.1, e.2, 1, 1].getD (i % 4) 0
    let u : ℕ := 7 ^ 180
    let w : ℕ := 11 ^ 150
    let r := coreMul2 lanes u w (multiple b).1 (multiple b).2
    gives (u + w * b) (r.getD 0 0) (r.getD 1 0) (r.getD 2 0)) = true := by
  native_decide

end NistP.Models.Vartime.P521Ifma512.Model
