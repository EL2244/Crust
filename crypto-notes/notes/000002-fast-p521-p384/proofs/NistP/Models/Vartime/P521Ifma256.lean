import NistP.Models.Vartime.P521Ifma512Half
import NistP.Models.Link.Stage
import NistP.Models.Specs.DblUvfFrame
import NistP.Models.Specs.MaddUvfFrame
import NistP.Models.Specs.JacNJacUVF
/-!
# P-521, IFMA on 256-bit registers: `±[u]A ± [w]B + Q` for public odd `u, w < 2 ^ 265`

The bits that are read are those of `u + 2 ^ 265 + 2 ^ 300 (w + 2 ^ 265)`; a sign complements them.  The signs are bits 0 and 1 of a word.
Stages: 0 gives the indices and masks, 3 doubles, 4 adds, 5 starts a chain; 1 and 2 are products.
`Q` is given: the comb that makes it, refused inputs and the mask `good` are outside the statement.
`P521Ifma256Net` has examples with `Z ≠ 0`.
-/
set_option exponentiation.threshold 400

namespace NistP.Models.Vartime.P521Ifma256
open NistP.Link NistP.Sched NistP.Arith.Net NistP.Models.P521Ifma512
open NistP.Models.Vartime.P521Ifma512 hiding teethAt topAt lookAt wordVal rowActs

variable {C : Curve} {I : Interp C.Point C.F} {x : Nat}

/-- The operands of a mixed addition differ in the x-coordinate. -/
def apartMixed : Link.Spec where
  nArg := 6
  nPt := 2
  pre := Specs.madd_uvf_frame.spec.pre ++ [{ rep := 1, args := [.sub (.mul (.var 3) (.sq (.var 2))) (.var 0)] }]
  post := apartPost

theorem apartMixed_sound (hj : Has I (E.jacN C) := by rfl) (hn : Has I (E.nz C) := by rfl)
    (hp : Has I (E.pnz C) := by rfl) : Lemma I x apartMixed := by
  refine .of rfl rfl rfl fun a P y _ hP hpre => ?_
  obtain ⟨Q, S, rfl⟩ := List.length_eq_two.1 hP
  obtain ⟨p1, p2, p3⟩ := List.forall_iff_forall_mem.2 hpre
  obtain ⟨u, w, q, -, e, -⟩ := hj.elim (Q' := Q) p1 (by simp [Sched.Lin.eval]) rfl
  obtain ⟨u', w', s, -, e', -⟩ := hj.elim (Q' := S) p2 (by simp [Sched.Lin.eval]) rfl
  have h : Expr.eval a (.var 3) * (Expr.eval a (.var 2) * Expr.eval a (.var 2)) - Expr.eval a (.var 0) ≠ 0 :=
    hn.elim p3 rfl rfl
  simp only [Expr.eval] at e e' h
  refine apartPost_holds hp (apart_of_x q s ?_)
  rintro rfl
  exact h (by rw [e, e']; ring)

/-- A negation under a complemented mask. -/
def turned : Link.Spec where
  nArg := 2
  nBit := 2
  pre := [{ rep := 5, bits := [.bit 0, .bit 1, .one], args := [.var 0, .var 1] }]
  post := [{ rep := 5, bits := two, args := [.var 0, .neg (.var 1)] }]

theorem turned_sound (hc : Has I (E.csign C) := by rfl) : Lemma I x turned := by
  refine .of rfl rfl rfl fun a P y _ _ hpre f hf => ?_
  obtain rfl := List.mem_singleton.1 hf
  have q : Expr.eval a (.var 0) = if parity [y.testBit 0, y.testBit 1, true] then Expr.eval a (.var 1)
    else -Expr.eval a (.var 1) := hc.elim (hpre _ (List.mem_singleton_self _)) rfl rfl
  refine hc.intro rfl rfl ?_
  show Expr.eval a (.var 0) = if parity [y.testBit 0, y.testBit 1] then -Expr.eval a (.var 1) else - -Expr.eval a (.var 1)
  rw [q]; cases y.testBit 0 <;> cases y.testBit 1 <;> simp [parity]

/-- Whether the first and the second number are negative. -/
abbrev Signs := Bool × Bool

def neg (s : Signs) (r : Nat) : Bool := if r = 0 then s.1 else s.2

def teethAt (s : Signs) (r i : Nat) : List Sel := (five (300 * r + 1 + 5 * i)).map (if neg s r then selNot else id)

def topAt (s : Signs) (r i : Nat) : Sel := (teethAt s r i).headD .one

def lookAt (s : Signs) (r i : Nat) : Look := ⟨odd16, [(1, r)], topAt s r i, (teethAt s r i).tail⟩

/-- Words `56 t + i`: the places of the digits of `w` and of `u`; masks for "the two digits have the same sign" and for "the sum is not negated". -/
def wordPat (s : Signs) (j v : Nat) : Pat :=
  if j < 112 then { rep := 21, bits := teethAt s (1 - j / 56) (j % 56), args := [.var v] }
  else { rep := 8, args := [.var v, .const ones]
         bits := if j < 168 then [topAt s 1 (j % 56), topAt s 0 (j % 56), .one]
           else [topAt s 1 (j % 56), selOf (j % 56 != 52)] }

def wordVal (s : Signs) (x j : Nat) : Nat :=
  let b := (wordPat s j 0).bits.map (Sel.eval x)
  if j < 112 then perm.getD (place (b.headD false) b.tail) 0 else if parity b then ones else 0

def words (s : Signs) : Link.Spec where
  nArg := 3
  nOut := 224
  abs := true
  pre := [{ rep := 27, args := [.var 0] }, { rep := 29, args := [.var 1] }, { rep := 30, args := [.var 2] }]
  post := (List.range 224).map fun j => wordPat s j (3 + j)

theorem words_sound {s : Signs} {u w n : Nat} {R : List C.F → List C.F → Prop}
    (hR : ∀ b, R [(u : C.F), (w : C.F), (n : C.F)] b → b = (List.range 224).map fun j => (wordVal s x j : C.F))
    (hu : Has I (E.number C 27 u) := by rfl) (hw : Has I (E.number C 29 w) := by rfl)
    (hn : Has I (E.number C 30 n) := by rfl)
    (hi : Has I (E.idx C 21 perm) := by rfl) (hm : Has I (E.mask C) := by rfl) : (words s).Sound I x R := by
  intro a g b P y ha hg hb _ hy hab hpre _
  obtain rfl := hy rfl
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain ⟨a₀, a₁, a₂, rfl⟩ := List.length_eq_three.1 ha
  obtain ⟨p0, p1, p2⟩ := List.forall_iff_forall_mem.2 hpre
  obtain rfl : a₀ = u := hu.elim p0 rfl rfl
  obtain rfl : a₁ = w := hw.elim p1 rfl rfl
  obtain rfl : a₂ = n := hn.elim p2 rfl rfl
  refine ⟨[], rfl, fun f hf => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hf
  have e : Expr.eval (([(u : C.F), (w : C.F), (n : C.F)] ++ [] ++ b ++ [] : List C.F)) (.var (3 + j)) = (wordVal s y j : C.F) := by
    rw [eval_var, hR b hab, Nat.add_comm]; simp [List.getD_eq_getElem?_getD, List.mem_range.1 hj]
  unfold wordVal wordPat at e
  unfold wordPat
  by_cases c : j < 112
  · simp only [c, ite_true] at e ⊢; exact hi.intro rfl rfl e
  · simp only [c, ite_false] at e ⊢
    refine hm.intro rfl rfl ?_
    change Expr.eval _ _ = if parity _ then ((ones : ℤ) : C.F) else 0
    rw [e]; simp

/-- The number that no stage has. -/
@[irreducible] def free : Nat := 6

/-- Rules 51 to 64, after those of `[k]P` on 512-bit registers. -/
def rules (s : Signs) : List Rule :=
  lem (names 0 0) :: lem (names 0 0) :: (mulRules false).drop 2 ++
  [.real 0 (words s), .real free assume, lem apartSigned, lem apartMixed, .real pick2 (pickMask ones 3),   -- 51 .. 55
    lem (selSign 3), lem turned, lem (signRatio 26), lem (dropSign Id.jacN false), lem (dropSign Id.jacN true),  -- 56 .. 60
    Specs.jacN_jacUVF.rule, Specs.dbl_uvf_frame.rule, Specs.madd_uvf_frame.rule, product]                    -- 61 .. 64

def rowActs (s : Signs) (picks : List Nat) : List Act :=
  let on := fun (o r : Nat) => ({ rule := r, glob := true, vars := [some (.var o)] } : Use)
  let bits := fun (r : Nat) (b : List Sel) => ({ rule := r, bits := b.map some } : Use)
  [.auto { over := Id.jacN, diff := 0, lift := 1, plus := 2, minus := 3, addSym := 4, subSym := 5,
           slopePlus := [22, 23], slopeMinus := [24, 25], ghosts := 2, every := true, near := false },
    .all { rule := 26 } Id.jacN 256, .use { rule := 27, pts := [some [(1, 0)]] },
    .use { rule := 28, pts := [some [(1, 1)]] }] ++
  picks.map (fun o => .try ([29, 30, 31, 32].map (on o) ++ [{ rule := 50 }])) ++
  picks.map (fun o => .try ([36, 37, 38].map (on o) ++ [{ rule := 50 }])) ++
  (List.range 53).flatMap (fun i =>
    [.use (bits 33 (teethAt s 0 i)), .each (bits 35 [topAt s 1 i, topAt s 0 i]) 5 1000, .use (bits 34 (teethAt s 1 i)),
      .use (bits 58 [topAt s 1 i, topAt s 0 i])]) ++
  .auto { over := twId Id.jacN, diff := 53, lift := 50, plus := 50, minus := 50, addSym := 50, subSym := 50,
          slopePlus := [40], slopeMinus := [41], ghosts := 2, every := true, near := false, rounds := 1 } ::
  (List.range 53).map (fun i => .use (bits (if i = 52 then 60 else 59) [topAt s 1 i])) ++
  [.auto { over := Id.jacN, diff := 50, lift := 1, plus := 50, minus := 50, addSym := 50, subSym := 50,
           slopePlus := [50], near := false, rounds := 1 }]

def script (s : Signs) (code : Code) : Script := fun i f =>
  let n := code.steps.length
  let scale := fun (a b : Nat) => Act.each
    { rule := 44, like := some (.var a), vars := [none, none, none] ++ at' [a, b] } Id.jacN 6
  if i < n then
    if f.id = 0 then [[.use { rule := 51 }]] else if f.id = pick16 then [[.use { rule := 14 }]]
    else if f.id = pick2 then [[16, 17], [55, 56, 57]].map (·.map fun r => .use { rule := r })
    else if f.id = 4 then   -- the new denominator is a product, though it is computed by squares
      [[.inline, .use { rule := 64, max := 0, vars := [some (.var 2), some (.sub (.mul (.var 3) (.sq (.var 2))) (.var 0))] }]]
    else [[.inline]]
  else if i = n then [[.use { rule := 52 }, .spread]]
  else
    let start := Act.use { rule := 61, vars := [some (.var 3), some (.var 4), none] ++ at' [6, 7, 8] }
    match f.id with
    | 3 => [[.use { rule := 62, max := 0, vars := at' (List.range 6) }]]
    | 4 => [[scale 3 4, .use { rule := 54, vars := at' (List.range 5) }, .use { rule := 63, max := 0, vars := at' (List.range 5) }]]
    | 5 => if i - n - 1 < code.steps.findIdx (·.id = pick16) then [0, 1].map fun r =>
        [.use { rule := 9, glob := true, pts := [some [(1, r)]]
                vars := [none, none, none] ++ (f.args.take 2).map (fun l => some (P521Ifma512.linE l)) ++ at' [8] }, start]
      else [rowActs s ((code.steps.filter (·.id = pick16)).map (·.base)) ++ [scale 0 1, start]]
    | _ => []

/-- The points are `A, B, Q`, then the look-ups; the inputs are `u, w`, the coordinates of `A` and `B`, `X, Y, Z` of `Q`, and the word
of the signs. -/
def spec (s : Signs) : Link.Spec where
  nArg := 10
  nOut := 3
  nPt := 3
  abs := true
  looks := (List.range 53).map (lookAt s 0) ++ (List.range 53).map (lookAt s 1)
  pre := [{ rep := 27, args := [.var 0] }, { rep := 29, args := [.var 1] }, { rep := 30, args := [.var 9] },
    { rep := Id.jacN, pt := [(1, 0)], args := [.var 2, .smul 2 (.var 3), .const 1] },
    { rep := Id.jacN, pt := [(1, 1)], args := [.var 4, .smul 2 (.var 5), .const 1] },
    { rep := Id.jacN, pt := [(1, 2)], args := [.var 6, .smul 2 (.var 7), .var 8] }]
  forbid := [[(1, 0)], [(1, 1)]]
  post := [{ rep := Id.jac, args := vars 10 3
             pt := (1, 2) :: (List.range 53).flatMap fun i => [(32 ^ i, 3 + i), (32 ^ i, 56 + i)] }]

def steps (code : Code) : List FStep := code.steps ++ ⟨free, [code.res.getD 2 default], 0, 0⟩ :: code.steps

def cfg (s : Signs) (code : Code) : Cfg :=
  code.cfg params521 (rules s) [Id.jac, Id.jacN, twId Id.jacN, Id.jacUVF] []

def last (code : Code) : List Act :=
  let r := fun (i : Nat) => P521Ifma512.linE (code.res.getD i default)
  [.each { rule := 44, glob := true, vars := [none, none, none, some (r 0), some (.smul 2 (r 1))] } Id.jacN 1,
    .use { rule := 7, glob := true, vars := [some (r 0), some (r 1), some (r 2)] }]

def check (code : Code) (s : Signs) : Bool :=
  arities code && code.steps.all (·.id != free) && code.progs.all (·.1 != free) && code.res.length == 3 &&
    (spec s).check (cfg s code) (script s code) [] (last code) (steps code) code.res

/-! ## The theorem -/

def joined (u w : Nat) : Nat := u + 2 ^ 265 + 2 ^ 300 * (w + 2 ^ 265)

def Short (k : Nat) : Prop := k < 2 ^ 265 ∧ k % 2 = 1

def signsOf (n : Nat) : Signs := (n.testBit 0, n.testBit 1)

/-- The check for all signs. -/
def checkAll (code : Code) : Bool := [false, true].all fun a => [false, true].all fun b => check code (a, b)

structure Stages (code : Code) (R : Nat → List P521.F → List P521.F → Prop) : Prop where
  progs : ∀ e ∈ code.progs, ∀ a b, a.length = e.2.nIn → R e.1 a b → e.2.eval a = b
  pick16 : ∀ a b, R pick16 a b → BitPick 0 4 a b
  pick2 : ∀ a b, R pick2 a b → BitPick 63 1 a b
  words : ∀ u w n b, Short u.val → Short w.val → R 0 [u, w, n] b →
    b = (List.range 224).map fun j => (wordVal (signsOf n.val) (joined u.val w.val) j : P521.F)

theorem lookAt_val (s : Signs) (r i x : Nat) (P : List P521.Point) :
    (lookAt s r i).val x P = (sgn (neg s r) * (2 * ((x >>> (300 * r + 1 + 5 * i) % 32 : ℕ) : ℤ) - 31)) • P.getD r 0 := by
  rw [mul_smul, ← five_val]
  unfold lookAt topAt teethAt
  cases neg s r
  · simp [sgn]
  · generalize 300 * r + 1 + 5 * i = p
    have e : ∀ l : List Sel, index x (!x.testBit (p + 4)) (l.map selNot) = index x (x.testBit (p + 4)) l := fun l => by
      induction l with
      | nil => rfl
      | cons a l ih => simp only [List.map, index, ih, show (selNot a).eval x = !a.eval x by cases a <;> simp [selNot, Sel.eval]]; cases a.eval x <;> cases x.testBit (p + 4) <;> rfl
    change (if !x.testBit (p + 4) then _ else _) = (-1 : ℤ) • (if x.testBit (p + 4) then _ else _)
    simp only [five, ite_true, List.map_cons, List.tail_cons, List.headD_cons, selNot, Sel.eval, e]
    cases x.testBit (p + 4) <;> simp

theorem eval_rows (E : List P521.Point) : ∀ m : Nat,
    Sched.Lin.eval E ((List.range m).flatMap fun i => [((32 ^ i : ℤ), 3 + i), (32 ^ i, 56 + i)]) =
      ∑ i ∈ Finset.range m, (32 ^ i : ℤ) • (E.getD (3 + i) 0 + E.getD (56 + i) 0)
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, eval_append, eval_rows E m, Finset.sum_range_succ]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Sched.Lin.eval]
    module

theorem digit_at {u w : Nat} (hu : u < 2 ^ 265) {i : Nat} (hi : i < 53) :
    joined u w >>> (300 * 0 + 1 + 5 * i) % 32 = ((u + 2 ^ 265) / 2) >>> (5 * i) % 32 ∧
    joined u w >>> (300 * 1 + 1 + 5 * i) % 32 = ((w + 2 ^ 265) / 2) >>> (5 * i) % 32 := by
  have b : ∀ j, (joined u w).testBit j = if j < 300 then (u + 2 ^ 265).testBit j else (w + 2 ^ 265).testBit (j - 300) :=
    fun j => by rw [joined, Nat.add_comm _ (2 ^ 300 * _), Nat.testBit_two_pow_mul_add _ (by omega)]
  constructor <;> refine Nat.eq_of_testBit_eq fun j => ?_ <;>
    rw [show 32 = 2 ^ 5 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Nat.testBit_shiftRight, Nat.testBit_div_two] <;> by_cases h : j < 5
  · rw [b, ite_eq_left (by omega), show 300 * 0 + 1 + 5 * i + j = 5 * i + j + 1 by omega]
  · simp [h]
  · rw [b, ite_eq_right (by omega), show 300 * 1 + 1 + 5 * i + j - 300 = 5 * i + j + 1 by omega]
  · simp [h]

theorem value (s : Signs) {u w : Nat} (hu : Short u) (hw : Short w) (A B Q : P521.Point) :
    Sched.Lin.eval ([A, B, Q] ++ (spec s).looks.map (Look.val (joined u w) [A, B, Q]))
      ((1, 2) :: (List.range 53).flatMap fun i => [(32 ^ i, 3 + i), (32 ^ i, 56 + i)]) =
      Q + ((sgn s.1 * u) • A + (sgn s.2 * w) • B) := by
  generalize hE : [A, B, Q] ++ (spec s).looks.map (Look.val (joined u w) [A, B, Q]) = E
  obtain ⟨y, hy⟩ : ∃ y, y = (u + 2 ^ 265) / 2 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = (w + 2 ^ 265) / 2 := ⟨_, rfl⟩
  have r : ∀ i ∈ Finset.range 53, (32 ^ i : ℤ) • (E.getD (3 + i) 0 + E.getD (56 + i) 0) =
      (sgn s.1 * ((32 : ℤ) ^ i * ((2 : ℤ) * ((y >>> (5 * i) % 32 : ℕ) : ℤ) - 31))) • A +
      (sgn s.2 * ((32 : ℤ) ^ i * ((2 : ℤ) * ((z >>> (5 * i) % 32 : ℕ) : ℤ) - 31))) • B := fun i hi => by
    have hi := Finset.mem_range.1 hi
    have g0 : E.getD (3 + i) 0 = (lookAt s 0 i).val (joined u w) [A, B, Q] := by
      simp [← hE, spec, List.getD_eq_getElem?_getD, Nat.add_comm 3, List.getElem?_append, hi]
    have g1 : E.getD (56 + i) 0 = (lookAt s 1 i).val (joined u w) [A, B, Q] := by
      simp [← hE, spec, List.getD_eq_getElem?_getD, show 56 + i = 53 + i + 3 by omega, List.getElem?_append, hi]
    rw [g0, g1, lookAt_val, lookAt_val, (digit_at hu.1 hi).1, (digit_at hu.1 hi).2, ← hy, ← hz]
    change _ • ((sgn s.1 * _) • A + (sgn s.2 * _) • B) = _
    module
  rw [Sched.Lin.eval, eval_rows, Finset.sum_congr rfl r, show E.getD 2 0 = Q from hE ▸ rfl, one_smul]
  simp only [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.mul_sum, digits_sum]
  have := hu.1; have := hu.2; have := hw.1; have := hw.2
  rw [Nat.mod_eq_of_lt (a := y) (by omega), Nat.mod_eq_of_lt (a := z) (by omega),
    show 2 * (y : ℤ) - (32 ^ 53 - 1) = u by omega, show 2 * (z : ℤ) - (32 ^ 53 - 1) = w by omega]

def entries (u w n : Nat) : List (Entry P521) :=
  mulEntries 0 0 ++ [E.number _ 27 u, E.number _ 29 w, E.number _ 30 n, E.jacUVF _]

theorem rules_sound {s : Signs} {R : Nat → List P521.F → List P521.F → Prop} {u w n x : Nat} {H : P521.Point}
    (p16 : ∀ a b, R pick16 a b → BitPick 0 4 a b) (p2 : ∀ a b, R pick2 a b → BitPick 63 1 a b)
    (hd : ∀ b, R 0 [(u : P521.F), (w : P521.F), (n : P521.F)] b → b = (List.range 224).map fun j => (wordVal s x j : P521.F))
    (hf : ∀ a b, R free a b → a.headD 0 ≠ 0) :
    ∀ r ∈ rules s, r.Sound (interp (commonEntries P521 H ++ entries u w n)) x R :=
  List.forall_iff_forall_mem.1 ⟨names_sound _ _ _ _ _, names_sound _ _ _ _ _,
    Spec.Sound.mono (pickAgain_sound (by decide) (by decide +kernel)) p16,
    Spec.Sound.mono (pickIdx_sound (by decide) (by decide +kernel)) p16,
    Spec.Sound.mono (maskAgain_sound (by decide +kernel) (by decide)) p2,
    Spec.Sound.mono (pickMask_sound (by decide +kernel) (by decide)) p2, selSign_sound,
    Specs.jacN_jacW3.sound _ _ _, Specs.dbl_modified_third_4m4s.sound _ _ _, Specs.jacW3_jacN.sound _ _ _,
    Specs.jacN_ord.sound _ _ _, Specs.slope_add.sound _ _ _, Specs.slope_add_sep.sound _ _ _,
    Specs.slope_sub.sound _ _ _, Specs.slope_sub_sep.sound _ _ _, Specs.jacN_opp.sound _ _ _,
    mkTab_sound (e := E.jacN P521), mkTabWith_sound (e := E.jacN P521), pickAs_sound, pickAs_sound, pickAs_sound,
    pickAs_sound, lookBy_sound (e := E.jacN P521), lookBy_sound (e := E.jacN P521), takeSign_sound (jacN_odd _),
    pickRatio_sound, pickRatio_sound, pickRatio_sound, Specs.jacN_diff_signed.sound _ _ _,
    Specs.slope_add_sep_signed.sound _ _ _, Specs.slope_sub_sep_signed.sound _ _ _, windowSign_sound,
    windowSign_sound, Specs.jacN_scale.sound _ _ _, Specs.jacn_as_ready.sound _ _ _,
    Specs.madd_ready_to_ahead_frame.sound _ _ _, Specs.dbl_ahead_squares_frame.sound _ _ _,
    Specs.ahead_squares_as_ready.sound _ _ _, Specs.madd_ready_last_frame.sound _ _ _, names_sound _ _ _ _ _,
    words_sound (u := u) (w := w) (n := n) hd, Spec.Sound.mono assume_sound hf, apartSigned_sound, apartMixed_sound,
    Spec.Sound.mono (pickMask_sound (by decide +kernel) (by decide)) p2, selSign_sound, turned_sound, signRatio_sound,
    dropSign_sound (jacN_odd _), dropSign_sound (jacN_odd _), Specs.jacN_jacUVF.sound _ _ _,
    Specs.dbl_uvf_frame.sound _ _ _, Specs.madd_uvf_frame.sound _ _ _, product_sound⟩

/-- STATUS: P-521, IFMA-256 design, variable time: if the stages meet their relations and the steps pass `checkAll`, then for
odd `u, w < 2 ^ 265`, finite points `A, B, Q` and the signs in bits 0 and 1 of the last input (minus where set) the result has `Z = 0` or is `Q ± u A ± w B` in
Jacobian coordinates.  `Q` is given; the comb and refused inputs are not covered. -/
theorem half_sound {code : Code} {R} (h : checkAll code = true) (he : code.extra = []) (hS : Stages code R)
    {u w xa ya xb yb X Y Z n : P521.F} {b : List P521.F}
    (hab : Rel R code.steps code.res [u, w, xa, ya, xb, yb, X, Y, Z, n] b)
    (hu : Short u.val) (hw : Short w.val) {A B Q : P521.Point} (hA : IsAff A xa ya) (hB : IsAff B xb yb)
    (hQ : Rep.jac Q X Y Z) (hz : b.getD 2 0 ≠ 0) :
    uncurry 3 (Rep.jac (Q + ((sgn (n.val.testBit 0) * u.val) • A + (sgn (n.val.testBit 1) * w.val) • B))) b := by
  replace h : check code (signsOf n.val) = true := by
    simp only [checkAll, List.all_eq_true] at h
    exact h _ (by cases n.val.testBit 0 <;> simp) _ (by cases n.val.testBit 1 <;> simp)
  simp only [check, arities, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hl, h1⟩, h2⟩, h3⟩, h4⟩ := h
  let R' : Nat → List P521.F → List P521.F → Prop := fun id a b =>
    if id = free then a.headD 0 ≠ 0 else R id a b ∧ ∀ e ∈ code.progs, e.1 = id → a.length = e.2.nIn
  have down : ∀ {id a b}, id ≠ free → R' id a b → R id a b := fun n r => ((ite_eq_right n).mp r).1
  obtain ⟨v, hv, hs, hb⟩ := hab
  have hlen : b.length = 3 := by rw [hb, List.length_map, h3]
  have rel : Rel R' (steps code) code.res [u, w, xa, ya, xb, yb, X, Y, Z, n] b := by
    have : ∀ f ∈ code.steps, f.Holds R' v := fun f hf => (ite_eq_right (h1 f hf)).mpr
      ⟨hs f hf, fun e he hi => by simpa using (hl f hf e he).resolve_left (not_not.2 hi)⟩
    refine ⟨v, hv, List.forall_mem_append.2 ⟨this, List.forall_mem_cons.2 ⟨(ite_eq_left rfl).mpr ?_, this⟩⟩, hb⟩
    obtain ⟨r0, r1, r2, e⟩ := List.length_eq_three.1 h3
    rw [hb, e] at hz
    rw [e]; exact hz
  have snd := Spec.check_sound (x := joined u.val w.val) (R := R') h4
    (laws (commonEntries P521 A ++ entries u.val w.val n.val) rfl rfl rfl) fun y hy => by
    obtain rfl := hy rfl
    refine Code.Sound.cfg ⟨fun e he a b r => hS.progs e he a b (((ite_eq_right (h2 e he)).mp r).2 e he rfl)
      (down (h2 e he) r), by simp [he]⟩ (rules_sound (fun a b r => hS.pick16 a b (down (by unfold free; decide) r))
      (fun a b r => hS.pick2 a b (down (by unfold free; decide) r)) (fun o r => ?_) fun a b r => (ite_eq_left rfl).mp r) _ _
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at r
    exact hS.words _ _ _ o hu hw (down (by unfold free; decide) r)
  have one : ((1 : ℤ) : P521.F) ≠ 0 := by simp
  have e : ∀ i {E : List P521.Point}, Sched.Lin.eval E [(1, i)] = E.getD i 0 := fun i E => by simp [Sched.Lin.eval]
  obtain ⟨qx, qy, hq, qz, q1, q2⟩ := hQ
  obtain ⟨g, hg, q⟩ := snd _ [] b [A, B, Q] _ rfl rfl hlen rfl (fun _ => rfl) rel
    (List.forall_iff_forall_mem.1 ⟨(ZMod.natCast_zmod_val u).symm, (ZMod.natCast_zmod_val w).symm, (ZMod.natCast_zmod_val n).symm,
      ⟨xa, ya, by rw [e]; exact hA, one, by simp [Expr.eval], by simp [Expr.eval]⟩,
      ⟨xb, yb, by rw [e]; exact hB, one, by simp [Expr.eval], by simp [Expr.eval]⟩,
      ⟨qx, qy, by rw [e]; exact hq, qz, q1, by simp [Expr.eval, q2, mul_assoc]⟩⟩)
    (List.forall_iff_forall_mem.1 ⟨fun h => hA.ne_zero ((e 0).symm.trans h), fun h => hB.ne_zero ((e 1).symm.trans h)⟩)
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain ⟨b0, b1, b2, rfl⟩ := List.length_eq_three.1 hlen
  have v := value (signsOf n.val) hu hw A B Q
  simp only [signsOf] at v
  rw [← v]
  exact q _ (List.mem_singleton_self _)

end NistP.Models.Vartime.P521Ifma256
