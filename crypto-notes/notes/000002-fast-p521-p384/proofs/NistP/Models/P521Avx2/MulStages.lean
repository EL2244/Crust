import NistP.Models.P521Avx2.Mul
import NistP.Models.P521Avx2.BaseStages
import NistP.Models.Link.Picks
/-!
# P-521 in lanes of AVX2: `[k]P` with the table lookups as single choices among 32 alternatives

Stage 0 gives the case and the signs in groups of five; stage `s` chooses one coordinate by such a group.
-/
namespace NistP.Models.P521Avx2
open NistP.Link NistP.Sched

/-- Whether `K = n - k`, whether `K` is odd, and the signs in groups of five. -/
def digits (k : Nat) : List Nat :=
  (makeShort 520 params521.n k).2.toNat :: (makeShort 520 params521.n k).1 % 2 ::
    (List.range 104).map fun j => signs k / 32 ^ j % 32

def digitsSpec (flip even : Bool) : Link.Spec where
  nArg := 1
  nOut := 106
  abs := true
  pre := [scalarFact]
  post := { rep := 0, args := [.var 1, .const flip.toNat] } :: { rep := 0, args := [.var 2, .const (!even).toNat] } ::
    (List.range 104).map fun j => { rep := 3, bits := bitVars (5 * j) 5, args := [.var (3 + j), .const 1] }

theorem binary_bits (x : Nat) : ∀ n p, binary ((bitVars p n).map (Sel.eval x)) = x / 2 ^ p % 2 ^ n
  | 0, _ => by simp [bitVars, binary, Nat.mod_one]
  | n + 1, p => by
    have := binary_bits x n (p + 1)
    simp only [bitVars, List.range'_succ, List.map_cons, binary, Sel.eval] at this ⊢
    rw [this, Nat.toNat_testBit, pow_succ 2 p, ← Nat.div_div_eq_div_mul, pow_succ' 2 n, Nat.mod_mul]

variable {I : Interp P521.Point P521.F}

theorem digitsSpec_sound {k : Nat} {R : List P521.F → List P521.F → Prop}
    (hR : ∀ b, R [(k : P521.F)] b → b = (digits k).map Nat.cast) (h0 : Has I (scalar k) := by rfl)
    (he : Has I (E.eq P521) := by rfl) (hn : Has I (E.num P521) := by rfl) :
    (digitsSpec (makeShort 520 P521.n k).2 ((makeShort 520 P521.n k).1 % 2 == 0)).Sound I (signs k) R := by
  intro a g b P y ha hg _ _ hy hab pre _
  replace hy := hy rfl
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain ⟨s, rfl⟩ := List.length_eq_one_iff.1 ha
  obtain rfl : s = k := by simpa [scalar, scalarFact, Expr.eval] using h0.elim (pre _ (List.mem_singleton_self _)) rfl rfl
  obtain rfl := hR b hab
  refine ⟨[], rfl, List.forall_mem_cons.2 ⟨he.intro rfl rfl ?_, List.forall_mem_cons.2 ⟨he.intro rfl rfl ?_, fun f hf => ?_⟩⟩⟩
  · show (((makeShort 520 P521.n k).2.toNat : ℕ) : P521.F) = (((makeShort 520 P521.n k).2.toNat : ℤ) : P521.F)
    exact (Int.cast_natCast _).symm
  · show (((makeShort 520 P521.n k).1 % 2 : ℕ) : P521.F) = (((!((makeShort 520 P521.n k).1 % 2 == 0)).toNat : ℤ) : P521.F)
    generalize (makeShort 520 P521.n k).1 = K
    rcases Nat.mod_two_eq_zero_or_one K with h | h <;> simp [h]
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hf
    refine hn.intro rfl rfl ?_
    show Expr.eval _ (.var (3 + j)) = ((1 : ℤ) : P521.F) * (binary _ : P521.F)
    rw [binary_bits, pow_mul, hy]
    simp only [digits]
    generalize signs k = x
    generalize makeShort 520 params521.n k = K
    simp [Expr.eval, Nat.add_comm 3, List.mem_range.1 hj]

/-- Arguments `X, Y, f` and the coordinates of sixteen entries at scale `f`.  `c X` and `d Y` are chosen by five raw bits among `c` times
the x-coordinates and `± d` times the y-coordinates; without `y` the y-coordinates play no part. -/
def rawPoint (T : Table) (c d : Bool) (y : Bool) : Link.Spec where
  nArg := 35
  nOut := 2
  nPt := 1
  nBit := 5
  looks := [⟨T, [(1, 0)], .bit 4, bitVars 0 4⟩]
  pre := { rep := 9, bits := bitVars 0 4 ++ [.bit 4],
           args := (0 :: (List.range 32).map (3 + rawPlace 4 ·)).map fun i => .smul (sgn c) (.var i) } ::
    (bif y then [{ rep := 9, bits := bitVars 0 4 ++ [.bit 4],
                   args := .smul (sgn d) (.var 1) :: (List.range 32).map fun j =>
                     .smul (sgn d * sgn (j < 16)) (.var (19 + rawPlace 4 j)) }] else []) ++
    (List.range 16).map fun i => point y [(T.entry i, 0)] (.var (3 + i)) (.var (19 + i)) (.var 2)
  post := [point y [(1, 1)] (.var 0) (.var 1) (.var 2)]

theorem sgn_cancel (c : Bool) {u v : P521.F} (h : (sgn c : P521.F) * u = sgn c * v) : u = v := by
  cases c <;> simpa [sgn] using h

theorem rawPoint_sound {T : Table} {c d y : Bool} {x : Nat} {R} (ha : Has I (E.pickAt P521) := by rfl)
    (hj : Has I (E.jac P521) := by rfl) (hx : Has I (E.jacX P521) := by rfl) : (rawPoint T c d y).Sound I x R := by
  intro a g b P z h1 hg _ hP _ _ pre _
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain ⟨B, rfl⟩ := List.length_eq_one_iff.1 hP
  change a.length = 35 at h1
  rw [List.append_nil] at pre
  refine ⟨[], rfl, fun f hf => ?_⟩
  obtain rfl := List.mem_singleton.1 hf
  obtain ⟨r1, r2, r3⟩ := rawPlace_eq (z.testBit 4) ((bitVars 0 4).map (Sel.eval z))
  have hi : index z (z.testBit 4) (bitVars 0 4) < 16 := Link.index_lt z _ (bitVars 0 4)
  rw [place_eq] at r1
  have hb : (bitVars 0 4 ++ [Sel.bit 4]).map (Sel.eval z) = (bitVars 0 4).map (Sel.eval z) ++ [z.testBit 4] := by
    simp [Sel.eval]
  generalize hm : binary _ = m at r1 r2 r3
  change rawPlace 4 m = _ at r1
  change m < 32 at r2
  change 16 ≤ m ↔ _ at r3
  have ent := pre _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hi))))
  have qx : a.getD 0 0 = a.getD (3 + index z (z.testBit 4) (bitVars 0 4)) 0 := sgn_cancel c <| by
    have := ha.elim (pre _ (List.mem_cons_self ..)) rfl rfl
    simp only [E.pickAt, hb, hm] at this
    simpa [Expr.eval, r2, r1] using this
  have v : ∀ i < 3, Expr.eval (a ++ [] ++ b ++ []) (.var i) = a.getD i 0 := fun i h => by
    simp [Expr.eval, List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < a.length by omega)]
  have hpt : Lin.eval ([B] ++ (rawPoint T c d y).looks.map (Look.val z [B])) [(1, 1)] =
      if z.testBit 4 then T.entry (index z (z.testBit 4) (bitVars 0 4)) • B
      else -(T.entry (index z (z.testBit 4) (bitVars 0 4)) • B) := by simp [Lin.eval, rawPoint, Look.val, Sel.eval]
  have hB : ∀ e, Lin.eval ([B] ++ (rawPoint T c d y).looks.map (Look.val z [B])) [(e, 0)] = e • B := by simp [Lin.eval]
  cases y
  all_goals
    simp only [point, cond, Pat.Holds, List.map_cons, List.map_nil, hpt, hB, v 0 (by omega), v 1 (by omega),
      v 2 (by omega), eval_var, qx] at ent ⊢
  · obtain ⟨u, w, h, hz, e⟩ := hx.elim ent rfl rfl
    refine hx.intro rfl rfl (show Rep.jacX _ _ _ from ?_)
    split
    · exact ⟨u, w, h, hz, e⟩
    · exact ⟨u, -w, h.neg, hz, e⟩
  · have qy : a.getD 1 0 = sgn (m < 16) * a.getD (19 + index z (z.testBit 4) (bitVars 0 4)) 0 := sgn_cancel d <| by
      have := ha.elim (pre _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_singleton_self _)))) rfl rfl
      simp only [E.pickAt, hb, hm] at this
      simpa [Expr.eval, r2, r1, mul_assoc] using this
    obtain ⟨u, w, h, hz, e, e'⟩ := hj.elim ent rfl rfl
    refine hj.intro rfl rfl (show Rep.jac _ _ _ _ from ?_)
    rw [qy]
    split
    · rw [decide_eq_false (by have := r3.2 ‹_›; omega)]; exact ⟨u, w, h, hz, e, by simpa [sgn] using e'⟩
    · rw [decide_eq_true (by have := mt r3.1 ‹_›; omega)]; exact ⟨u, -w, h.neg, hz, e, by rw [e']; simp [sgn]⟩

theorem pickRel_of_val {a b : List P521.F} (h : b = [a.tail.getD ((a.headD 0).val >>> 0 % 2 ^ 64) 0]) : PickRel a b := by
  intro i _ hi e
  rw [h, e, ZMod.val_natCast_of_lt (hi.trans (by decide +kernel)), Nat.shiftRight_zero, Nat.mod_eq_of_lt hi]
  rfl

/-- The rules after those of `rules`: for each table with and without y-coordinates, the four choices of signs. -/
def pointRules : List Rule :=
  [(lowTable, true), (highTable, true), (highTable, false)].flatMap fun t => [false, true].flatMap fun c =>
    [false, true].map fun d => .virt ⟨35, [], [0, 1]⟩ (rawPoint t.1 c d t.2)

def pickCode (s : Nat) (steps : List Arith.Net.FStep) (res : List Arith.Net.Lin) (progs : List (Nat × Slp))
    (flip even : Bool) : Code :=
  { steps := steps, res := res, progs := progs, init := [scalarFact]
    extra := pointRules ++ [.real 0 (digitsSpec flip even), .real s (pickStage 5)] }

/-- The point that the five signs from place `p` on select from the entries `e` over `f`; `t` numbers the kind of table. -/
def chosen (t p : Nat) (f : Expr) (e : List Expr) : ActM (List Expr) := fun (l, k) =>
  ([.var k, .var (k + 1)], (.try ((List.range 4).map fun i =>
    { rule := rules.length + 4 * t + i, vars := none :: none :: (f :: e).map some, pts := [some [(1, 0)]]
      bits := (bitVars p 5).map some }) :: l, k + 2))

def pickLast (flip even : Bool) : List Act := ActM.build 0 do
  let t ← use No.load67 [.const 100] 67
  let f := frame t
  let d ← (List.range 52).mapM fun w => do
    let a ← chosen 1 (10 * (51 - w) + 5) f ((t.drop 32).take 32)
    let b ← chosen 0 (10 * (51 - w)) f (t.take 32)
    let _ ← use No.diff (a ++ [f] ++ b)
    pure (a, b)
  let o ← use No.slopes (d.map (fun e => .sub (at' e.1 0) (at' e.2 0)) ++ d.map (fun e => .sub (at' e.1 1) (at' e.2 1)) ++
    [at' t 0, at' t 16]) 57
  let m := at' o 52
  let F := Expr.mul f m
  let _ ← use No.keepNz [m, .const 1]
  let scaled := fun (i j : Nat) => (List.range' i 16).map fun i => Expr.mul (at' t i) (at' o j)
  for i in List.range 16 do
    let _ ← use No.lift [at' t i, at' t (16 + i), f, m, at' (scaled 0 53) i, at' (scaled 16 54) i, F]
    let _ ← use No.liftX [at' t (32 + i), at' t (48 + i), f, m, at' (scaled 32 53) i, F]
  let e ← d.zipIdx.mapM fun ((a, b), w) => do
    let a' ← chosen 2 (10 * (51 - w) + 5) F (scaled 32 53)
    let b' ← chosen 0 (10 * (51 - w)) F (scaled 0 53 ++ scaled 16 54)
    let _ ← use No.ratioX (a ++ [f, m, at' a' 0])
    let _ ← use No.ratio (b ++ [f, m] ++ b')
    use No.sum ([at' o w, at' b' 0, at' a' 0, at' b' 1] ++ b ++ [f] ++ a ++ [m]) 2
  finish F (at' (scaled 0 53) 0) (at' (scaled 16 54) 0) e flip even

/-- The check for one of the four cases. -/
def pickCheck (code : Code) (flip even : Bool) : Bool := mulAccepts code (pickLast flip even) flip even

/-- P-521, avx2, variable base, with single choices: if the checker accepts the steps in the four cases, the program
stages run their programs, stage 0 gives `digits k` and stage `s` chooses by its first argument, then the relation that
the steps define takes `1 ≤ k < n` and a finite point `P` to Jacobian coordinates of `k P` with `Z ≠ 0`. -/
theorem mul_rel {s steps res progs} (h : ∀ f e, pickCheck (pickCode s steps res progs f e) f e = true) {R : Rel}
    (hp : ∀ e ∈ progs, ∀ a b, R e.1 a b → e.2.eval a = b) {k : Nat} (h0 : 1 ≤ k) (hk : k < P521.n)
    (hd : ∀ b, R 0 [(k : P521.F)] b → b = (digits k).map Nat.cast) (hs : ∀ a b, R s a b → PickRel a b)
    {P : P521.Point} {x y : P521.F} (hP : IsAff P x y) {b : List P521.F}
    (hR : Arith.Net.Rel R steps res [(k : P521.F), x, y] b) : ∃ X Y Z, b = [X, Y, Z] ∧ Rep.jac (k • P) X Y Z := by
  obtain ⟨v, hv0, hv, rfl⟩ := hR
  obtain ⟨e0, e1, e2⟩ : (k : P521.F) = v 0 ∧ x = v 1 ∧ y = v 2 := by simpa [List.range_succ] using hv0
  refine three_of_uncurry <| mulAccepts_sound _ h0 hk (h _ _) (more := [scalar k, E.num _, E.pickAt _])
    ⟨hp, List.forall_mem_append.2 ⟨fun r hr => ?_, List.forall_iff_forall_mem.1
      ⟨digitsSpec_sound hd, Link.Spec.Sound.mono (pickStage_sound (t := 5) (by omega) rfl rfl) hs⟩⟩⟩ hv (e1 ▸ e2 ▸ hP) fun f hf => ?_
  · simp only [pointRules, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨t, -, c, -, d, -, rfl⟩ := hr
    exact rawPoint_sound
  · obtain rfl := List.mem_singleton.1 hf
    show [v 0] = [(k : P521.F)]
    rw [e0]

end NistP.Models.P521Avx2
