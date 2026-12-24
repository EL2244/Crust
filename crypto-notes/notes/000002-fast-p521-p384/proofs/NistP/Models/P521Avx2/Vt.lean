import NistP.Models.P521Avx2.MulStages
import NistP.Models.P521Avx2.Ladder
import NistP.Models.P521Avx2.VtLemmas
import NistP.Models.Specs.JacChordSym
/-!
# P-521 on four AVX2 lanes, variable time: rules and scripts

Nothing tests for exceptional additions.  `Z ≠ 0` is assumed of the result; then all factors of `Z` are not zero, among them the
difference of the x-coordinates of every addition.  Nothing is said about when `Z ≠ 0`.  The theorems here hold for any list of
steps that passes a check; `Models/Vartime/P521Avx2` has the same sums as functions.
-/
namespace NistP.Models.P521Avx2.Vt
open NistP.Link NistP.Sched NistP.Formulas

variable {I : Interp P521.Point P521.F} {x : Nat}

/-- A stage without results whose argument is not zero. -/
def assume : Link.Spec := { nArg := 1, post := [{ rep := 1, args := [.var 0] }] }

theorem assume_sound (h : Has I (E.nz P521) := by rfl) : assume.Sound I x fun a _ => a.headD 0 ≠ 0 := by
  intro a g b P y ha _ _ _ _ hR _ _
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 ha
  exact ⟨[], rfl, List.forall_iff_forall_mem.1 (h.intro rfl rfl hR)⟩

/-- Arguments `X, Y, Z, x, y, F`: points over `Z F` and `F` with `x Z ^ 2 ≠ X` are neither equal nor opposite. -/
def apart : Link.Spec where
  nArg := 6
  nPt := 2
  pre := [{ rep := Id.jac, pt := [(1, 0)], args := [.var 0, .var 1, .mul (.var 2) (.var 5)] },
    { rep := Id.jac, pt := [(1, 1)], args := [.var 3, .var 4, .var 5] },
    { rep := 1, args := [.sub (.mul (.var 3) (.sq (.var 2))) (.var 0)] }]
  post := [{ rep := 2, pt := [(1, 0), (-1, 1)] }, { rep := 2, pt := [(1, 0), (1, 1)] }]

theorem apart_sound {R} (hj : Has I (E.jac P521) := by rfl) (hn : Has I (E.nz P521) := by rfl)
    (hp : Has I (E.pnz P521) := by rfl) : apart.Sound I x R := by
  intro a g b P y ha hg hb hP _ _ pre _
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain ⟨A, B, rfl⟩ := List.length_eq_two.1 hP
  obtain ⟨p0, p1, p2⟩ := List.forall_iff_forall_mem.2 pre
  obtain ⟨u, w, h, -, e, -⟩ := hj.elim (Q' := A) p0 (by simp [Lin.eval, apart]) rfl
  obtain ⟨u', w', h', -, e', -⟩ := hj.elim (Q' := B) p1 (by simp [Lin.eval, apart]) rfl
  have q : _ ≠ (0 : P521.F) := hn.elim p2 rfl rfl
  have hu : u ≠ u' := fun c => q (by
    simp only [Expr.eval] at e e' ⊢
    rw [e, e', c]; ring)
  refine ⟨[], rfl, List.forall_iff_forall_mem.1 ⟨hp.intro (Q' := A - B) (by simp [Lin.eval, apart, sub_eq_add_neg]) rfl ?_,
    hp.intro (Q' := A + B) (by simp [Lin.eval, apart]) rfl ?_⟩⟩
  · exact fun c => hu (h.unique (sub_eq_zero.1 c ▸ h')).1
  · exact fun c => hu (h.unique (eq_neg_of_add_eq_zero_left c ▸ h'.neg)).1

/-! ## The values of table lookups -/

/-- The odd multiples `c, 3 c, .., (2 ^ (t + 1) - 1) c`. -/
def odd (c : Int) (t : Nat) : Table := ⟨c * 2 ^ t, (List.range t).map (c * 2 ^ ·)⟩

theorem signedSum_range (c : Int) : ∀ t s i : Nat, i < 2 ^ t →
    signedSum ((List.range' s t).map (c * 2 ^ ·)) i = c * 2 ^ s * (2 * i + 1 - 2 ^ t)
  | 0, s, i, h => by obtain rfl : i = 0 := by omega
                     simp [signedSum]
  | t + 1, s, i, h => by
    rw [List.range'_succ, List.map_cons, signedSum, signedSum_range c t (s + 1) (i / 2) (by omega)]
    have : (i : ℤ) = 2 * (i / 2 : ℕ) + (i % 2 : ℕ) := by omega
    rcases Nat.mod_two_eq_zero_or_one i with e | e <;> simp only [e] at this ⊢ <;> rw [this] <;> push_cast <;> ring

theorem odd_entry (c : Int) {t i : Nat} (h : i < 2 ^ t) : (odd c t).entry i = c * (2 * i + 1) := by
  rw [odd, Table.entry, List.range_eq_range', signedSum_range c t 0 i h]; ring

/-- The digit that the signs, the top one last, stand for. -/
def digit (x : Nat) (l : List Sel) : Int := 2 * (binary (l.map (Sel.eval x)) : ℤ) + 1 - 2 ^ l.length

theorem look_odd (c : Int) (x r : Nat) (P : List P521.Point) (top : Sel) (low : List Sel) :
    Look.val x P ⟨odd c low.length, [(1, r)], top, low⟩ = (c * digit x (low ++ [top])) • P.getD r 0 := by
  obtain ⟨r1, r2, r3⟩ := rawPlace_eq (top.eval x) (low.map (Sel.eval x))
  rw [place_eq, List.length_map] at r1
  rw [List.length_map] at r2 r3
  rw [Look.val, odd_entry c (Link.index_lt x _ low)]
  simp only [eval_single, one_smul, digit, List.map_append,
    List.map_singleton, List.length_append, List.length_singleton, ← r1, rawPlace, pow_succ] at r2 ⊢
  generalize binary _ = m at r2 r3 ⊢
  split
  · rw [ite_eq_left (r3.2 ‹_›), Nat.cast_sub (r3.2 ‹_›)]; push_cast; congr 1; ring
  · have : m < 2 ^ low.length := by have := mt r3.1 ‹_›; omega
    rw [ite_eq_right (by omega), ← neg_smul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; congr 1; ring

theorem digit_place (x : Nat) (top : Sel) (low : List Sel) : digit x (low ++ [top]) =
    if top.eval x then 2 * (index x (top.eval x) low : ℤ) + 1 else -(2 * (index x (top.eval x) low : ℤ) + 1) := by
  obtain ⟨r1, r2, r3⟩ := rawPlace_eq (top.eval x) (low.map (Sel.eval x))
  rw [place_eq, List.length_map] at r1
  rw [List.length_map] at r2 r3
  have h : (2 : ℤ) ^ (low.length + 1) = 2 * ((2 ^ low.length : ℕ) : ℤ) := by push_cast; ring
  simp only [digit, List.map_append, List.map_singleton, List.length_append, List.length_singleton, ← r1, rawPlace, h,
    pow_succ 2 low.length] at r2 ⊢
  generalize binary _ = m at r2 r3 ⊢
  split
  · have := r3.2 ‹_›; split <;> omega
  · have := mt r3.1 ‹_›; split <;> omega

/-! ## Stored points at public slots -/

/-- Bits `top :: low`, elements `[e, mark, N]`: the signs select entry `i < N`, and `e` is `i`, or `-1 - i` if the top sign is minus.
`mark` is a number that only helps the search to tell facts apart. -/
def slot : Entry P521 :=
  { id := 63, pred := fun b _ a => place (b.headD false) b.tail < (a.getD 2 0).val ∧
      a.getD 0 0 = if b.headD false then (place (b.headD false) b.tail : P521.F) else -1 - place (b.headD false) b.tail }

/-- `[e, x, y, N]`: if `e` is a number with `-N ≤ e < N`, then `(x, y)` is `2 e + 1` times the point. -/
def fetched : Entry P521 :=
  { id := 64, pred := fun _ Q a => ∀ e : ℤ, -((a.getD 3 0).val : ℤ) ≤ e → e < (a.getD 3 0).val → a.getD 0 0 = e →
      IsAff ((2 * e + 1) • Q) (a.getD 1 0) (a.getD 2 0) }

/-- Arguments `mark, x, y, e, N`; `t + 1` signs, the top one first. -/
def read (c : Int) (t : Nat) : Link.Spec where
  nArg := 5
  nOut := 2
  nPt := 1
  nBit := t + 1
  looks := [⟨odd c t, [(1, 0)], .bit 0, bitVars 1 t⟩]
  pre := [{ rep := 63, bits := .bit 0 :: bitVars 1 t, args := [.var 3, .var 0, .var 4] },
    { rep := 64, pt := [(c, 0)], args := [.var 3, .var 1, .var 2, .var 4] }]
  post := [{ rep := Id.jac, pt := [(1, 1)], args := [.var 1, .var 2, .const 1] }]

theorem read_sound {c : Int} {t : Nat} {R} (hs : Has I slot := by rfl) (hf : Has I fetched := by rfl)
    (hj : Has I (E.jac P521) := by rfl) : (read c t).Sound I x R := by
  intro a k b P y ha hk _ hP _ _ pre _
  obtain rfl := List.length_eq_zero_iff.1 hk
  obtain ⟨B, rfl⟩ := List.length_eq_one_iff.1 hP
  obtain ⟨m, u, w, e, N, rfl⟩ : ∃ m u w e N, a = [m, u, w, e, N] := by
    match a, ha with
    | [_, _, _, _, _], _ => exact ⟨_, _, _, _, _, rfl⟩
  obtain ⟨p0, p1⟩ := List.forall_iff_forall_mem.2 pre
  obtain ⟨q0, q1⟩ := hs.elim p0 rfl rfl
  have q2 := hf.elim (Q' := c • B) p1 (by simp [Lin.eval]) rfl
  simp only [List.map_cons, List.headD_cons, List.tail_cons, place_eq, Sel.eval] at q0 q1
  change _ < N.val at q0
  change e = _ at q1
  change ∀ z : ℤ, -(N.val : ℤ) ≤ z → z < N.val → e = z → IsAff ((2 * z + 1) • c • B) u w at q2
  have hi : index y (y.testBit 0) (bitVars 1 t) < 2 ^ t := by
    simpa [bitVars] using Link.index_lt y (y.testBit 0) (bitVars 1 t)
  refine ⟨[], rfl, List.forall_iff_forall_mem.1 (hj.intro (Q' := Look.val y [B] ⟨odd c t, [(1, 0)], .bit 0, bitVars 1 t⟩)
    (by simp [Lin.eval, read]) rfl ⟨u, w, ?_, by simp [Expr.eval], by simp [Expr.eval], by simp [Expr.eval]⟩)⟩
  simp only [Look.val, Sel.eval, odd_entry c hi, eval_single, one_smul, List.getD_cons_zero, mul_comm c, mul_smul]
  generalize index y _ _ = i at q0 q1 ⊢
  split at q1 <;> rename_i h
  · rw [ite_eq_left h]; exact q2 i (by omega) (by omega) (by simpa using q1)
  · rw [ite_eq_right h, ← neg_smul, show -(2 * (i : ℤ) + 1) = 2 * (-1 - i) + 1 by ring]
    exact q2 _ (by omega) (by omega) (by simpa using q1)

/-- Arguments `e, x, y, N, x', y', mark`: a point that is read twice has the same coordinates. -/
def again : Link.Spec where
  nArg := 7
  nPt := 1
  nBit := 10
  pre := [{ rep := 63, bits := bitVars 0 10, args := [.var 0, .var 6, .var 3] },
    { rep := 64, pt := [(1, 0)], args := [.var 0, .var 4, .var 5, .var 3] }, { rep := 64, pt := [(1, 0)], args := vars 0 4 }]
  post := [{ rep := 0, args := [.var 1, .var 4] }, { rep := 0, args := [.var 2, .var 5] }]

theorem again_sound {R} (hs : Has I slot := by rfl) (hf : Has I fetched := by rfl) (he : Has I (E.eq P521) := by rfl) :
    again.Sound I x R := by
  intro a k b P y ha hk _ _ _ _ pre _
  obtain rfl := List.length_eq_zero_iff.1 hk
  obtain ⟨e, u, w, N, u', w', m, rfl⟩ : ∃ e u w N u' w' m, a = [e, u, w, N, u', w', m] := by
    match a, ha with
    | [_, _, _, _, _, _, _], _ => exact ⟨_, _, _, _, _, _, _, rfl⟩
  obtain ⟨p0, p1, p2⟩ := List.forall_iff_forall_mem.2 pre
  obtain ⟨q0, q1⟩ := hs.elim p0 rfl rfl
  have q2 := hf.elim p1 rfl rfl
  have q3 := hf.elim p2 rfl rfl
  change _ < N.val at q0
  change e = _ at q1
  change ∀ z : ℤ, -(N.val : ℤ) ≤ z → z < N.val → e = z → IsAff _ u' w' at q2
  change ∀ z : ℤ, -(N.val : ℤ) ≤ z → z < N.val → e = z → IsAff _ u w at q3
  generalize place _ _ = i at q0 q1
  have : u = u' ∧ w = w' := by
    split at q1
    · exact (q3 i (by omega) (by omega) (by simpa using q1)).unique (q2 i (by omega) (by omega) (by simpa using q1))
    · exact (q3 (-1 - i) (by omega) (by omega) (by simpa using q1)).unique
        (q2 (-1 - i) (by omega) (by omega) (by simpa using q1))
  exact ⟨[], rfl, List.forall_iff_forall_mem.1 ⟨he.intro rfl rfl this.1, he.intro rfl rfl this.2⟩⟩

/-- Five bits that are not set choose the first of 32 alternatives. -/
def first : Link.Spec :=
  { nArg := 32, post := [{ rep := 9, bits := List.replicate 5 .zero, args := .var 0 :: vars 0 32 }] }

theorem first_sound {R} (h : Has I (E.pickAt P521) := by rfl) : first.Sound I x R :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨[], rfl, List.forall_iff_forall_mem.1 (h.intro rfl rfl rfl)⟩

/-- From `h₀, .., r₀, ..` to `r_i` times the other `h`, and `m, m ^ 2, m ^ 3` for the product `m` of all. -/
def slopes (n : Nat) : Slp :=
  let pre := fun i => 2 * n + i
  let suf := fun i => 3 * n + 1 + (n - i)
  ⟨2 * n, .const 1 :: (List.range n).map (fun i => .mul (.var i) (.var (pre i))) ++
    .const 1 :: (List.range n).reverse.map (fun i => .mul (.var i) (.var (suf (i + 1)))) ++
    (List.range n).map (fun i => .mul (.var (n + i)) (.mul (.var (pre i)) (.var (suf (i + 1))))) ++
    [.sq (.var (pre n)), .mul (.var (pre n)) (.var (5 * n + 2))],
    List.range' (4 * n + 2) n ++ [pre n, 5 * n + 2, 5 * n + 3]⟩

/-- `x, y, t` to `x t ^ 2, y t ^ 3`. -/
def scaled : Slp := ⟨3, [.sq (.var 2), .mul (.var 3) (.var 2), .mul (.var 0) (.var 3), .mul (.var 1) (.var 4)], [5, 6]⟩

/-- `u, x₁, y₁, x₂, y₂, m ^ 2, m ^ 3` to the sum. -/
def chord : Slp :=
  ⟨7, [.mul (.add (.var 1) (.var 3)) (.var 5), .mul (.add (.var 2) (.var 4)) (.var 6), .sub (.sq (.var 0)) (.var 7),
    .mul half (.sub (.mul (.sub (.var 7) (.smul 2 (.var 9))) (.var 0)) (.var 8))], [9, 10]⟩

def named (p : Slp) : Rule := .virt p (names p.nIn p.outs.length)

/-- Rules 12 to 30 after `rules`; the first twelve are `pointRules`. -/
def own (free pick : Nat) : List Rule :=
  pointRules ++ [.real free assume, .virt noProg apart, Specs.jac_chord_sym.rule, named (slopes 52), named (slopes 28),
    named scaled, named chord, named Model.product, named slope_start_frame.prog, named dbl2_slope_frame.prog,
    named dbl2_slope_last_frame_4m6s.prog, named madd_slope_frame.prog, .real pick (pickStage 5)] ++
  [1, 2 ^ 260].flatMap (fun c => [9, 10].map fun t => .virt ⟨5, [], [1, 2]⟩ (read c t)) ++ [.virt noProg again, .virt noProg first]

def no (i : Nat) : Nat := rules.length + i

def spread : ActM Unit := fun (l, k) => ((), (.spread :: l, k))

def times (a b : Expr) : ActM Expr := do pure (at' (← use (no 19) [a, b] 1) 0)

def lifted (p : List Expr) (f t g : Expr) : ActM (List Expr) := do
  let q ← use (no 17) (p ++ [t]) 2
  let _ ← use No.lift (p ++ [f, t] ++ q ++ [g])
  pure q

def slopesOf (l : List (List Expr × List Expr)) : ActM (List Expr) :=
  use (no (if l.length = 52 then 15 else 16))
    (l.map (fun e => .sub (at' e.2 0) (at' e.1 0)) ++ l.map fun e => .sub (at' e.2 1) (at' e.1 1)) (l.length + 3)

/-- The sums of pairs over `f`, the factor by which the denominator grows, and the new denominator. -/
def level (f : Expr) (l : List (List Expr × List Expr)) : ActM (List (List Expr) × Expr × Expr) := do
  let o ← slopesOf l
  let m := at' o l.length
  let s ← l.zipIdx.mapM fun ((a, b), i) => do
    let r ← use (no 18) ([at' o i] ++ a ++ b ++ o.drop (l.length + 1)) 2
    let _ ← use (no 14) (a ++ [f] ++ b ++ [m, at' o i] ++ r)
    pure r
  pure (s, m, ← times f m)

def choice (t r : Nat) (bits : List Sel) (f : Expr) (e : List Expr) : ActM (List Expr) := fun (l, k) =>
  ([.var k, .var (k + 1)], (.try ((List.range 4).map fun i =>
    { rule := no (4 * t + i), vars := none :: none :: (f :: e).map some, pts := [some [(1, r)]], bits := bits.map some }) :: l,
    k + 2))

/-- A point of the low table; where the five signs are all minus for every input, the method need not choose. -/
def lowChoice (r : Nat) (bits : List Sel) (f : Expr) (e : List Expr) : ActM (List Expr) := do
  if bits = List.replicate 5 .zero then
    let _ ← use (no 30) ((List.range 32).map fun j => at' e (rawPlace 4 j))
    let _ ← use (no 30) ((List.range 32).map fun j => .smul (sgn (j < 16)) (at' e (16 + rawPlace 4 j)))
  choice 0 r bits f e

/-- Ten signs, the lowest first, the table lookup in a stored table, and the mark under which its result is found. -/
structure Lane where
  signs : List Sel
  fixed : Look
  mark : Int := 0

/-- The windows of point `r`, whose tables were kept under the mark `100 + r`, plus stored multiples of `2 ^ (260 r) G`: the sums, their
denominator, and the point itself over it. -/
def windows (r : Nat) (lanes : List Lane) : ActM (List (List Expr) × Expr × List Expr) := do
  let t ← use No.load67 [.const (100 + r : Nat)] 67
  let f := frame t
  let d ← lanes.mapM fun l => do
    pure (← lowChoice r (l.signs.take 5) f (t.take 32), ← choice 1 r (l.signs.drop 5) f ((t.drop 32).take 32))
  let o ← slopesOf d
  let n := lanes.length
  let m := at' o n
  let F ← times (← times (← times (.smul 2 (at' t 64)) (at' t 65)) (at' t 66)) m
  let scale := fun (i j : Nat) => (List.range' i 16).mapM fun i => times (at' t i) (at' o j)
  let xl ← scale 0 (n + 1)
  let yl ← scale 16 (n + 2)
  let xh ← scale 32 (n + 1)
  for i in List.range 16 do
    let _ ← use No.lift [at' t i, at' t (16 + i), f, m, at' xl i, at' yl i, F]
    let _ ← use No.liftX [at' t (32 + i), at' t (48 + i), f, m, at' xh i, F]
  let e ← (d.zip lanes).zipIdx.mapM fun (((b, a), l), w) => do
    let a' ← choice 2 r (l.signs.drop 5) F xh
    let b' ← lowChoice r (l.signs.take 5) F (xl ++ yl)
    let _ ← use No.ratioX (a ++ [f, m, at' a' 0])
    let _ ← use No.ratio (b ++ [f, m] ++ b')
    let _ ← use (no 13) (b ++ [.const 1] ++ a ++ [f])
    let s ← use No.sum ([at' o w, at' b' 0, at' a' 0, at' b' 1] ++ b ++ [f] ++ a ++ [m]) 2
    pure (s, ← lifted (← use (no (16 + l.fixed.low.length + 2 * r)) [.const l.mark] 2 (l.fixed.top :: l.fixed.low)) (.const 1) F F)
  let (s, m', F') ← level F e
  pure (s, F', ← lifted [at' xl 0, at' yl 0] F m' F')

/-- The ladder and further additions.  If `dry`, only the values are followed, so that their factors become known. -/
def ladder (dry : Bool) (F : Expr) (e more : List (List Expr)) : ActM Unit := do
  let g := if dry then [] else [F]
  let add := fun (r p : List Expr) => do
    if !dry then
      let _ ← use (no 13) (r ++ p ++ [F])
    use (if dry then no 23 else No.madd) (r ++ p ++ half :: g) 7
  let p := e.headD []
  let mut s := (← use (if dry then no 20 else No.start) (p ++ [F, half]) 4) ++ [at' p 1, .const 1]
  let mut r := []
  for q in e.tail do
    for _ in List.range 4 do s ← use (if dry then no 21 else No.dbl2) (s ++ g) 6
    let o ← add (← use (if dry then no 22 else No.dbl2Last) (s ++ g) 3) q
    r := o.take 3
    s := o.drop 3 ++ r.drop 1
  for q in more do r := (← add r q).take 3

def tablesOf (r : Nat) (x y : Expr) : ActM Unit := do
  let t ← use No.tables [x, y] 67
  let _ ← use No.store67 (.const (100 + r : Nat) :: t)

/-- The steps, then the assumption on the third result. -/
def steps (free : Nat) (c : Code) : List Arith.Net.FStep := c.steps ++ [⟨free, [c.res.getD 2 default], 0, 0⟩]

/-- After a stage that reads stored points, those that were read before are compared. -/
def script (c : Code) : Script := fun i f =>
  let reads := c.extra.any fun r => match r with
    | .real id sp => id == f.id && sp.post.any (·.rep == 64)
    | _ => false
  (c.script [] (fun _ => []) i f).map (· ++ if reads then [.all { rule := no 29 } 64 128] else [])

def check (sp : Link.Spec) (free : Nat) (c : Code) (first last : List Act) : Bool :=
  c.steps.all (·.id != free) && c.progs.all (·.1 != free) && c.res.length == 3 &&
    sp.check (c.cfg []) (script c) first (.spread :: last) (steps free c) c.res

/-- The statements that the rules of `own` use besides `entries`. -/
def more (rest : List (Entry P521)) : List (Entry P521) := E.num _ :: E.pickAt _ :: slot :: fetched :: rest

/-- From the check to the rule `sp` for all runs with `Z ≠ 0`, if the program stages run their programs, stage `pick` chooses by
its first argument and the rules `extra` are right; `free` is a number that no stage has. -/
theorem check_sound {sp : Link.Spec} {free pick : Nat} {c : Code} {first last : List Act} {extra : List Rule}
    (h : check sp free c first last = true) (he : c.extra = own free pick ++ extra) (habs : sp.abs = true)
    (hf : pick ≠ free ∧ ∀ id sp, .real id sp ∈ extra → id ≠ free) {rest} {R : Rel}
    (hp : ∀ e ∈ c.progs, ∀ a b, R e.1 a b → e.2.eval a = b) (hs : ∀ a b, R pick a b → PickRel a b)
    (hx : ∀ r ∈ extra, r.Sound (interp (entries P521.G ++ more rest)) x R) :
    sp.Sound (interp (entries P521.G ++ more rest)) x fun a b =>
      Arith.Net.Rel R c.steps c.res a b ∧ b.getD 2 0 ≠ 0 := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  let R' : Rel := fun id a b => if id = free then a.headD 0 ≠ 0 else R id a b
  have down : ∀ {id a b}, id ≠ free → R' id a b → R id a b := fun n r => (ite_eq_right n).mp r
  refine Link.Spec.Sound.mono (Spec.check_sound (R := R') h4 (c.laws _ _ _) fun y hy => ?_) fun a b ⟨⟨v, hv, hs, hb⟩, hz⟩ => ?_
  · obtain rfl := hy habs
    refine Code.Sound.cfg ⟨fun e he a b r => hp e he a b (down (h2 e he) r), ?_⟩ _
    rw [he, own]
    refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2
      ⟨fun r hr => ?_, List.forall_iff_forall_mem.1
      ⟨Link.Spec.Sound.mono assume_sound fun a b r => (ite_eq_left rfl).mp r, apart_sound, Specs.jac_chord_sym.sound _ _ _,
        names_sound _ _ _ _ _, names_sound _ _ _ _ _, names_sound _ _ _ _ _, names_sound _ _ _ _ _, names_sound _ _ _ _ _,
        names_sound _ _ _ _ _, names_sound _ _ _ _ _, names_sound _ _ _ _ _, names_sound _ _ _ _ _,
        Link.Spec.Sound.mono (pickStage_sound (t := 5) (by omega) rfl rfl) fun a b r => hs a b (down hf.1 r)⟩⟩,
      List.forall_iff_forall_mem.1 ⟨read_sound, read_sound, read_sound, read_sound⟩⟩,
      List.forall_iff_forall_mem.1 ⟨again_sound, first_sound⟩⟩,
      fun r hr => ?_⟩
    · simp only [pointRules, List.mem_flatMap, List.mem_map] at hr
      obtain ⟨t, -, c, -, d, -, rfl⟩ := hr
      exact rawPoint_sound
    · cases r with
      | virt p sp => exact hx _ hr
      | real id sp => exact Link.Spec.Sound.mono (hx _ hr) fun a b r => down (hf.2 id sp hr) r
  · refine ⟨v, hv, List.forall_mem_append.2 ⟨fun f hf => (ite_eq_right (h1 f hf)).mpr (hs f hf),
      List.forall_mem_singleton.2 ((ite_eq_left rfl).mpr ?_)⟩, hb⟩
    obtain ⟨r0, r1, r2, e⟩ := List.length_eq_three.1 h3
    rw [hb, e] at hz
    rw [e]; exact hz

end NistP.Models.P521Avx2.Vt
