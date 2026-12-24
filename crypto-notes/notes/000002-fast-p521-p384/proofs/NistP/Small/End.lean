import NistP.Small.Natural
import NistP.Small.Ideal
import NistP.SmallBase.Math.Windows
import NistP.Formulas.Repr
import NistP.SmallBase.Math.Layouts
import NistP.SmallBase.Math.WindowSum
import NistP.SmallBase.Math.WindowTables
/-! # What the expected trees give -/
namespace NistP.Small
variable [rt : Routines]
open Classical NistP.SmallBase Expect
open NistP.SmallBase.Trace (real Ideal RTree)
set_option exponentiation.threshold 600
variable {C : Curve} {R : C.S} {K : Consts} {ι : ℕ → List ℕ}

export NistP.SmallBase (Over)

instance : NeZero C.p := ⟨C.p_prime.ne_zero⟩

def values (b : Bytes) : List ℕ := b.map (·.toNat)
/-- Bytes as the results show them. -/
def shown (b : Bytes) : List (List ℕ) := b.map ([·.toNat])

/-- The inputs from 100 on are the halves of the first n tables. -/
def Describes (n : ℕ) (ι : ℕ → List ℕ) (t : List (List (C.F × C.F))) : Prop :=
  ∀ m < n, ι (100 + 2 * m) = (t.getD m []).map (·.1.val) ∧ ι (101 + 2 * m) = (t.getD m []).map (·.2.val)
/-- Inputs h and h + 1 are the pair q. -/
def Paired (ι : ℕ → List ℕ) (h : ℕ) (q : C.F × C.F) : Prop := ι h = [q.1.val] ∧ ι (h + 1) = [q.2.val]

/-- The inputs describe the tables and the start of P for comb i: affine, or for a peer (i = 3) at the scale F that is input 12, or for a point seen once (i = 2)
at a scale F whose square and cube are inputs 24 and 25, with the start in 26 and 27. -/
def HasComb (K : Consts) (i : ℕ) (ι : ℕ → List ℕ) (P : C.Point) : Prop :=
  ∃ F t, F ≠ 0 ∧ Begun F (K.shape i) P t ∧ if i = 2 then Describes (K.shape i).count ι t ∧ Paired ι 24 (F ^ 2, F ^ 3) ∧ Paired ι 26 (startOf (K.shape i) t)
    else Describes ((K.shape i).count + (K.shape i).starts) ι t ∧ if i = 3 then ι 12 = [F.val] else F = 1

/-- For a scalar k in range, and G or a point P in Jacobian coordinates, the routine gives numbers below 2p that are coordinates of [k]P. -/
def Expect.Whole.Gives (r : Whole) (C : Curve) : Prop := ∀ (k : ℕ) (pt : ℕ → ℕ) (P : C.Point), 0 < k → k < C.n →
  (if r.point then (∀ i < 3, pt i < C.p) ∧ Rep.jac P (pt 0 : C.F) (pt 1) (pt 2) else P = C.G) →
  ∃ (t : ℕ → ℕ) (u : ℕ → C.F), (∀ j < 3, (Routines.fn r.label ([ones] :: [k] :: if r.point then [[pt 0], [pt 1], [pt 2]] else [])).getD j [] = [t j] ∧ t j < 2 * C.p ∧ (t j : C.F) = u j) ∧
    ∃ x y, IsAff ((k : C.S) • P) x y ∧ u 2 ≠ 0 ∧ if r.jac then u 0 = x * u 2 ^ 2 ∧ u 1 = y * u 2 ^ 3 else u 0 = x * u 2 ∧ u 1 = y * u 2

/-- The routine of this name gives numbers below 2p; over Z they are X and N of the point A. -/
def Raises (C : Curve) (name : String) (hom : Bool) (args : List (List ℕ)) (A : C.Point) : Prop :=
  ∃ t : ℕ → ℕ, (∀ j < 3, (Routines.fn name args).getD j [] = [t j] ∧ t j < 2 * C.p) ∧ ∃ x y, IsAff A x y ∧ (t 2 : C.F) ≠ 0 ∧ if hom then (t 0 : C.F) = x * t 2 ∧ (t 1 : C.F) = y * t 2 else (t 0 : C.F) = x * t 2 ^ 2 ∧ (t 1 : C.F) = y * t 2 ^ 3
/-- The routines for public numbers take an affine point. -/
def Opens (C : Curve) : Prop := ∀ u, 0 < u → u < C.n → Raises C "open base" false [[ones], [u]] ((u : C.S) • C.G) ∧
  ∀ (x y : ℕ) (Q : C.Point), x < C.p → y < C.p → IsAff Q (x : C.F) y → Raises C "open times" false [[ones], [u], [x], [y], [1]] ((u : C.S) • Q)

/-- What is asked of the routines that the programs name. -/
def Wholes (C : Curve) (K : Consts) : Prop := (K.base → (onBase K).Gives C) ∧ (K.times → onPoint.Gives C) ∧ (K.opens → Opens C)

/-- What is asked of a method of ECDH and its numbers, but for the square that a selection compares -/
def Consts.Chained (K : Consts) (C : Curve) : Prop :=
  K.method ≤ 10 ∧ K.chain.Room C ∧ (if K.chain.tables = 1 then K.chain.teeth = 6 ∧ Room C six else K.chain.Laid C.bits) ∧ K.extra 0 = K.chain.offset C ∧ K.extra 0 + C.n < 2 ^ 576 ∧
    (K.chain.selected → K.extra 1 ≤ C.n ∧ K.extra 2 = 2 ^ 540 - 1 ∧ C.n < 2 ^ 540)
instance (K : Consts) (C : Curve) : Decidable (K.Chained C) := by unfold Consts.Chained; infer_instance

/-- What is asked of the constants. -/
structure Consts.Of (K : Consts) (C : Curve) (R : C.S) : Prop where
  p : K.p = C.p
  n : K.n = C.n
  size : K.size = C.bytes
  ne : R ≠ 0
  half : K.half < C.n ∧ 2 * (K.half : C.S) = R
  rr : K.rr < C.n ∧ (K.rr : C.S) = R * R
  halfY : K.halfY < C.p ∧ 2 * (K.halfY : C.F) = 1
  small : 3 * C.n < 2 ^ 576 ∧ 2 ^ 257 < C.p ∧ 32 ≤ C.bytes
  few : ∀ i < 4, (K.shape i).count ≤ 1000
  fit : ∀ i < 4, (i = 2 → K.windows = 0) → (K.shape i).join = 0 → (Fits C (K.shape i) ∧ Ahead C (K.shape i)) ∧ K.offset i = (K.shape i).ahead C.n ∧ K.offset i + 2 * C.n < 2 ^ 576
  tops : ∀ i < 4, (K.shape i).join ≠ 0 → Topped C (K.shape i) ∧ K.offset i = (K.shape i).bare C.n ∧ K.offset i + 2 * C.n < 2 ^ 576
  joins : (K.shape 0).join = 0 ∧ (K.shape 2).join = 0
  wide : K.windows ≠ 0 → K.shape 2 = six ∧ Room C six ∧ Wide C (K.windows - 1) ∧ (K.shape 0).columns = 8 ∧ K.offset 2 = offsetOf C (K.windows - 1) ∧ K.offset 2 + 2 * C.n < 2 ^ 576
  both : 2 ≤ (K.shape 0).count ∧ (K.shape 2).count = 1 ∧ (K.windows = 0 → (K.shape 0).columns < (K.shape 2).columns) ∧ K.bare = K.offset 0 + 2 ^ (K.shape 0).columns ∧ K.bare + C.n < 2 ^ 576
  b : K.b = (4 * C.b : C.F).val
  bits : K.bits = C.bits
  whole : Wholes C K
  method : K.method ≠ 0 → K.Chained C ∧ (K.chain.selected → (K.extra 1 : C.S) * R + (K.chain.bad C : C.S) ^ 2 = 0)

theorem Consts.Of.fits (k : K.Of C R) (i) (hi : i < 4) (w : i = 2 → K.windows = 0 := by omega) (z : i = 0 ∨ i = 2 := by omega) :
    (Fits C (K.shape i) ∧ Ahead C (K.shape i)) ∧ K.offset i = (K.shape i).ahead C.n ∧ K.offset i + 2 * C.n < 2 ^ 576 := k.fit i hi w (by rcases z with rfl | rfl; exacts [k.joins.1, k.joins.2])
theorem Consts.Of.room (k : K.Of C R) (i) (hi : i < 4) : Room C (K.shape i) := by
  by_cases c : i = 2 → K.windows = 0
  · exact if z : (K.shape i).join = 0 then (k.fit i hi c z).1.1.toRoom else (k.tops i hi z).1.1
  · obtain ⟨rfl, d⟩ := Classical.not_imp.1 c; exact (k.wide d).1 ▸ (k.wide d).2.1

local notation "S" => real C.p (ideal C R) ι
local notation "D" => ideal C R

theorem pre_set (a) : (D).pre "set" [[a]] = (a < C.p) := rfl
theorem pre_store (ok a n) : (D).pre "store" [[ok], a, n] = (ok = 0 ∨ ok = ones) := rfl
theorem pre_status (ok) : (D).pre "status" [[ok]] = (ok = 0 ∨ ok = ones) := rfl
theorem pre_reduce (m a) : (D).pre "reduce" [[m], [a]] = (a < 2 * m) := rfl
theorem pre_mul (m a b) : (D).pre "mul" [[m], [a], [b]] = (m = C.n ∧ a < m ∧ b < m) := rfl
theorem pre_inverse (m a) : (D).pre "inverse" [[m], [a]] = ((m = C.n ∨ m = C.p) ∧ a < m) := rfl
theorem pre_x (t d) : (D).pre "scan.x" [t, [d]] = (d / 2 < t.length) := rfl
theorem pre_n (t d) : (D).pre "scan.n" [t, [d]] = (d / 2 < t.length) := rfl
theorem inp_real (h) : (S).inp h = ι h := rfl
theorem cast_real (a : ℕ) : (S).cast [a] = a := rfl
theorem x_real (t d) : f (S) "scan.x" [t, [d]] = [t.getD (d / 2) 0] := rfl
theorem n_real (t d) : f (S) "scan.n" [t, [d]] = [((if d % 2 = 1 then -1 else 1) * (t.getD (d / 2) 0 : C.F)).val] := rfl
theorem sg_real (d l) : f (S) "sign" ([d] :: l) = [if d % 2 = 1 then C.p - 1 else 1] := rfl
theorem num_real (n) : (S).num n = [n] := rfl
theorem get_real (a) : (S).get a = [a.val] := rfl
theorem set_real (a : ℕ) : set (S) [a] = a := rfl
theorem all_real : all (S) = [ones] := rfl
theorem add_real (a b) : f (S) "add" [[a], [b]] = [(a + b) % 2 ^ 576] := rfl
theorem status_real (a) : f (S) "status" [[a]] = [if a = 0 then 1 else 0] := rfl
theorem check_real (ok a) : check (S) K [ok] [a] = [if 0 < a ∧ a < K.n then ok else 0] := rfl
theorem wmul_real (a b : ℕ) : wmul (S) K [a] [b] = [((a : C.S) * b / R).val] := rfl
theorem reduce_real (a) : reduce (S) K [a] = [a % K.n] := rfl
theorem invn_real (a : ℕ) : f (S) "inverse" [[C.n], [a]] = [(R / 2 / (a : C.S)).val] := congrArg ([·]) (if_pos rfl)
theorem ops_real : (S).toOps = ops C := rfl
theorem inverse_real (k : K.p = C.p) (z : C.F) : inverse (S) K z = [(z⁻¹).val] := by
  show [if K.p = C.n then _ else (((z.val : ℕ) : C.F)⁻¹).val] = _
  rw [if_neg (k ▸ C.n_lt_p.ne'), ZMod.natCast_zmod_val]
theorem fine_real : ∀ x ∈ fine (S), (D).pre x.1 x.2 := by simp [fine, all_real, pre_status]
theorem opening_real : ∀ x ∈ opening (S), (D).pre x.1 x.2 := by simp [opening, num_real, pre_set, C.p_prime.pos, C.p_prime.one_lt]

theorem load_real {h} {b : Bytes} (e : ι h = values b) (l : b.length = K.size) : load (S) K h = [beNat b] := by
  have : (List.range K.size).map ((S).call "items" · [(S).inp h]) = b.map ([·.toNat]) := by
    apply List.ext_getElem (by simp [l])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    show ((ι h).map ([·])).getD i [] = _
    simp [e, values, List.getD_eq_getElem?_getD, show i < b.length by simpa using h2]
  rw [load, this]
  show [(b.map ([·.toNat])).flatten.foldl (256 * · + ·) 0] = [b.foldl (fun a b => a * 256 + b.toNat) 0]
  generalize 0 = a
  clear this l e
  induction b generalizing a with
  | nil => rfl
  | cons x b ih => simpa [mul_comm] using ih _

omit rt in
theorem beBytes_values : ∀ (n a : ℕ), (List.range n).map (fun j => [a / 256 ^ (n - 1 - j) % 256]) = shown (beBytes n a)
  | 0, _ => rfl
  | n + 1, a => by
    rw [beBytes, shown, List.map_append, ← shown, ← beBytes_values n, List.range_succ, List.map_append]
    congr 1
    · refine List.map_congr_left fun j hj => ?_
      rw [Nat.div_div_eq_div_mul, ← pow_succ', show n + 1 - 1 - j = n - 1 - j + 1 by simp at hj; omega]
    · simp

theorem bytes_real (ok a) : bytes (S) K [ok] [a] = shown (if ok = 0 then zeros K.size else beBytes K.size a) := by
  have : bytes (S) K [ok] [a] = (List.range K.size).map fun j => [if ok = 0 then 0 else a / 256 ^ (K.size - 1 - j) % 256] :=
    List.map_congr_left fun j hj => by
      show ((List.range K.size).map fun j => [if ok = 0 then 0 else a / 256 ^ (K.size - 1 - j) % 256]).getD j [] = _
      simp [List.getD_eq_getElem?_getD, List.mem_range.1 hj]
  rw [this]
  split
  · rw [← beBytes_zero, ← beBytes_values]; simp
  · exact beBytes_values ..

omit rt in
theorem index_eq (s : Shape) (u j : ℕ) : ∀ t lo, Shape.index ⟨s.columns, 0, 0, 0, 0⟩ u j lo t = s.index u j lo t
  | 0, _ => rfl
  | t + 1, lo => by simp [Shape.index, index_eq s u j t]

theorem digit_real {s : Shape} (h : Room C s) {u m j : ℕ} (hj : j < s.columns) : digit (S) s [u] m j = [s.mark u m j] := by
  have := h.first_lt m
  show (((List.range s.columns).map fun j => [digitAt s.columns (s.first m) (s.first (m + 1) - 1) u j]) ++ [[0], [1]]).getD j [] = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hj), ← List.getD_eq_getElem?_getD]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some, digitAt, Shape.mark,
    index_eq, show s.first (m + 1) - 1 - s.first m = s.first (m + 1) - s.first m - 1 by omega, show s.first m + (s.first (m + 1) - s.first m - 1) = s.first (m + 1) - 1 by omega]
theorem nought_real : nought (S) = [0] := rfl
theorem pair_real {h} {q : C.F × C.F} (e : Paired ι h q) : pair (S) h = q := by simp [pair, inp_real, e.1, e.2, cast_real]

theorem look_real {n t m v} (d : Describes (C := C) n ι t) (hm : m < n) (l : v / 2 < (t.getD m []).length) :
    points (S) K [(m, [v])] = [(ops C).entry (t.getD m []) v] ∧ ∀ x ∈ found (S) K [(m, [v])], (D).pre x.1 x.2 := by
  obtain ⟨x, y⟩ := d _ hm
  have pm : ((C.p - 1 : ℕ) : C.F) = -1 := by rw [Nat.cast_sub C.p_prime.one_lt.le]; simp
  simp only [points, found, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.forall_mem_cons, inp_real, x_real, n_real, sg_real, cast_real, ops_real, x, y, Ops.entry]
  generalize t.getD m [] = L at *
  cases K.apart <;> by_cases o : v % 2 = 1 <;> simp [o, l, List.getD_eq_getElem?_getD, Ops.neg, ops, ringOps, pm, pre_x, pre_n]

theorem picks_real {i n} (w : i = 2 → K.windows = 0) (h : Room C (K.shape i)) {P : C.Point} {F t} (ht : Scaled F (K.shape i) P t) (d : Describes n ι t) (hn : (K.shape i).count ≤ n) (u : ℕ) :
    points (S) K (picks (S) K i [u]) = (ops C).rows (K.shape i) 1 t t u u ∧ ∀ x ∈ found (S) K (picks (S) K i [u]), (D).pre x.1 x.2 := by
  have all (k) (hk : k ∈ List.range ((K.shape i).count * (K.shape i).columns)) := 
    have lt : k / (K.shape i).columns < (K.shape i).count := Nat.div_lt_of_lt_mul (mul_comm (K.shape i).count _ ▸ List.mem_range.1 hk)
    And.intro lt (look_real (R := R) (K := K) d (lt.trans_le hn) ((ht _ lt).1 ▸ h.mark_lt u _ (k % (K.shape i).columns)))
  have dg (k) := digit_real (R := R) (ι := ι) h (u := u) (m := k / (K.shape i).columns) (Nat.mod_lt k h.columns)
  have nw : ¬ (i = 2 ∧ K.windows ≠ 0) := fun c => c.2 (w c.1)
  constructor
  · simp only [picks, if_neg nw, Ops.rows, one_mul, dg, ite_self, points, List.map_map]
    exact List.map_congr_left fun k hk => by rw [Nat.mod_eq_of_lt (all k hk).1]; exact List.head_eq_of_cons_eq (all k hk).2.1
  · simp only [picks, if_neg nw, dg, found, List.flatMap_map, List.forall_mem_flatMap]
    exact fun k hk x hx => (all k hk).2.2 x (by simpa [found] using hx)

theorem window_real {c u j : ℕ} (hj : j < c) : (S).call "windows" j [[c], [u]] = [window u j] := by
  have bit (i) : (u / 64 ^ j).testBit i = u.testBit (6 * j + i) := by rw [show (64 : ℕ) = 2 ^ 6 from rfl, ← pow_mul, Nat.testBit_div_two_pow, add_comm]
  have ix : ∀ t lo, Shape.index ⟨1, 0, 0, 0, 0⟩ u 0 (6 * j + lo) t = six.index (u / 64 ^ j) 0 lo t := fun t => by
    induction t with
    | zero => exact fun _ => rfl
    | succ t ih => intro lo; simp only [Shape.index, add_assoc, ih, six, bit, one_mul, add_zero]
  show (((List.range c).map fun j => [digitAt 1 (6 * j) (6 * j + 5) u 0]) ++ [[0], [1]]).getD j [] = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hj)]
  simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some, digitAt, window, Shape.mark, Nat.add_sub_cancel_left, bit, show six.first 0 = 0 from rfl, show six.first (0 + 1) - 0 - 1 = 5 from rfl, ← ix 5 0]
  simp [six]

variable (k : K.Of C R)
include k

theorem windows_real (w : K.windows ≠ 0) {P : C.Point} {F t} (ht : Scaled F (K.shape 2) P t) (d : Describes (K.shape 2).count ι t) {a} (ha : a < C.n) :
    points (S) K (picks (S) K 2 (signs (S) K 2 [a])) = windows C (K.windows - 1) t (a + offsetOf C (K.windows - 1)) ∧ ∀ x ∈ found (S) K (picks (S) K 2 (signs (S) K 2 [a])), (D).pre x.1 x.2 := by
  obtain ⟨e, r, -, -, o, lt⟩ := k.wide w
  rw [e] at ht d
  have all (j) := look_real (R := R) (K := K) d (by decide) (ht.window r (a + offsetOf C (K.windows - 1)) j).1
  have pk : picks (S) K 2 (signs (S) K 2 [a]) = (List.range K.windows).map fun j => (0, [window (a + offsetOf C (K.windows - 1)) j]) := by
    rw [signs, num_real, add_real, Nat.mod_eq_of_lt (by omega), o, picks, if_pos ⟨rfl, w⟩]
    exact List.map_congr_left fun j hj => congrArg _ (window_real (by have := List.mem_range.1 hj; omega))
  rw [pk]
  constructor
  · simp only [points, windows, List.map_map, Nat.sub_add_cancel (Nat.pos_of_ne_zero w)]
    exact List.map_congr_left fun j _ => List.head_eq_of_cons_eq (all j).1
  · simp only [found, List.flatMap_map, List.forall_mem_flatMap]
    exact fun j _ x hx => (all j).2 x (by simpa [found] using hx)

theorem signs_real {i} (hi : i < 4) (w : i = 2 → K.windows = 0) (z : (K.shape i).join = 0) {a} (ha : a < 2 * C.n) : signs (S) K i [a] = [a + (K.shape i).ahead C.n] := by
  obtain ⟨-, b, c⟩ := k.fit i hi w z
  rw [signs, num_real, add_real, Nat.mod_eq_of_lt (by omega), b]

/-- A secret sum: no addition fails. -/
theorem sum_real {i} (hi : i ∈ [1, 2, 3]) {P : C.Point} (hP : P ≠ 0) (hc : HasComb K i ι P) {a} (ha : a < C.n) (h0 : a ≠ 0) :
    (∀ x ∈ looked (S) K i [a], (D).pre x.1 x.2) ∧ ∃ (E : C.F) (r : C.F × C.F), E ≠ 0 ∧ sum (S) K i [a] = (r, E ^ 2, E ^ 3) ∧ Over E ((2 * a : C.S) • P) r := by
  obtain ⟨F, t, hF, ht, sc⟩ := hc
  have i3 : i < 4 := by simp at hi; omega
  by_cases w : i = 2 ∧ K.windows ≠ 0
  · obtain ⟨rfl, w⟩ := w
    rw [if_pos rfl] at sc
    obtain ⟨e, rm, wd, -⟩ := k.wide w
    obtain ⟨p1, p2⟩ := windows_real k w ht.1 sc.1 ha
    obtain ⟨E, r, E0, er, o⟩ := windows_secret rm wd hP hF (e ▸ ht.1) ha h0
    simp only [looked, sum, starts, w, ne_eq, not_false_eq_true, and_self, true_or, if_true, List.append_nil, p1, pair_real sc.2.1, ops_real, er]
    exact ⟨p2, F * E, r, mul_ne_zero hF E0, by simp only [Ops.raise, ops, ringOps, mul_pow, mul_comm], o⟩
  have w' : i = 2 → K.windows = 0 := fun c => not_not.1 fun z => w ⟨c, z⟩
  have scale {E : C.F} {r : C.F × C.F} (n2 : i ≠ 2) (sc : if i = 3 then ι 12 = [F.val] else F = 1) :
      (if i = 3 then (r, (ops C).raise (E ^ 2, E ^ 3) (factor (S))) else (r, E ^ 2, E ^ 3)) = (r, (F * E) ^ 2, (F * E) ^ 3) := by
    split <;> rename_i c
    · rw [if_pos c] at sc
      simp only [factor, inp_real, sc, set_real, ZMod.natCast_zmod_val, Ops.raise, ops_real, ops, ringOps, Prod.mk.injEq, true_and]
      constructor <;> ring
    · rw [if_neg c] at sc; simp [sc]
  by_cases j : (K.shape i).join ≠ 0
  · have n2 : i ≠ 2 := fun c => j (c ▸ k.joins.2)
    obtain ⟨h, b, c⟩ := k.tops i i3 j
    rw [if_neg n2] at sc
    obtain ⟨p1, p2⟩ := picks_real (R := R) w' h.1 ht.1 sc.1 (Nat.le_add_right ..) (a + (K.shape i).bare C.n)
    have sg : signs (S) K i [a] = [a + (K.shape i).bare C.n] := by rw [signs, num_real, add_real, Nat.mod_eq_of_lt (by omega), b]
    simp only [looked, sum, if_neg w, starts, if_pos (Or.inr j : i = 2 ∨ _), List.append_nil, sg, ops_real, p1, if_neg n2, if_pos j]
    by_cases j1 : (K.shape i).join = 1
    · obtain ⟨E, r, E0, er, o⟩ := rows_top h j1 hP hF ht.1 ha h0
      exact ⟨p2, F * E, r, mul_ne_zero hF E0, by rw [if_pos j1, er]; exact scale n2 sc.2, o⟩
    · obtain ⟨E, r, E0, er, o⟩ := rows_two h j1 hP hF ht.1 ha h0
      exact ⟨p2, F * E, r, mul_ne_zero hF E0, by rw [if_neg j1, er]; exact scale n2 sc.2, o⟩
  have j0 := not_not.1 j
  obtain ⟨h, h3⟩ := (k.fit i i3 w' j0).1
  obtain ⟨E, r, E0, er, o⟩ := rows_secret h h3 hP hF ht ha h0
  simp only [looked, sum, if_neg w, starts, if_neg j, if_neg (show ¬ (K.shape i).join = 1 by omega), j, or_false, if_false, signs_real k i3 w' j0 (show a < 2 * C.n by omega), ops_real, nought_real]
  split <;> rename_i c
  · rw [if_pos c] at sc
    obtain ⟨p1, p2⟩ := picks_real (R := R) w' h ht.1 sc.1 le_rfl (a + (K.shape i).ahead C.n)
    simp only [p1, pair_real sc.2.1, pair_real sc.2.2, er, List.append_nil]
    exact ⟨p2, F * E, r, mul_ne_zero hF E0, by simp only [Ops.raise, ops, ringOps, mul_pow, mul_comm], o⟩
  rw [if_neg c, Shape.starts, if_pos j0] at sc
  obtain ⟨p1, p2⟩ := picks_real (R := R) w' h ht.1 sc.1 (Nat.le_succ _) (a + (K.shape i).ahead C.n)
  obtain ⟨q1, q2⟩ := look_real (R := R) (K := K) (v := 0) sc.1 (Nat.lt_succ_self _) (by rw [ht.2.1]; decide)
  have st : (ops C).entry (t.getD (K.shape i).count []) 0 = startOf (K.shape i) t := by unfold startOf Ops.entry; cases t.getD (K.shape i).count [] <;> rfl
  simp only [p1, q1, head, List.headD_cons, st, er]
  refine ⟨fun x hx => ?_, F * E, r, mul_ne_zero hF E0, scale c sc.2, o⟩
  simp only [found, List.flatMap_append, List.mem_append] at hx; exact hx.elim (p2 x) (q2 x)

theorem multiple_real {i} (hi : i ∈ [1, 2, 3]) (wy : Bool) {P : C.Point} (hP : P ≠ 0) (hc : HasComb K i ι P) {a} (ha : a < C.n) (h0 : a ≠ 0) :
    ((∀ x ∈ multipleNeeds (S) K i [a] wy, (D).pre x.1 x.2) ∧ ∀ ok, guard (S) K [ok] i [a] wy = [ok]) ∧
      ∃ x y : C.F, IsAff ((2 * a : C.S) • P) x y ∧ multiple (S) K i [a] wy = ([x.val], [if wy then y.val else 0]) := by
  obtain ⟨n, E, r, E0, e, x, y, aff, rfl⟩ := sum_real k hi hP hc ha h0
  have u : under (S) K i [a] wy = if wy then 2 * E ^ 3 else E ^ 2 := by simp only [under, e, two_mul]; rfl
  have u0 : (if wy then 2 * E ^ 3 else E ^ 2) ≠ 0 := by split <;> simp [E0, two_ne]
  refine ⟨⟨?_, fun ok => ?_⟩, x, y, aff, ?_⟩
  · simp only [multipleNeeds, List.forall_mem_append, List.forall_mem_cons, inverse_real k.p, num_real, get_real]
    refine ⟨⟨by simp [pre_set, pre_inverse, k.p, ZMod.val_lt], ?_⟩, n⟩
    obtain ⟨F, _, -, -, sc⟩ := hc
    by_cases c : i = 3
    · subst c; simp only [if_true, show ¬ (3 = 2) by decide, if_false] at sc; simp [factorNeeds, inp_real, sc.2, pre_set, ZMod.val_lt]
    · simp [factorNeeds, c]
  · rw [Expect.guard, u]
    exact congrArg ([·]) (if_pos ⟨Nat.pos_of_ne_zero fun z => u0 ((ZMod.val_eq_zero _).1 z), (ZMod.val_lt _).trans_eq k.p.symm⟩)
  simp only [Expect.multiple, u, e, inverse_real k.p, set_real, num_real, ZMod.natCast_zmod_val, get_real, ops_real, head]
  simp only [Ops.affine, Ops.raise, Ops.dbl, ops, ringOps, List.map_cons, List.headD_cons]
  cases wy
  · simp [E0]
  have t := two_ne (C := C)
  have ex : x * E ^ 2 * ((E ^ 2 + E ^ 2) * (2 * E ^ 3)⁻¹ * ((E ^ 2 + E ^ 2) * (2 * E ^ 3)⁻¹)) = x := by field_simp; ring
  have ey : 2 * y * E ^ 3 * (2 * E ^ 3)⁻¹ = y := by field_simp
  simp only [if_true, ex, ey]

omit rt in
omit k in
theorem mont (hR : R ≠ 0) (a b : C.S) : (((a * b / R).val : ℕ) : C.S) * R = a * b := by rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hR]
omit rt in
omit k in
theorem two_S : (2 : C.S) ≠ 0 := fun e => by
  have h : C.n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 C.n).1 (by exact_mod_cast e)
  have := Nat.le_of_dvd (by decide) h
  have := n_odd (C := C); have := C.n_prime.two_le; omega

theorem halved {a : ℕ} (h0 : 0 < a) (ha : a < C.n) {h : ℕ} (e : (h : C.S) * R = a * K.half) : 2 * (h : C.S) = a ∧ h ≠ 0 := by
  have q : 2 * (h : C.S) = a := by apply mul_right_cancel₀ k.ne; linear_combination 2 * e + a * k.half.2
  exact ⟨q, fun z => (Curve.natCast_S_ne_zero_iff ha).2 h0 (by rw [← q, z]; simp)⟩

/-- STATUS: for a scalar in range, PUBLIC_KEY (i = 1, with y) and the two forms of ECDH (i = 2 and 3) give the coordinates of the multiple. -/
theorem times_real {i} (hi : i ∈ [1, 2, 3]) (wy : Bool) {P : C.Point} (hP : P ≠ 0) (hc : HasComb K i ι P)
    {b : Bytes} (e : ι 0 = values b) (l : b.length = C.bytes) (h0 : 0 < beNat b) (h1 : beNat b < C.n) :
    ∃ x y : C.F, IsAff ((beNat b : C.S) • P) x y ∧
      (times (S) K i wy).Holds (D) ([0] :: shown (beBytes C.bytes x.val ++ if wy then beBytes C.bytes y.val else [])) := by
  obtain ⟨q, nz⟩ := halved k h0 h1 (mont k.ne (beNat b) K.half)
  obtain ⟨⟨n, gd⟩, x, y, aff, m⟩ := multiple_real k hi wy hP hc (ZMod.val_lt _) nz
  refine ⟨x, y, q ▸ aff, ?_⟩
  have o : ones ≠ 0 := by decide
  simp only [times, load_real e (l.trans k.size.symm), num_real, all_real, check_real, wmul_real, k.n, h0, h1, and_self, if_true, m, gd, bytes_real, status_real, if_neg o, k.size]
  refine ⟨?_, ?_⟩
  · simp only [List.forall_mem_append]
    exact ⟨⟨by simp [pre_mul, pre_status, pre_store, h1, k.half.1], opening_real⟩, n⟩
  · cases wy
    · simp
    · simp [shown]

/-- STATUS: SIGN for a key and a nonce in range: the signature, or status 1 and zeros if the nonce gives none. -/
theorem sign_real (hc : HasComb K 1 ι C.G) {a b : Bytes} {e : ℕ} (e0 : ι 0 = values a) (e1 : ι 1 = values b) (e2 : ι 12 = [e])
    (la : a.length = C.bytes) (lb : b.length = C.bytes) (he : e < 2 * C.n) (a0 : 0 < beNat a) (a1 : beNat a < C.n) (b0 : 0 < beNat b) (b1 : beNat b < C.n) :
    ∃ out, (sign (S) K).Holds (D) out ∧
      ((∃ r σ, r < C.n ∧ σ < C.n ∧ C.EcdsaSigns (beNat a) (beNat b) e r σ ∧ out = [0] :: shown (beBytes C.bytes r ++ beBytes C.bytes σ)) ∨
        out = [1] :: shown (zeros C.bytes ++ zeros C.bytes) ∧ ¬ ∃ r σ, C.EcdsaSigns (beNat a) (beNat b) e r σ) := by
  have hR := k.ne
  have sm := k.small
  have pos := C.n_prime.pos
  have p2 := C.p_lt_two_n
  have i2 : (S).inp 12 = [e] := e2
  have mh := mont hR (K.half : C.S) (beNat b)
  obtain ⟨q, nz⟩ := halved k b0 b1 (mh.trans (mul_comm ..))
  set h := ((K.half : C.S) * beNat b / R).val with hh
  have lh : h < C.n := ZMod.val_lt _
  obtain ⟨⟨n, gd⟩, x, y, aff, m⟩ := multiple_real k (i := 1) (by simp) false C.G_ne_zero hc lh nz
  simp only [sign, load_real e0 (la.trans k.size.symm), load_real e1 (lb.trans k.size.symm), num_real, all_real, check_real, wmul_real, k.n, a0, a1, b0, b1, and_self, if_true,
    ← hh, add_real, add_zero, Nat.mod_eq_of_lt (show h < 2 ^ 576 by omega), m, gd, reduce_real, i2, invn_real, bytes_real, status_real, k.size]
  set dr := ((K.rr : C.S) * beNat a / R).val
  set r := x.val % C.n with hr
  set u := ((dr : C.S) * r / R).val
  have lu : u < C.n := ZMod.val_lt _
  have le : e % C.n < C.n := Nat.mod_lt _ pos
  rw [Nat.mod_eq_of_lt (show u + e % C.n < 2 ^ 576 by omega)]
  set w := (R / 2 / (h : C.S)).val with hw
  set σ := ((((u + e % C.n) % C.n : ℕ) : C.S) * w / R).val
  have lr : r < C.n := Nat.mod_lt _ pos
  have lσ : σ < C.n := ZMod.val_lt _
  have kz := (Curve.natCast_S_ne_zero_iff b1).2 b0
  have hz : (h : C.S) ≠ 0 := fun z => kz (by rw [← q, z, mul_zero])
  have xm : C.XModN ((beNat b : C.S) • C.G) r := ⟨x, y, q ▸ aff, by rw [hr, ZMod.natCast_mod]⟩
  have eσ : (σ : C.S) = (beNat b : C.S)⁻¹ * (e + r * beNat a) := by
    have m1 : (dr : C.S) * R = K.rr * beNat a := mont hR ..
    have m2 : (u : C.S) * R = dr * r := mont hR ..
    have m3 : (σ : C.S) * R = ((u + e % C.n) % C.n : ℕ) * w := mont hR ..
    have m4 : 2 * (w : C.S) * h = R := by rw [hw, ZMod.natCast_zmod_val]; field_simp [two_S]
    rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod] at m3
    have m5 : (dr : C.S) = R * beNat a := by apply mul_right_cancel₀ hR; rw [m1, k.rr.2]; ring
    have m6 : (u : C.S) = r * beNat a := by apply mul_right_cancel₀ hR; rw [m2, m5]; ring
    rw [eq_inv_mul_iff_mul_eq₀ kz]; apply mul_right_cancel₀ hR
    linear_combination (beNat b : C.S) * m3 + (u + e) * m4 - (u + e) * w * q + R * m6
  have o : ones ≠ 0 := by decide
  refine ⟨_, ⟨?_, rfl⟩, ?_⟩
  · simp only [List.forall_mem_append]
    refine ⟨⟨?_, opening_real⟩, n⟩
    have := ZMod.val_lt x
    have ok : ∀ c d : Prop, ∀ [Decidable c] [Decidable d], (if c then if d then ones else 0 else 0) = 0 ∨ (if c then if d then ones else 0 else 0) = ones := by
      intro c d _ _; split_ifs <;> simp
    simp only [List.forall_mem_cons, pre_mul, pre_reduce, pre_inverse, pre_status, pre_store, true_and, true_or]
    refine ⟨⟨k.rr.1, a1⟩, ⟨k.half.1, b1⟩, by omega, ⟨ZMod.val_lt _, lr⟩, he, by omega, lh, ⟨Nat.mod_lt _ pos, ZMod.val_lt _⟩, ok .., ok .., ok .., by simp⟩
  by_cases c : 0 < r ∧ 0 < σ
  · exact .inl ⟨r, σ, lr, lσ, ⟨xm, eσ, (Curve.natCast_S_ne_zero_iff lr).2 c.1, (Curve.natCast_S_ne_zero_iff lσ).2 c.2⟩, by simp [c, lr, lσ, o, shown]⟩
  · refine .inr ⟨by rw [not_and_or] at c; rcases c with c | c <;> simp [c, shown], fun ⟨r', σ', ⟨x', y', a', e'⟩, e3, r0, s0⟩ => c ?_⟩
    obtain ⟨x2, y2, a2, e4⟩ := xm
    have : r' = r := by rw [← e', ← e4, (a'.unique a2).1]
    subst this
    exact ⟨(Curve.natCast_S_ne_zero_iff lr).1 r0, (Curve.natCast_S_ne_zero_iff lσ).1 (by rw [eσ, ← e3]; exact s0)⟩

end NistP.Small
