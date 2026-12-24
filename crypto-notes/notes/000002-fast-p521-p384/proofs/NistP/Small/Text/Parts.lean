import NistP.Small.Check.Text
import NistP.Small.Early
import NistP.Small.Words.Numbers
import NistP.SmallBase.Words.ModulusArith
/-! # The functions on numbers of modulus.c in parts (lemmas; ties compare them with what is read) -/
namespace NistP.Small.Text
variable [rt : Routines]
open Isa NistP.Word Isa.Word NistP.Small.Inv NistP.Inversion NistP.Cert.Inv NistP.Arith
open NistP.SmallBase.Words.Modulus (stepFn newton maskFn mulFn consts constWords idFn)
set_option exponentiation.threshold 700
variable {F : Calls} {σ : ℕ → W}

def wide (f a k nIn : ℕ) : Fn := ⟨nIn, [.app f (nodes 0 a) k], nodes nIn k⟩
def signFn : Fn := ⟨1, [o .and (.n 0) (k 2), o .sub (k 1) (.n 1), o .shl (.n 2) (k 54)], [.n 3]⟩
def column (i : ℕ) (f v : Atom) : List Stmt :=
  [o .shl f (k 30), o .mul v (.n 4), o .sub (.n i) (.n (i + 1)), o .mul (.n (i + 2)) (.n 15), o .shl (.n (i + 3)) (k 32), o .sar (.n (i + 4)) (k 32)]
def groupFn (steps : ℕ) : Fn := ⟨3,
  [o .and (.n 0) (k (2 ^ 30 - 1)), o .and (.n 1) (k (2 ^ 30 - 1)), o .mul (k 3) (.n 3), o .xor (.n 5) (k 2)] ++ newton 6 ++ newton 9 ++ newton 12 ++
  [o .shr (.n 3) (k 1), o .add (.n 4) (k (2 ^ 61)), .app steps [.n 16, .n 17, .n 2] 3,
   o .add (.n 18) (k (2 ^ 29)), o .sar (.n 21) (k 30), o .add (.n 19) (k (2 ^ 30)), o .sar (.n 23) (k 31),
   o .mul (k 2) (.n 18), o .add (.n 25) (k 1)] ++ column 27 (.n 26) (.n 22) ++ column 33 (.n 19) (.n 24), [.n 32, .n 22, .n 38, .n 24, .n 20]⟩
def statusFn : Fn := ⟨1, [o .xor (.n 0) (k (-1)), .cat [⟨.n 1, 0, 1⟩]], [.n 2]⟩
def ors : ℕ → ℕ → ℕ → Atom → List Stmt × Atom
  | 0, _, _, a => ([], a)
  | c + 1, s, i, a => let r := ors c (s + 1) (i + 1) (.n i); (o .or a (.n s) :: r.1, r.2)
def anyFn (n : ℕ) : Fn := ⟨n, (ors n 0 n (k 0)).1, [(ors n 0 n (k 0)).2]⟩
def rangeFn (m sub any : ℕ) : Fn := ⟨9, [.app sub (nodes 0 9 ++ consts 64 9 m) 10, .app any (nodes 0 9) 1, o .sub (k 0) (.n 19), o .or (.n 19) (.n 20),
  o .shr (.n 21) (k 63), o .and (.n 18) (.n 22)], [.n 23]⟩
def checkFn (range : ℕ) : Fn := ⟨10, [.app range (nodes 1 9) 1, o .sub (k 0) (.n 10), o .and (.n 0) (.n 11)], [.n 12]⟩
def zeroFn (any : ℕ) : Fn := ⟨9, [.app any (nodes 0 9) 1, o .eqz (.n 9) (k 0)], [.n 10]⟩
def lowFn (n : ℕ) : Fn := ⟨1, [.cat [⟨.n 0, 0, n⟩]], [.n 1]⟩
def choose (c a b : ℕ) : ℕ → List Stmt
  | 0 => []
  | j + 1 => .op .mux (.n c) (.n a) (.n b) :: choose c (a + 1) (b + 1) j
/-- A pass; then the rest, unless g is zero. -/
def stopFn (n pass any rest : ℕ) : Fn :=
  let w := 4 * n + 1
  ⟨w, [.app pass (nodes 0 w) w, .app any (nodes (w + n) n) 1, .op .mux (.n (w + w)) (k 1) (k 0), .app rest (nodes w w) w] ++ choose (w + w + 1) (w + w + 2) w w,
    nodes (w + w + 2 + w) w⟩
def stops (n pass any b N : ℕ) : List Fn := idFn (4 * n + 1) :: (List.range N).map fun i => stopFn n pass any (b + i)

/-- From c on: start, pass, passes, tail, inverse, the passes that may stop, and the inverse that does. -/
def block (b c n N m scale ex md en lv rd : ℕ) : List Fn :=
  [startFn n m scale en, passFn n (b + 2) ex md, repeatFn (c + 1) (4 * n + 1) N, tailFn n m (b + 3) md lv rd, inverseFn n c (c + 2) (c + 3)] ++
    (stops n (c + 1) (b + 4) (c + 5) N ++ [inverseFn n c (c + 5 + N) (c + 3)])
def head (b n p q sub front words : ℕ) : List Fn :=
  [stepFn, repeatFn b 3 30, groupFn (b + 1), signFn, anyFn n, anyFn 9, maskFn p sub, maskFn q sub, mulFn front (b + 7), rangeFn p sub (b + 5), rangeFn q sub (b + 5),
   checkFn (b + 9), checkFn (b + 10), statusFn, zeroFn (b + 5), lowFn 8, idFn words, lowFn 32]

def Part (F : Calls) (b : ℕ) (l : List Fn) : Prop := ∀ i g, l[i]? = some g → ∀ x, F.fn (b + i) x = g.eval F x
omit rt in
theorem Part.left {b l r} (h : Part F b (l ++ r)) : Part F b l := fun i g e =>
  h i g (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e)
omit rt in
theorem Part.right {b l r} (h : Part F b (l ++ r)) : Part F (b + l.length) r := fun i g e x => by
  rw [Nat.add_assoc]; exact h _ g (by rw [List.getElem?_append_right (by omega)]; simpa using e) x

theorem mark_lane {C : Curve} {X : Format C.p} {R : C.S} {x} : Lane.Holds X (ideal C R) x ((List.range 9).map ((markFn.eval F x).getD · 0)) ⟨"mark", [.data 0 (List.range 9)], [.data 0 (List.range 9) 0], []⟩ := by
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨h, ⟨⟩⟩) - _ (_ | ⟨_, ⟨⟩⟩)
  have h : _ = [number (words x (List.range 9))] := h
  have e : words ((List.range 9).map ((markFn.eval F x).getD · 0)) (List.range 9) = [x.getD 0 0, x.getD 1 0, x.getD 2 0, x.getD 3 0, 1, x.getD 5 0, x.getD 6 0, x.getD 7 0, x.getD 8 0] := rfl
  simp only [Out.Holds, Format.has, if_true, List.map, ideal, gives, List.getD_cons_zero, h, e]
  have e : words x (List.range 9) = [x.getD 0 0, x.getD 1 0, x.getD 2 0, x.getD 3 0, x.getD 4 0, x.getD 5 0, x.getD 6 0, x.getD 7 0, x.getD 8 0] := rfl
  have l (i) := (x.getD i 0).isLt
  have := l 0; have := l 1; have := l 2; have := l 3; have := l 4
  simp only [e, number, show (1 : W).toNat = 1 from rfl, List.cons.injEq, and_true]
  omega

omit rt in
theorem wide_eval {f a k n} (h : a ≤ n) (l : ∀ y, (F.fn f y).length = k) (x : List W) : (wide f a k n).eval F x = F.fn f (words x (List.range a)) := by
  have S := ((wide f a k n).nodes_sat F x (by simp [wide, wfBody, Stmt.atoms, nodes, Atom.lt]; omega)).1
  have ea : seg ((wide f a k n).nodes F.fn x) 0 a = words x (List.range a) := List.map_congr_left fun i hi => by
    rw [Nat.zero_add]; exact Fn.nodes_in F _ x i (by have := List.mem_range.1 hi; show i < n; omega)
  simp only [wide, Stmt.Sat, nodes_eval] at S ea
  rw [← ea, seg_of S (l _)]; exact nodes_eval ..

omit rt in
theorem tie_sound {t f g fixed} (ht : Inlines F t) (h : tie t f g fixed = true) {x : List W} (hx : ∀ e ∈ fixed, x.getD e.1 0 = e.2) : f.eval F x = g.eval F x := by
  simp only [tie, Bool.and_eq_true, beq_iff_eq] at h
  have e : (fixArgs f.nIn fixed).map (·.val x) = (idArgs f.nIn).map (·.val x) := by
    simp only [fixArgs, idArgs, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, Word.Arg.val, Isa.Sym.catEval_whole]
    cases c : fixed.lookup i with
    | none => rfl
    | some w => exact (hx (i, w) (by obtain ⟨a, b, e, -⟩ := List.lookup_eq_some_iff.1 c; simp [e])).symm
  have := sameAt_sound ht h.2 x
  rwa [e, eval_idArgs, h.1, eval_idArgs] at this

omit rt in
theorem ors_sat : ∀ c s i a, s + c ≤ i → a.lt i → wfBody i (ors c s i a).1 = true ∧
    (Sat F σ i (ors c s i a).1 → ((ors c s i a).2.eval σ = 0 ↔ a.eval σ = 0 ∧ ∀ j < c, σ (s + j) = 0))
  | 0, _, _, _, _, _ => ⟨rfl, fun _ => by simp [ors]⟩
  | c + 1, s, i, a, h, l => by
    obtain ⟨w, r⟩ := ors_sat c (s + 1) (i + 1) (.n i) (by omega) (by simp [Atom.lt])
    refine ⟨by simp only [ors, wfBody, o, Stmt.atoms, Stmt.width, w, List.all_cons, l]; simp [Atom.lt]; omega, fun S => ?_⟩
    have e : σ i = a.eval σ ||| σ s := S.1
    rw [show (ors (c + 1) s i a).2 = (ors c (s + 1) (i + 1) (.n i)).2 from rfl, r S.2, evN, e, Nat.forall_lt_succ_left]
    simp [BitVec.or_eq_zero_iff, and_assoc, Nat.add_assoc, Nat.add_comm 1]

omit rt in
theorem any_eval (n) (x : List W) : ∃ z, (anyFn n).eval F x = [z] ∧ (z = 0 ↔ ∀ j < n, x.getD j 0 = 0) := by
  obtain ⟨w, r⟩ := ors_sat (F := F) (σ := (anyFn n).nodes F.fn x) n 0 n (k 0) (by omega) rfl
  refine ⟨_, rfl, (r ((anyFn n).nodes_sat F x w)).trans ?_⟩
  simp only [Nat.zero_add, show (k 0).eval ((anyFn n).nodes F.fn x) = 0 from rfl, true_and]
  exact forall₂_congr fun j hj => by rw [Fn.nodes_in F _ x j hj]

omit rt in
theorem choose_sat {c} : ∀ j a b i, c < i → a + j ≤ i → b + j ≤ i → wfBody i (choose c a b j) = true ∧
    (Sat F σ i (choose c a b j) → seg σ i j = if σ c = 0 then seg σ b j else seg σ a j)
  | 0, _, _, _, _, _, _ => ⟨rfl, fun _ => by simp [seg]⟩
  | j + 1, a, b, i, h1, h2, h3 => by
    obtain ⟨w, r⟩ := choose_sat (c := c) j (a + 1) (b + 1) (i + 1) (by omega) (by omega) (by omega)
    refine ⟨by simp only [choose, wfBody, Stmt.atoms, Stmt.width, w]; simp [Atom.lt]; omega, fun S => ?_⟩
    have e : σ i = if σ c = 0 then σ b else σ a := S.1
    simp only [Nat.add_comm j 1, seg_add, r S.2]
    split <;> simp_all [seg]

omit rt in
theorem seg_second (i n : ℕ) : ((seg σ i (4 * n + 1)).drop n).take n = seg σ (i + n) n := by
  rw [show 4 * n + 1 = n + (n + (2 * n + 1)) by omega, seg_add, List.drop_left' (seg_length ..), take_seg]

omit rt in
theorem stop_eval {n pass any rest} {x : List W} (l : x.length = 4 * n + 1) (lp : (F.fn pass x).length = 4 * n + 1) (lr : (F.fn rest (F.fn pass x)).length = 4 * n + 1)
    (ha : ∀ y, F.fn any y = (anyFn n).eval F y) : (stopFn n pass any rest).eval F x = F.fn rest (F.fn pass x) ∨
      (stopFn n pass any rest).eval F x = F.fn pass x ∧ ∀ i < n, (((F.fn pass x).drop n).take n).getD i 0 = 0 := by
  have c := fun σ => choose_sat (F := F) (σ := σ) (c := 4 * n + 1 + (4 * n + 1) + 1) (4 * n + 1) (4 * n + 1 + (4 * n + 1) + 2) (4 * n + 1)
    (4 * n + 1 + (4 * n + 1) + 2 + (4 * n + 1)) (by omega) (by omega) (by omega)
  obtain ⟨σ, s, e, r⟩ := opened (F := F) (stopFn n pass any rest) x (by
    have := (c fun _ => 0).1
    simp only [stopFn, List.cons_append, List.nil_append, wfBody, Stmt.atoms, Stmt.width, Bool.and_eq_true]
    refine ⟨nodes_lt (by omega), nodes_lt (by omega), by simp [Atom.lt, k], nodes_lt (by omega), ?_⟩
    simpa only [Nat.add_assoc, Nat.reduceAdd] using this) l
  rw [r]; clear r
  simp only [stopFn, List.cons_append, List.nil_append, Sat, Stmt.Sat, Stmt.width, nodes_eval] at s e ⊢
  obtain ⟨s1, s2, s3, s4, s5⟩ := s
  rw [← e] at s1
  have a := seg_of s1 lp
  rw [← a] at s4
  have b := seg_of s4 lr
  rw [(c σ).2 (by simpa only [Nat.add_assoc, Nat.reduceAdd] using s5)]
  obtain ⟨z, ez, hz⟩ := any_eval (F := F) n (seg σ (4 * n + 1 + n) n)
  have s2 : σ (4 * n + 1 + (4 * n + 1)) = z := by simpa [ha, ez] using s2 0 (by omega)
  have s3 : σ (4 * n + 1 + (4 * n + 1) + 1) = if σ (4 * n + 1 + (4 * n + 1)) = 0 then 0 else 1 := s3
  by_cases h : z = 0
  · exact .inr ⟨by rw [if_pos (by rw [s3, s2, if_pos h]), a], by rw [a, seg_second]; exact hz.1 h⟩
  · exact .inl (by rw [if_neg (by rw [s3, s2, if_neg h]; decide), b])

omit rt in
theorem zero_long {n l v} (h : Long n l v) (z : ∀ i < n, l.getD i 0 = 0) : v = 0 := by
  rw [← h.val, num_congr (v' := fun _ => 0) (s' := 0) fun k hk => by rw [Nat.zero_add, sAt, z k hk]; rfl]
  clear h z; induction n <;> simp [num, *]

omit rt in
theorem block_inverts {s : Cert.Inv.Shape} {b c N scale bits ex md en lv rd} (H : Parts s F (b + 2) ex md (b + 3) en lv rd) (ok : numbersOk s scale N bits) [_root_.Fact s.m.Prime]
    (ha : ∀ y, F.fn (b + 4) y = (anyFn s.n).eval F y) (B : Part F c (block b c s.n N s.m scale ex md en lv rd)) {i} (hi : i = c + 4 ∨ i = c + 6 + N) :
    (∀ x, (F.fn i x).length = 9) ∧ ∀ x, x.length = 9 → number x < s.m → number (F.fn i x) = ((scale : ZMod s.m) / number x).val := by
  have h0 := B 0 _ rfl; have h1 := B 1 _ rfl; have h2 := B 2 _ rfl; have h3 := B 3 _ rfl; have h4 := B 4 _ rfl
  have S := B.right.left
  have h5 := B.right.right 0 _ rfl
  simp only [stops, List.length_cons, List.length_nil, List.length_map, List.length_range, Nat.add_zero, Nat.zero_add, Nat.reduceAdd] at S h5 h0
  have o := ok
  simp only [numbersOk, Bool.and_eq_true, decide_eq_true_eq] at o
  rcases hi with rfl | rfl
  · exact ⟨fun x => by rw [h4]; simp [Fn.eval, inverseFn, nodes], fun x l hx => h4 x ▸ H.inverts ok h0 h1 h2 h3 l hx⟩
  rw [show c + 6 + N = c + 5 + (N + 1) by omega]
  refine ⟨fun x => by rw [h5]; simp [Fn.eval, inverseFn, nodes], fun x l hx => ?_⟩
  have key : ∀ j i y, i + j = N → At s (number x) (64 * scale % s.m) i y → Ended s (number x) (64 * scale % s.m) N (F.fn (c + 5 + j) y) := fun j => by
    induction j with
    | zero => exact fun i y e r => by rw [S 0 _ rfl, SmallBase.Words.Modulus.id_eval r.length]; exact ⟨i, by omega, r, .inl e⟩
    | succ j ih =>
      intro i y e r
      have a := H.pass o.1.1.1.1.1 (by omega) (by omega) (show i < 31 by omega) r
      rw [← h1] at a
      have z := ih (i + 1) _ (by omega) a
      rw [S (j + 1) (stopFn s.n (c + 1) (b + 4) (c + 5 + j)) (by simp [show j < N by omega])]
      rcases stop_eval r.length a.length (by obtain ⟨_, _, t, _⟩ := z; exact t.length) ha with q | ⟨q, g0⟩ <;> rw [q]
      · exact z
      · refine ⟨i + 1, by omega, a, .inr ?_⟩
        obtain ⟨f, g, d, e, _, _, ey, lf, lg, -⟩ := a
        rw [ey, List.append_assoc, List.append_assoc, List.drop_left' lf.len, List.take_left' lg.len] at g0
        exact zero_long lg g0
  have a := H.start ok l hx
  rw [← h0] at a
  have z := key N 0 _ (by omega) a
  rw [h5, inverse_eval l a.length (by obtain ⟨_, _, t, _⟩ := z; exact t.length) (fun y => by rw [h3]; simp [Fn.eval, tailFn, nodes]), h3]
  exact H.finish ok hx z

omit rt in
theorem number_num (l : List W) : (number l : ℤ) = num 64 (uAt l) 0 l.length := by
  rw [← wsum_num 64 l _ le_rfl, List.range_eq_range', wsum_number]; simp

/-- The difference of nine words and the borrow. -/
def Subtracts (f : List W → List W) : Prop := ∀ x m : List W, x.length = 9 → m.length = 9 → ∃ z c, f (x ++ m) = z ++ [c] ∧ z.length = 9 ∧
  (c = 0 ∧ number z + number m = number x ∨ c = 1 ∧ number x < number m ∧ number z + number m = number x + 2 ^ 576)

omit rt in
theorem subtracts {f P} (h : SmallBase.Words.Modulus.diff.Holds f P) (l : ∀ y, (f y).length = 10) : Subtracts f := fun x m lx lm => by
  obtain ⟨a, e⟩ := SmallBase.Words.Modulus.diff_fact h (x ++ m)
  have l := l (x ++ m)
  generalize f (x ++ m) = y at *
  have ly : (y.take 9).length = 9 := by simp [l]
  refine ⟨y.take 9, y.getD 9 0, by rw [List.getD_eq_getElem _ _ (by omega), ← List.take_succ_eq_append_getElem, List.take_of_length_le l.le], ly, ?_⟩
  have e1 : num 64 (uAt y) 0 9 = number (y.take 9) := by rw [number_num, ly]; exact num_congr fun i hi => by simp [uAt, hi]
  have e2 : num 64 (uAt (x ++ m)) 0 9 = number x := by rw [number_num, lx]; exact num_congr fun i hi => by simp [uAt, List.getElem?_append_left (lx ▸ hi)]
  have e3 : num 64 (uAt (x ++ m)) 9 9 = number m := by rw [number_num, lm]; exact SmallBase.Words.Modulus.num_shift (.inl rfl) lx
  rw [e1, e2, e3] at e
  have := number_lt (y.take 9); rw [ly] at this
  simp only [uAt] at a e
  rcases Nat.eq_zero_or_pos (y.getD 9 0).toNat with c | c
  · exact .inl ⟨BitVec.eq_of_toNat_eq c, by omega⟩
  · exact .inr ⟨BitVec.eq_of_toNat_eq (show _ = 1 by omega), by omega, by omega⟩

omit rt in
theorem mask_reduces {m sub : ℕ} (h : Subtracts (F.fn sub)) (km : number (constWords 64 9 m) = m) (y : List W) : ((maskFn m sub).eval F y).length = 9 ∧
    (y.length = 9 → number y < 2 * m → number ((maskFn m sub).eval F y) = number y % m) := by
  refine ⟨by simp [Fn.eval, maskFn], fun l lt => ?_⟩
  obtain ⟨z, c, e, lz, r⟩ := h y (constWords 64 9 m) l (by simp)
  have := SmallBase.Words.Modulus.mask_eval l lz e
  rw [km] at r
  rcases r with ⟨c, r⟩ | ⟨c, r, -⟩
  · rw [this.1 c, ← r, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [this.2 c, Nat.mod_eq_of_lt r]

omit rt in
theorem column_eq (f v g i : W) : ((f <<< 30 - v * g) * i) <<< 32 = ((f - v <<< 31) * (i <<< 30) - v * (g * i)) <<< 32 := by
  have z : BitVec.twoPow 64 31 * BitVec.twoPow 64 30 * BitVec.twoPow 64 32 = 0 := by decide
  simp only [BitVec.shiftLeft_eq_mul_twoPow]
  generalize BitVec.twoPow 64 31 = a at *; generalize BitVec.twoPow 64 30 = b at *; generalize BitVec.twoPow 64 32 = c at *
  have : v * i * (a * b * c) = 0 := by rw [z]; exact BitVec.mul_zero
  simp only [BitVec.sub_eq_add_neg, BitVec.add_mul, BitVec.neg_mul]
  rw [show v * a * (i * b) * c = v * i * (a * b * c) by ac_rfl, this, show f * b * i * c = f * (i * b) * c by ac_rfl, show v * g * i * c = v * (g * i) * c by ac_rfl]
  simp

omit rt in
theorem group_eval {s} (hs : ∀ a g c, F.fn s [a, g, c] = [(Nat.repeat halvedStep 30 ⟨a, g, c⟩).a, (Nat.repeat halvedStep 30 ⟨a, g, c⟩).g,
    (Nat.repeat halvedStep 30 ⟨a, g, c⟩).c]) (f g t : W) : (groupFn s).eval F [f, g, t] =
      let A := halvedGroup 30 (f &&& word (2 ^ 30 - 1)) (g &&& word (2 ^ 30 - 1)) t 0 0
      [A.2.u, A.2.v, A.2.q, A.2.r, A.1] := by
  obtain ⟨σ, s, e, r⟩ := opened (F := F) (groupFn s) [f, g, t] (by rfl) rfl
  rw [r]; clear r
  simp only [groupFn, newton, column, o, k, SmallBase.Words.Modulus.o, SmallBase.Words.Modulus.k, List.cons_append, List.nil_append, Sat, Stmt.Sat, Stmt.width, evC, evN, List.map_cons, List.map_nil,
    hs, Nat.reduceAdd, Op.eval, seg, List.range, List.range.loop, List.cons.injEq] at s e ⊢
  obtain ⟨rfl, rfl, rfl, -⟩ := e
  obtain ⟨h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h21, h22, h23, h24, h25, h26,
    h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, -⟩ := s
  have a := h18 0 (by omega); have b := h18 1 (by omega); have c := h18 2 (by omega)
  have i : σ 15 = inv40 (σ 3) := by rw [h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5]; rfl
  have w : halvedInit 30 (σ 3) (σ 4) (σ 2) = ⟨σ 16, σ 17, σ 2⟩ := by rw [h16, h17]; rfl
  change σ 3 = σ 0 &&& word (2 ^ 30 - 1) at h3
  change σ 4 = σ 1 &&& word (2 ^ 30 - 1) at h4
  simp only [← h3, ← h4, halvedGroup, w, ← i, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero, Nat.reduceAdd] at a b c ⊢
  rw [← a, ← b, ← c]
  have v : σ 22 = sar (σ 18 + word (2 ^ (30 - 1))) 30 := by rw [h22, h21]; rfl
  have z : σ 24 = sar (σ 19 + word (2 ^ 30)) (30 + 1) := by rw [h24, h23]; rfl
  simp only [halvedFinish, ← v, ← z, List.cons.injEq, and_true, true_and]
  constructor
  · rw [h32, h31, h30, h29, h28, h27, h26, h25]; exact congrArg (sar · 32) (column_eq ..)
  · rw [h38, h37, h36, h35, h34, h33]; exact congrArg (sar · 32) (column_eq ..)

omit rt in
theorem group_part {b n p q sub front w} (B : Part F b (head b n p q sub front w)) (f g t) : F.fn (b + 2) [f, g, t] =
    let A := halvedGroup 30 (f &&& word (2 ^ 30 - 1)) (g &&& word (2 ^ 30 - 1)) t 0 0; [A.2.u, A.2.v, A.2.q, A.2.r, A.1] := by
  rw [B 2 _ rfl]
  refine group_eval (fun a g c => ?_) f g t
  rw [B 1 _ rfl]
  exact repeat_keeps (fun i x => x = [(Nat.repeat halvedStep i ⟨a, g, c⟩).a, (Nat.repeat halvedStep i ⟨a, g, c⟩).g, (Nat.repeat halvedStep i ⟨a, g, c⟩).c])
    (fun _ _ e => e ▸ rfl) (fun i x _ e => by rw [e, show F.fn b _ = _ from B 0 _ rfl _, SmallBase.Words.Modulus.step_eval]; rfl) rfl

omit rt in
theorem sign_eval (f : W) : signFn.eval F [f] = [(1 - (f &&& 2)) <<< 54] := by
  simp [signFn, o, k, Fn.eval, Fn.nodes, Stmt.exec, Atom.eval, Op.eval, List.range, List.range.loop]

omit rt in
theorem status_eval : statusFn.eval F [0] = [1] ∧ statusFn.eval F [-1] = [0] := by
  constructor <;> simp [statusFn, o, k, Fn.eval, Fn.nodes, Stmt.exec, Atom.eval, Op.eval, catEval, catNat, List.range, List.range.loop]

omit rt in
theorem any_zero {a : List W} (l : a.length = 9) : ∃ w, (anyFn 9).eval F a = [w] ∧ (w = 0 ↔ number a = 0) := by
  obtain ⟨w, ew, hw⟩ := any_eval (F := F) 9 a
  refine ⟨w, ew, ?_⟩
  rw [hw, number_eq_zero]
  exact ⟨fun h x hx => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; simpa [hi] using h i (l ▸ hi), fun h j hj => h _ (by simp [l ▸ hj])⟩

omit rt in
theorem range_eval {m sub any : ℕ} (h : Subtracts (F.fn sub)) (km : number (constWords 64 9 m) = m) (ha : ∀ y, F.fn any y = (anyFn 9).eval F y) {a : List W} (l : a.length = 9) :
    (rangeFn m sub any).eval F a = [if 0 < number a ∧ number a < m then 1 else 0] := by
  obtain ⟨σ, s, e, r⟩ := opened (F := F) (rangeFn m sub any) a (by rfl) l
  rw [r]; clear r
  simp only [rangeFn, o, k, List.map, Sat, Stmt.Sat, Stmt.width, evC, evN, Nat.reduceAdd, Op.eval, List.map_append, nodes_eval, SmallBase.Words.Modulus.consts_words] at s e ⊢
  obtain ⟨s1, s2, h20, h21, h22, h23, -⟩ := s
  rw [← e] at s1 s2
  obtain ⟨z, c, ec, lz, r⟩ := h a (constWords 64 9 m) l (by simp)
  obtain ⟨w, ew, z0⟩ := any_zero (F := F) l
  have s1 : σ 18 = c := by have := s1 9 (by omega); rwa [ec, List.getD_append_right _ _ _ _ lz.le, lz] at this
  have s2 : σ 19 = w := by simpa [ha, ew] using s2 0 (by omega)
  have top : (w ||| 0 - w) >>> 63 = if w = 0 then 0 else 1 := by
    split
    · rename_i c; rw [c]; decide
    · have : w.toNat ≠ 0 := fun c => ‹¬ _› (BitVec.eq_of_toNat_eq c)
      have lt := w.isLt
      apply BitVec.eq_of_toNat_eq
      have up := (w ||| 0 - w).isLt
      have a : w.toNat ≤ (w ||| 0 - w).toNat := by rw [BitVec.toNat_or]; exact Nat.left_le_or
      have b : (0 - w).toNat ≤ (w ||| 0 - w).toNat := by rw [BitVec.toNat_or]; exact Nat.right_le_or
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      generalize (w ||| 0 - w).toNat = u at *
      rw [BitVec.toNat_sub] at b
      simp at b ⊢; omega
  rw [h23, h22, h21, h20, s1, s2, km] at *
  erw [top]
  rcases r with ⟨rfl, r⟩ | ⟨rfl, r, -⟩
  · rw [if_neg (show ¬ (0 < number a ∧ number a < m) by omega)]; simp
  · by_cases c : w = 0
    · rw [if_pos c, if_neg (by have := z0.1 c; omega)]; simp
    · rw [if_neg c, if_pos ⟨Nat.pos_of_ne_zero (mt z0.2 c), r⟩]; simp

omit rt in
theorem check_eval {range : ℕ} {c : Prop} [Decidable c] (ok : W) {a : List W} (l : a.length = 9) (h : F.fn range a = [if c then 1 else 0]) :
    (checkFn range).eval F (ok :: a) = [if c then ok else 0] := by
  obtain ⟨σ, s, e, r⟩ := opened (F := F) (checkFn range) (ok :: a) (by rfl) (by simp [l, checkFn])
  rw [r]; clear r
  simp only [checkFn, o, k, List.map, Sat, Stmt.Sat, Stmt.width, evC, evN, Nat.reduceAdd, Op.eval, nodes_eval] at s e ⊢
  rw [show 10 = 1 + 9 from rfl, seg_add] at e
  obtain ⟨e0, e1⟩ := List.cons.inj e
  obtain ⟨s1, h11, h12, -⟩ := s
  rw [show seg σ 1 9 = a from e1.symm, h] at s1
  rw [h12, h11, show σ 10 = _ from s1 0 (by omega), show σ 0 = ok from e0.symm]
  split <;> simp [SmallBase.Words.Modulus.and_ones]

omit rt in
theorem zero_eval {any : ℕ} (ha : ∀ y, F.fn any y = (anyFn 9).eval F y) {a : List W} (l : a.length = 9) : (zeroFn any).eval F a = [if number a = 0 then 1 else 0] := by
  obtain ⟨σ, s, e, r⟩ := opened (F := F) (zeroFn any) a (by rfl) l
  rw [r]; clear r
  simp only [zeroFn, o, k, List.map, Sat, Stmt.Sat, Stmt.width, evC, evN, Nat.reduceAdd, Op.eval, nodes_eval] at s e ⊢
  obtain ⟨w, ew, z0⟩ := any_zero (F := F) l
  obtain ⟨s1, h10, -⟩ := s
  rw [← e, ha, ew] at s1
  obtain rfl : σ 9 = w := s1 0 (by omega)
  simp only [h10, ← z0]
  by_cases c : σ 9 = 0 <;> simp_all [W.ofBool]

end NistP.Small.Text
