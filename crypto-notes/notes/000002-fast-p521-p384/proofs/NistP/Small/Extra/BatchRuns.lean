import NistP.Small.Extra.Batch
/-! # What the runs of a batch give -/
namespace NistP.Small.Batch
open Classical NistP.SmallBase Expect Expect.Batch Finset
open NistP.SmallBase.Trace (real RTree)
variable [Routines] {C : Curve} {R : C.S} {K : Consts} {ι : ℕ → List ℕ}
local notation "S" => real C.p (ideal C R) ι
local notation "D" => ideal C R
set_option exponentiation.threshold 600

/-- Points as the results show them -/
def listed (l : List (C.F × C.F)) : List (List ℕ) := l.flatMap fun q => [[q.1.val], [q.2.val]]
/-- The inputs from a on are the pairs l. -/
def Pairs (ι : ℕ → List ℕ) (a : ℕ) (l : List (C.F × C.F)) : Prop := ∀ j (h : j < l.length), Paired ι (a + 2 * j) l[j]
/-- The inputs from 100 on are n strings, with the numbers x. -/
def Read (C : Curve) (ι : ℕ → List ℕ) (n : ℕ) (x : ℕ → ℕ) : Prop := ∀ j < n, ∃ b : Bytes, ι (100 + j) = values b ∧ b.length = C.bytes ∧ beNat b = x j
/-- The coordinates of n points -/
def coords (C : Curve) (x : ℕ → ℕ) (n : ℕ) : List (C.F × C.F) := (List.range n).map fun j => (x (2 * j), x (2 * j + 1))

/-- What the runs promise, by the numbers of tree -/
def Says (C : Curve) (K : Consts) (ι : ℕ → List ℕ) (i : ℕ) (r : List (List ℕ)) : Prop :=
  let (g, k) := (K.bits / 128, stripOf K.bits)
  match i with
  | 0 => ∀ x, C.bytes ≤ 71 → Read C ι 6 x → r = [[if (∀ j < 4, x j < C.p) ∧ x 4 < C.n ∧ x 5 < C.n then 0 else 1], [x 0 + 1], [x 1 + 1]]
  | 1 => ∀ x (z : Bytes) (a b u c l : ℕ), l ≤ 200 → Read C ι 6 x → x 4 < C.n → x 5 < C.n → ι 1 = values z → 16 ≤ z.length → ι 11 = [a] → ι 12 = [b] → a < C.n → b < C.n → ι 13 = [C.n + 1 - 2 ^ l] →
      ι 14 = [u] → u < C.n ∧ 2 * (u : C.S) = 2 ^ c * K.rr →
      ∃ a' b', a' < C.n ∧ b' < C.n ∧ 2 * (a' : C.S) = 2 * a - weightAt c l (beNat (z.take 16)) * x 5 ∧ 2 * (b' : C.S) = 2 * b - weightAt c l (beNat (z.take 16)) * x 4 ∧ r = [[0], [a'], [b']]
  | 2 => r = [0] :: listed (C := C) [(0, 1), (0, 1), (1, 1)]
  | 3 => ∀ x (v : C.F × C.F), g ∈ [3, 4] → Read C ι (14 * g) x → (∀ j < 14 * g, x j < C.p) → ι 13 = [K.b] → Paired ι 30 v →
      ∃ (off z : C.F) (hs : List (C.F × C.F)), hs.length = 12 * g ∧ (off = 0 ↔ v.1 = 0 ∧ ∀ p ∈ coords C x (7 * g), p.2 ^ 2 = Curve.rhs p.1) ∧
        (∀ T, Plain T (7 * g) (coords C x (7 * g)) → z ≠ 0 → Headed g T hs) ∧ r = [0] :: listed ((off, v.2 * z) :: hs)
  | 7 => ∀ a b, ι 10 = [a] → ι 11 = [b] → r = [0] :: ((List.range 48).map (digitAt 48 0 6 a) ++ (List.range (k - 48)).map (digitAt (k - 48) 0 6 b)).map ([·])
  | 8 => ∀ (met : C.F) (p q : List (C.F × C.F)), ι 31 = [met.val] → p.length = k → q.length = k → Pairs ι 1000 p → Pairs ι 2000 q → ∃ (z : C.F) (l : List (C.F × C.F)), l.length = k ∧
      (∀ f g : ℕ → C.Point, Plain f k p → Plain g k q → z ≠ 0 → Plain (fun j => f j + g j) k l) ∧ r = [0] :: [(met * z).val] :: listed l
  | 9 => ∀ (v : C.F × C.F) (E : C.F) (l : List (C.F × C.F)), Paired ι 20 v → Paired ι 22 (E ^ 2, E ^ 3) → l.length = k → Pairs ι 1000 l →
      ∃ v' E', (∀ (A : C.Point) f, Arrived A E v → Plain f k l → Arrived (climb f k A) E' v') ∧ r = [0] :: listed [v', (E' ^ 2, E' ^ 3)]
  | 10 => ∀ v : C.F × C.F, Paired ι 30 v → r = [0] :: listed [v]
  | 11 => ∀ a b, ι 10 = [a] → ι 11 = [b] → a + b < 2 ^ 576 → r = [0] :: shown (beBytes C.bytes (a + b))
  | _ => ∀ (met : C.F) (hs : List (C.F × C.F)), g ∈ [3, 4] → k * (i - 4) < 64 * g → ι 31 = [met.val] → hs.length = 12 * g → Pairs ι 1000 hs → let n := min k (64 * g - k * (i - 4))
      ∃ (z : C.F) (l : List (C.F × C.F)), l.length = n ∧ (∀ T, Headed g T hs → z ≠ 0 → Plain (fun j => entryAt T (k * (i - 4) + j)) n l) ∧ r = [0] :: [(met * z).val] :: listed l

theorem done_real : done (S) = [0] := fine_status
theorem pairs_real {a n} {l : List (C.F × C.F)} (h : Pairs ι a l) (e : l.length = n) : pairs (S) a n = l :=
  List.ext_getElem (by simp [pairs, e]) fun j _ hj => by simp only [pairs, List.getElem_map, List.getElem_range, pair_real (h j hj)]

variable (k : K.Of C R)
include k

theorem Read.load {n x} (h : Read C ι n x) {j} (hj : j < n) : load (S) K (100 + j) = [x j] := by
  obtain ⟨b, e, l, v⟩ := h j hj
  rw [← v]; exact load_real e (k.size ▸ l)

theorem inverting_real (z) : ∀ x ∈ inverting (S) K z, (D).pre x.1 x.2 := by
  rw [inverting, inverse_real k.p]
  exact List.forall_mem_cons.2 ⟨⟨.inr k.p, (ZMod.val_lt _).trans_eq k.p.symm⟩, List.forall_mem_singleton.2 (ZMod.val_lt _)⟩

theorem sums_real {m} {met : C.F} (e : ι 31 = [met.val]) {p q : List (C.F × C.F)} (lp : p.length = 8 * (m + 1)) (lq : q.length = 8 * (m + 1)) : ∃ (z : C.F) (l : List (C.F × C.F)), l.length = 8 * (m + 1) ∧
    (∀ f g : ℕ → C.Point, Plain f (8 * (m + 1)) p → Plain g (8 * (m + 1)) q → z ≠ 0 → Plain (fun j => f j + g j) (8 * (m + 1)) l) ∧ (sums (S) K (p.zip q)).Holds (D) ([0] :: [(met * z).val] :: listed l) := by
  refine ⟨_, _, ?_, fun f g a b z => row_spec two_ne (by decide) a b (inv_ne_zero z), List.forall_mem_append.2 ⟨fine_real, inverting_real k _⟩, ?_⟩
  · simp [Ops.row, Ops.inverses, Ops.gaps, lp, lq]
  · simp only [inverse_real k.p, set_real, inp_real, e, cast_real, ZMod.natCast_zmod_val, done_real]; rfl

/-- STATUS: the trees give what the runs promise. -/
theorem tree_real (i) {r} (t : ∀ v, (tree (S) K i).Holds (D) v → r = v) : Says C K ι i r := by
  have : NeZero C.n := ⟨C.n_prime.ne_zero⟩
  obtain ⟨m, e, lt⟩ : ∃ m, stripOf K.bits = 8 * (m + 1) ∧ m < 12 := by unfold stripOf; split; exacts [⟨10, rfl, by decide⟩, ⟨11, rfl, by decide⟩]
  have sm := k.small.1
  have pn := C.p_lt_two_n
  unfold Says
  dsimp only
  rw [e]
  split <;> simp only [tree, e] at t
  · intro x few h
    have nx (j) (hj : j < 6) : next (S) (load (S) K (100 + j)) = [x j + 1] := by
      obtain ⟨b, -, l, v⟩ := h j hj
      have : x j < 2 ^ 568 := v ▸ (beNat_lt b).trans_le (by rw [l]; exact (Nat.pow_le_pow_right (by decide) few).trans (by decide))
      rw [h.load k hj, next, num_real, add_real, Nat.mod_eq_of_lt (by omega)]
    have nn (a) (ha : a < 2 * C.n) : next (S) [a] = [a + 1] := by rw [next, num_real, add_real, Nat.mod_eq_of_lt (by omega)]
    have ck (o a b) : f (S) "check" [[o], [a + 1], [b + 1]] = [if a < b then o else 0] := congrArg ([·]) (if_congr (by simp) rfl rfl)
    have rg : ranged (S) K 6 = [if (∀ j < 4, x j < C.p) ∧ x 4 < C.n ∧ x 5 < C.n then ones else 0] := by
      simp only [ranged, Nat.reduceSub, Nat.reduceLT, if_true, if_false, num_real, k.n, k.p, nx 0 (by decide), nx 1 (by decide), nx 2 (by decide), nx 3 (by decide), nx 4 (by decide), nx 5 (by decide),
        nn C.p pn, nn C.n (by have := C.n_prime.pos; omega), all_real, ck, ← ite_and, Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, true_and, and_assoc]
    refine t _ ⟨by simp only [rg, List.forall_mem_singleton, pre_status]; split <;> simp, ?_⟩
    rw [rg, nx 0 (by decide), nx 1 (by decide), status_real]
    by_cases c : (∀ j < 4, x j < C.p) ∧ x 4 < C.n ∧ x 5 < C.n
    · rw [if_pos c, if_pos c]; rfl
    · rw [if_neg c, if_neg c]; rfl
  · intro x z a b u c l hl h sn hn e1 l1 ea eb an bn e3 eu hu
    have big : 2 ^ 210 < C.n := by
      have := C.n_lower; have := C.bits_large
      have : 2 ^ 255 ≤ 2 ^ (C.bits - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have rl : beNat (z.take 16) < 2 ^ 128 := by simpa [l1] using beNat_lt (z.take 16)
    have t1 : bytes' (S) 1 16 = [beNat (z.take 16)] := by
      rw [← load_real (R := R) (K := { K with size := 16 }) (ι := fun _ => values (z.take 16)) (h := 1) rfl (by simp; omega)]
      refine congrArg (f (S) "load") (List.map_congr_left fun j hj => ?_)
      show ((ι 1).map ([·])).getD j [] = ((values (z.take 16)).map ([·])).getD j []
      simp [e1, values, List.getD_eq_getElem?_getD, List.mem_range.1 hj]
    generalize beNat (z.take 16) = y at *
    have p0 := Nat.two_pow_pos l
    have pl : 2 ^ l ≤ 2 ^ 200 := Nat.pow_le_pow_right (by decide) hl
    have w : ((y + y + (C.n + 1 - 2 ^ l) : ℕ) : C.S) = -(2 ^ l - (2 * y + 1)) := by
      rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; rw [ZMod.natCast_self]; ring
    have md (x y : ℕ) (hx : x < C.n) (hy : y < C.n) : (x + y) % 2 ^ 576 = x + y := Nat.mod_eq_of_lt (by omega)
    have lt (x : C.S) := ZMod.val_lt x
    have mn (x) := Nat.mod_lt x C.n_prime.pos
    simp only [weigh, t1, add_real, inp_real, e3, show (y + y) % 2 ^ 576 = y + y from Nat.mod_eq_of_lt (by omega), show (y + y + (C.n + 1 - 2 ^ l)) % 2 ^ 576 = y + y + (C.n + 1 - 2 ^ l) from Nat.mod_eq_of_lt (by omega),
      reduce_real, wmul_real, add_zero, Nat.reduceAdd, Nat.reduceSub, tsub_zero, ea, eb, eu, h.load k (j := 5) (by decide), h.load k (j := 4) (by decide), num_real, k.n, done_real, md _ _ an (lt _), md _ _ bn (lt _)] at t
    have R0 := k.ne
    rw [k.rr.2] at hu
    refine ⟨_, _, mn _, mn _, ?_, ?_, t _ ⟨?_, rfl⟩⟩
    · simp only [ZMod.natCast_mod, Nat.cast_add a, ZMod.natCast_zmod_val, w, weightAt]
      push_cast; field_simp
      linear_combination (-(2 ^ l - (2 * y + 1) : C.S) * x 5) * hu.2
    · simp only [ZMod.natCast_mod, Nat.cast_add b, ZMod.natCast_zmod_val, w, weightAt]
      push_cast; field_simp
      linear_combination (-(2 ^ l - (2 * y + 1) : C.S) * x 4) * hu.2
    · simp only [List.forall_mem_append, List.forall_mem_cons, pre_mul, pre_reduce, true_and, mn, hu.1, hn, sn, lt, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨⟨fine_real, by omega, by rw [two_mul]; exact Nat.add_lt_add an (lt _)⟩, by rw [two_mul]; exact Nat.add_lt_add bn (lt _)⟩
  · exact t _ ⟨List.forall_mem_append.2 ⟨fine_real, opening_real⟩, by rw [done_real]; rfl⟩
  · intro x v hg h lt eb ev
    generalize K.bits / 128 = g at *
    have ok := headsOk g hg
    have len : ∀ (L : List Level) (pool : List Signed) (st : List (C.F × C.F) × List (C.F × C.F)), Signed.sound pool L → st.1.length = pool.length →
        (L.foldl (ops C).next st).1.length = (L.foldl Signed.next pool).length := fun L => by
      induction L with
      | nil => exact fun _ _ _ h => h
      | cons x L ih =>
        intro pool st s _
        simp only [Signed.sound, Bool.and_eq_true] at s
        obtain ⟨a1, a2, -⟩ := adds_any (K := C.F) (a := -3) (b := C.b) (T := fun _ => 0) (t := 0) two_ne st.1 s.1.1 (x.pass.map ((ops C).nth st.1) ++ st.2)
        exact ih _ _ s.2 (by rw [Ops.next, List.length_append]; erw [a1, a2]; simp [Signed.next, Signed.both, two_mul, add_assoc])
    have : ((List.range (7 * g)).map fun j => (set (S) (load (S) K (100 + 2 * j)), set (S) (load (S) K (100 + (2 * j + 1))))) = coords C x (7 * g) :=
      List.map_congr_left fun j hj => by have := List.mem_range.1 hj; rw [h.load k (by omega), h.load k (by omega)]; rfl
    simp only [heads, this, inverse_real k.p, inp_real, eb, k.b, set_real, ZMod.natCast_zmod_val, done_real, pair_real ev] at t
    refine ⟨_, _, _, (List.length_map ..).trans ((len _ _ _ ok.1 (by simp [coords, Ops.twiceY, Signed.teeth])).trans ok.2.1), offAll_iff (teethOk g hg) v.1 (by simp [coords]),
      fun T hT z => heads_spec ok hT (inv_ne_zero z), t _ ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨fine_real, List.forall_mem_cons.2 ⟨ZMod.val_lt _, inverting_real k _⟩⟩, ?_⟩, rfl⟩⟩
    simp only [List.forall_mem_map, List.mem_range]
    exact fun j hj => by rw [h.load k hj]; exact lt j hj
  · intro a b ea eb
    have d (c u) : (List.range c).map ((S).call "digits" · [[c], [0], [6], [u]]) = ((List.range c).map (digitAt c 0 6 u)).map ([·]) := by
      rw [List.map_map]
      refine List.map_congr_left fun j hj => ?_
      show (((List.range c).map fun j => [digitAt c 0 6 u j]) ++ [[0], [1]]).getD j [] = _
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, List.mem_range.1 hj]
    exact t _ ⟨fine_real, by simp only [done_real, num_real, inp_real, ea, eb, d, List.map_append, List.cons_append]⟩
  · intro met p q em lp lq hp hq
    rw [row, pairs_real hp lp, pairs_real hq lq] at t
    obtain ⟨z, l, x1, x2, h⟩ := sums_real k em lp lq
    exact ⟨z, l, x1, x2, t _ h⟩
  · intro v E l h0 h2 n h
    obtain ⟨v', E', a, b⟩ := join_spec v E (l := l) (List.ne_nil_of_length_pos (by omega))
    exact ⟨v', E', n ▸ b, t _ ⟨fine_real, by rw [pair_real h0, pair_real h2, pairs_real h n, done_real, ops_real, a]; rfl⟩⟩
  · exact fun v h => t _ ⟨fine_real, by rw [pair_real h, done_real]; rfl⟩
  · intro a b ea eb lt
    simp only [stow, inp_real, ea, eb, add_real, Nat.mod_eq_of_lt lt, all_real, bytes_real, done_real, k.size] at t
    exact t _ ⟨List.forall_mem_append.2 ⟨fine_real, List.forall_mem_singleton.2 (.inr rfl)⟩, rfl⟩
  · intro met hs hg le em n h
    obtain ⟨c, ec⟩ : ∃ c, min (8 * (m + 1)) (64 * (K.bits / 128) - 8 * (m + 1) * (i - 4)) = 8 * (c + 1) := ⟨min m (8 * (K.bits / 128) - (m + 1) * (i - 4) - 1), by rw [mul_assoc] at le ⊢; omega⟩
    rw [ec] at t ⊢
    rw [entries, pairs_real h n, ← List.zip_unzip (Ops.halves ..)] at t
    obtain ⟨z, l, a, b, u⟩ := sums_real (m := c) k em (p := ((ops C).halves (K.bits / 128) (8 * (m + 1) * (i - 4)) (8 * (c + 1)) hs).unzip.1)
      (q := ((ops C).halves (K.bits / 128) (8 * (m + 1) * (i - 4)) (8 * (c + 1)) hs).unzip.2) (by simp [Ops.halves]) (by simp [Ops.halves])
    refine ⟨z, l, a, fun T hT z0 => ?_, t _ u⟩
    obtain ⟨p, q, f, f', e, x, y, s⟩ := halves_plain (headsOk _ hg) hT (first := 8 * (m + 1) * (i - 4)) (n := 8 * (c + 1)) (by omega)
    rw [e, List.unzip_zip (x.1.trans y.1.symm)] at b
    exact ⟨a, fun j hj => by beta_reduce; rw [← s j (a ▸ hj)]; exact (b f f' x y z0).2 j hj⟩

omit k in
theorem Says.congr {ι' : ℕ → List ℕ} (s : ∀ i < 5000, ι' i = ι i) {i r} (h : Says C K ι' i r) : Says C K ι i r := by
  have lt : stripOf K.bits ≤ 96 := by unfold stripOf; split <;> decide
  have P {a} {l : List (C.F × C.F)} (h : Pairs ι a l) (le : a + 2 * l.length < 5000) : Pairs ι' a l := fun j hj => ⟨(s _ (by omega)).trans (h j hj).1, (s _ (by omega)).trans (h j hj).2⟩
  have Q {a} {v : C.F × C.F} (h : Paired ι a v) (le : a < 100 := by decide) : Paired ι' a v := ⟨(s _ (by omega)).trans h.1, (s _ (by omega)).trans h.2⟩
  have U {n x} (h : Read C ι n x) (le : n < 100) : Read C ι' n x := fun j hj => by rw [s _ (by omega)]; exact h j hj
  unfold Says at h ⊢
  dsimp only at h ⊢
  split <;> simp only [s 1 (by decide), s 10 (by decide), s 11 (by decide), s 12 (by decide), s 13 (by decide), s 14 (by decide), s 31 (by decide)] at h
  · exact fun x a b => h x a (U b (by decide))
  · exact fun x z a b u c l h1 h2 => h x z a b u c l h1 (U h2 (by decide))
  · exact h
  · exact fun x v g a b c d => h x v g (U a (by simp at g; omega)) b c (Q d)
  · exact h
  · exact fun m p q a b c d e => h m p q a b c (P d (by omega)) (P e (by omega))
  · exact fun v E l a b c d => h v E l (Q a) (Q b) c (P d (by omega))
  · exact fun v a => h v (Q a)
  · exact h
  · exact fun m hs g a b c d => h m hs g a b c (P d (by simp at g; omega))

theorem promised (i) {ι' : ℕ → List ℕ} (s : ∀ i < 5000, ι' i = ι i) (r) (m : ¬ Says C K ι i r) : ∃ v, (tree (real C.p (D) ι') K i).Holds (D) v ∧ Says C K ι i v := by
  obtain ⟨v, t⟩ : ∃ v, (tree (real C.p (D) ι') K i).Holds (D) v := by
    by_contra c
    exact m (.congr s (tree_real k i fun v t => absurd ⟨v, t⟩ c))
  refine ⟨v, t, .congr s (tree_real k i fun u t' => ?_)⟩
  obtain ⟨n, w, e⟩ : ∃ n w, tree (real C.p (D) ι') K i = .ret n w := by unfold tree; dsimp only; split <;> exact ⟨_, _, rfl⟩
  rw [e] at t t'
  exact t.2.symm.trans t'.2

end NistP.Small.Batch
