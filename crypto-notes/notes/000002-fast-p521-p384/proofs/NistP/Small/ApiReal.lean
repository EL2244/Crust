import NistP.Small.ApiMap
import NistP.Small.Tables
import NistP.SmallBase.Math.Nonce
/-! # What the trees of the functions give -/
namespace NistP.Small
variable [rt : Routines]
open Classical NistP.SmallBase Expect
open NistP.SmallBase.Trace (real RTree)
set_option exponentiation.threshold 600
variable (C : Curve) (K : Consts) (ι : ℕ → List ℕ)

def At (x y : ℕ) (P : C.Point) : Prop := x < C.p ∧ y < C.p ∧ IsAff P (x : C.F) y
/-- The bytes x and y name the point P. -/
def Names (x y : Bytes) (P : C.Point) : Prop := beNat x < C.p ∧ beNat y < C.p ∧ IsAff P (beNat x : C.F) (beNat y)
def Valid (P : C.Point) (h r s : Bytes) : Prop := InRange C r ∧ InRange C s ∧ C.EcdsaValid P (Exec.bits2int C.toParams h : ℕ) (beNat r) (beNat s)

variable {C K ι} {R : C.S}
local notation "S" => real C.p (ideal C R) ι
local notation "D" => ideal C R

def laid (l : List (ℕ × List ℕ)) (rest : ℕ → List ℕ) (h : ℕ) : List ℕ := (l.lookup h).getD (rest h)
theorem with_real (l rest) : with' (S) l rest = real C.p (D) (laid l rest) := rfl
theorem vals_of {T : RTree (List ℕ)} {r} (h : T.Holds (D) r) (e : ∃ n v, T = .ret n v) : vals T = r ∧ ∀ x ∈ needs T, (D).pre x.1 x.2 := by
  obtain ⟨n, v, rfl⟩ := e; exact ⟨h.2, h.1⟩
theorem nth_real (v j) : nth (S) v j = v.getD j [0] := rfl
theorem kept_real (v j) : kept (S) v j = v.getD j [0] := rfl
theorem zero_real (a) : isZero (S) [a] = [if a = 0 then 1 else 0] := rfl
theorem fork_if {n a b r} {c : Prop} [Decidable c] (N : ∀ x ∈ n, (D).pre x.1 x.2) (y : c → RTree.Holds (D) a r) (z : ¬ c → RTree.Holds (D) b r) :
    (RTree.fork n [if c then 1 else 0] a b).Holds (D) r := ⟨N, _, rfl, by by_cases h : c <;> simp [h, y, z]⟩
theorem status_holds (n) : (status (S) n).Holds (D) [[n]] := ⟨by simp, rfl⟩

omit rt in
theorem lookup_range {β : Type} (F : ℕ → β) (a : ℕ) : ∀ (n j : ℕ), j < n → ((List.range n).map fun j => (a + j, F j)).lookup (a + j) = some (F j) := by
  intro n j h
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.lookup_append]
    by_cases c : j < n
    · simp [ih c]
    · obtain rfl : j = n := by omega
      rw [List.lookup_eq_none_iff.2 (by simp; omega)]; simp

variable (k : K.Of C R)
include k

theorem digest_real {n} {h : Bytes} (e : ι 2 = values h) (l : h.length = n) : digest (S) K n = [Exec.bits2int C.toParams h] := by
  have := load_real (R := R) (K := { K with size := n }) e l
  simp only [load] at this
  simp only [digest, this, k.bits, (Exec.bits2int_spec _ _).2, l]
  split
  · rfl
  · rw [show 8 * n - C.bits = 0 by omega]; simp

/-- The random scale that a seed gives. -/
def factorFor (on : Bool) (r : Bytes) : ℕ := 2 ^ 256 + if on then beNat (r.take 32) else 0

theorem seeded_real {on : Bool} {r : Bytes} (e : on → ι 5 = values r ∧ 32 ≤ r.length) : seeded (S) on = [factorFor on r] ∧ 0 < factorFor on r ∧ factorFor on r < C.p := by
  have sm := k.small
  have lt : beNat (r.take 32) < 2 ^ 256 := (beNat_lt _).trans_le (by rw [show 2 ^ 256 = 256 ^ 32 by norm_num]; exact Nat.pow_le_pow_right (by decide) (by simp))
  refine ⟨?_, Nat.add_pos_left (Nat.two_pow_pos _) _, by unfold factorFor; split <;> omega⟩
  cases on
  · simp only [seeded, factorFor, num_real, Bool.false_eq_true, if_false, Nat.add_zero]
  obtain ⟨e, l⟩ := e rfl
  have := load_real (R := R) (K := { K with size := 32 }) (ι := fun _ => values (r.take 32)) (h := 5) rfl (by simp; omega)
  have q : (List.range 32).map ((S).call "items" · [(S).inp 5]) = (List.range 32).map ((real C.p (D) fun _ => values (r.take 32)).call "items" · [(real C.p (D) fun _ => values (r.take 32)).inp 5]) :=
    List.map_congr_left fun j hj => by
      show ((ι 5).map ([·])).getD j [] = ((values (r.take 32)).map ([·])).getD j []
      simp [e, values, List.getD_eq_getElem?_getD, List.mem_range.1 hj]
  simp only [seeded, if_true, q]
  have m (a) : f (S) "mark" [[a]] = [a % 2 ^ 256 + 2 ^ 256 + a / 2 ^ 320 * 2 ^ 320] := rfl
  have u : f (S) "load" ((List.range 32).map ((real C.p (D) fun _ => values (r.take 32)).call "items" · [(real C.p (D) fun _ => values (r.take 32)).inp 5])) = [beNat (r.take 32)] := this
  rw [u, m, factorFor, if_pos rfl, Nat.mod_eq_of_lt lt, Nat.div_eq_of_lt (lt.trans (Nat.pow_lt_pow_right (by decide) (by decide))), Nat.zero_mul, Nat.add_zero, Nat.add_comm]

theorem pointAt_real {seed : Bool} {sd : Bytes} (es : seed → ι 5 = values sd ∧ 32 ≤ sd.length) (w : Writable (K.shape 2) true) {x y : ℕ}
    {bad go} {Q : List (List ℕ) → Prop} (hb : (¬ ∃ P, At C x y P) → ∃ r, RTree.Holds (D) bad r ∧ Q r)
    (hg : ∀ P tables, At C x y P → (∀ l rest, (∀ a ∈ l, a.1 < 24) → HasComb K 2 (laid (l ++ tables) rest) P) → (∀ a ∈ tables, 24 ≤ a.1 ∧ a.1 < 1000) → ∃ r, RTree.Holds (D) (go tables) r ∧ Q r) :
    ∃ r, (pointAt (S) K [x] [y] seed bad go).Holds (D) r ∧ Q r := by
  obtain ⟨sr, fr⟩ := seeded_real (R := R) k es
  simp only [pointAt, sr, num_real, k.p, with_real, show ∀ a b, f (S) "below" [[a], [b]] = [if a < b then 1 else 0] from fun _ _ => rfl]
  by_cases hx : x < C.p; swap
  · obtain ⟨r, a, b⟩ := hb fun ⟨_, h⟩ => hx h.1
    exact ⟨r, fork_if (by simp) (fun c => absurd c hx) fun _ => a, b⟩
  by_cases hy : y < C.p; swap
  · obtain ⟨r, a, b⟩ := hb fun ⟨_, h⟩ => hy h.2.1
    exact ⟨r, fork_if (by simp) (fun _ => fork_if (by simp) (fun c => absurd c hy) fun _ => a) fun c => absurd hx c, b⟩
  obtain ⟨σ, η, t, H, ct, en⟩ := curveTest_real (R := R) (K := K) (ι := laid [(10, [x]), (11, [y]), (13, [K.b])] (S).inp) hx hy rfl rfl (congrArg ([·]) k.b)
  obtain ⟨v, n⟩ := vals_of ct ⟨_, _, rfl⟩
  rw [v, nth_real]
  have four : (4 : C.F) ≠ 0 := by rw [show (4 : C.F) = 2 * 2 by norm_num]; exact mul_ne_zero two_ne two_ne
  simp only [List.getD_cons_succ, List.getD_cons_zero, zero_real, ZMod.val_eq_zero, offBy, mul_eq_zero, four, false_or, sub_eq_zero]
  by_cases on : (y : C.F) ^ 2 = x ^ 3 + -3 * x + C.b; swap
  · obtain ⟨r, a, b⟩ := hb fun ⟨_, h⟩ => on h.2.2.eqn
    exact ⟨r, fork_if (by simp) (fun _ => fork_if (by simp) (fun _ => fork_if n (fun c => absurd c on) fun _ => a) fun c => absurd hy c) fun c => absurd hx c, b⟩
  obtain ⟨P, hP⟩ := Curve.exists_isAff_of_eqn on
  generalize hl : ((12, [factorFor seed sd]) :: _ : List (ℕ × List ℕ)) = L
  obtain ⟨Z, _, Z0, ⟨l, hl, rfl⟩, c⟩ := onceComb_real (ι := laid L (S).inp) k w hP.ne_zero (en P hP) (hl ▸ ⟨rfl, rfl⟩) (hl ▸ ⟨rfl, rfl⟩) fun _ => ⟨_, hl ▸ rfl, fr⟩
  obtain ⟨v, n'⟩ := vals_of c ⟨_, _, rfl⟩
  rw [v]
  generalize ht : ((26, _) :: _ : List (ℕ × List ℕ)) = T
  obtain ⟨r, a, b⟩ := hg P T ⟨hx, hy, hP⟩ (fun p rest hp => by
    have skip (h) (c : 24 ≤ h) : laid (p ++ T) rest h = laid T rest h := by
      rw [laid, List.lookup_append, List.lookup_eq_none_iff.2 fun a ha => by have := hp a ha; simp; omega]; rfl
    have six : sixPlaces.length = 32 ∧ ∀ e < 32, e ∈ sixPlaces := by decide +kernel
    have len : l.length = 33 := by simpa [places, six.1] using hl.length_eq.symm
    have tab (h) (hh : h < 2) : f (S) "table" ((List.range 32).map fun e => nth (S) ([0] :: listed (l ++ [(Z ^ 2, Z ^ 3)])) (1 + (2 * sixPlaces.idxOf e + h))) =
        halfOf (K.shape 2) true ([0] :: listed (l ++ [(Z ^ 2, Z ^ 3)])) 0 h := by
      have fl (F : ℕ → ℕ) : f (S) "table" ((List.range 32).map fun e => [F e]) = (List.range 32).map F := by
        show List.flatten _ = _
        generalize List.range 32 = L; induction L <;> simp [*]
      simp only [halfOf, Shape.first, w.1, w.2, zero_ne_one, if_false]
      refine Eq.trans ?_ (fl _)
      refine congrArg _ (List.map_congr_left fun e he => ?_)
      have m := six.2 e (List.mem_range.1 he)
      have := listed_at l [(Z ^ 2, Z ^ 3)] _ ((List.idxOf_lt_length_of_mem m).trans (by omega))
      have ix : ∀ e < 32, (places (K.shape 2) true ++ [(1, 0)]).idxOf (0, e) = sixPlaces.idxOf e := by simp only [places, if_true]; decide +kernel
      rw [ix e (List.mem_range.1 he)]
      interval_cases h <;> simp [nth_real, add_comm 1, this]
    refine Written.once k w ⟨Z, _, Z0, by simp, ⟨l, hl, rfl⟩, rfl⟩ ?_ ?_
    · rw [skip _ (by decide), skip _ (by decide), ← ht]; exact ⟨tab 0 (by decide), tab 1 (by decide)⟩
    · rw [skip _ (by decide), skip _ (by decide), skip _ (by decide), skip _ (by decide), ← ht]
      have e : ([0] :: listed (l ++ [(Z ^ 2, Z ^ 3)])).length = 69 := by simp [length_listed, len]
      simp only [if_true, beq_self_eq_true]
      generalize [0] :: listed _ = r at e ⊢
      refine List.ext_getElem (by simp [e]) fun i h _ => ?_
      simp only [List.length_cons, List.length_nil] at h
      interval_cases i <;> simp [laid, List.lookup, kept_real, e]) (by simp [← ht])
  refine ⟨r, fork_if (by simp) (fun _ => fork_if (by simp) (fun _ => fork_if n (fun _ => ?_) fun c => absurd on c) fun c => absurd hy c) fun c => absurd hx c, b⟩
  revert a
  cases go _
  exacts [fun a => ⟨List.forall_mem_append.2 ⟨n', a.1⟩, a.2⟩, fun a => ⟨List.forall_mem_append.2 ⟨n', a.1⟩, a.2⟩, id]

theorem point_real {seed : Bool} {sd : Bytes} (es : seed → ι 5 = values sd ∧ 32 ≤ sd.length) (w : Writable (K.shape 2) true) {x y : Bytes} (ex : ι 3 = values x) (ey : ι 4 = values y) (lx : x.length = C.bytes) (ly : y.length = C.bytes)
    {bad go} {Q : List (List ℕ) → Prop} (hb : (¬ ∃ P, Names C x y P) → ∃ r, RTree.Holds (D) bad r ∧ Q r)
    (hg : ∀ P tables, Names C x y P → (∀ l rest, (∀ a ∈ l, a.1 < 24) → HasComb K 2 (laid (l ++ tables) rest) P) → (∀ a ∈ tables, 24 ≤ a.1 ∧ a.1 < 1000) → ∃ r, RTree.Holds (D) (go tables) r ∧ Q r) :
    ∃ r, (point (S) K seed bad go).Holds (D) r ∧ Q r := by
  rw [point, load_real ex (lx.trans k.size.symm), load_real ey (ly.trans k.size.symm)]; exact pointAt_real k es w hb hg

theorem windowPoint_real (z : K.method ≠ 0) {sd : Bytes} (es : ι 5 = values sd ∧ 32 ≤ sd.length) {x y : Bytes} (ex : ι 3 = values x) (ey : ι 4 = values y) (lx : x.length = C.bytes) (ly : y.length = C.bytes)
    {bad go} {Q : List (List ℕ) → Prop} (hb : (¬ ∃ P, Names C x y P) → ∃ r, RTree.Holds (D) bad r ∧ Q r)
    (hg : ∀ P tables, Names C x y P → HasWindows K (laid tables ι) P → (∀ a ∈ tables, 11 ≤ a.1) → ∃ r, RTree.Holds (D) (go tables) r ∧ Q r) :
    ∃ r, (windowPoint (S) K bad go).Holds (D) r ∧ Q r := by
  obtain ⟨sr, fr⟩ := seeded_real (R := R) k (on := true) fun _ => es
  simp only [windowPoint, sr, load_real ex (lx.trans k.size.symm), load_real ey (ly.trans k.size.symm), num_real, k.p, with_real, show ∀ a b, f (S) "below" [[a], [b]] = [if a < b then 1 else 0] from fun _ _ => rfl]
  by_cases hx : beNat x < C.p; swap
  · obtain ⟨r, a, b⟩ := hb fun ⟨_, h⟩ => hx h.1
    exact ⟨r, fork_if (by simp) (fun c => absurd c hx) fun _ => a, b⟩
  by_cases hy : beNat y < C.p; swap
  · obtain ⟨r, a, b⟩ := hb fun ⟨_, h⟩ => hy h.2.1
    exact ⟨r, fork_if (by simp) (fun _ => fork_if (by simp) (fun c => absurd c hy) fun _ => a) fun c => absurd hx c, b⟩
  obtain ⟨σ, η, t, H, ct, en⟩ := curveTest_real (R := R) (K := K) (ι := laid [(10, [beNat x]), (11, [beNat y]), (13, [K.b])] (S).inp) hx hy rfl rfl (congrArg ([·]) k.b)
  obtain ⟨v, n⟩ := vals_of ct ⟨_, _, rfl⟩
  rw [v, nth_real]
  have four : (4 : C.F) ≠ 0 := by rw [show (4 : C.F) = 2 * 2 by norm_num]; exact mul_ne_zero two_ne two_ne
  simp only [List.getD_cons_succ, List.getD_cons_zero, zero_real, ZMod.val_eq_zero, offBy, mul_eq_zero, four, false_or, sub_eq_zero]
  by_cases on : ((beNat y : ℕ) : C.F) ^ 2 = (beNat x : ℕ) ^ 3 + -3 * (beNat x : ℕ) + C.b; swap
  · obtain ⟨r, a, b⟩ := hb fun ⟨_, h⟩ => on h.2.2.eqn
    exact ⟨r, fork_if (by simp) (fun _ => fork_if (by simp) (fun _ => fork_if n (fun c => absurd c on) fun _ => a) fun c => absurd hy c) fun c => absurd hx c, b⟩
  obtain ⟨P, hP⟩ := Curve.exists_isAff_of_eqn on
  generalize hl : ((12, [factorFor true sd]) :: _ : List (ℕ × List ℕ)) = L
  obtain ⟨_, c, Z, l, Z0, hl, rfl⟩ := windowTables_real (ι := laid L (S).inp) k z hP.ne_zero (en P hP) (hl ▸ ⟨rfl, rfl⟩) (hl ▸ ⟨rfl, rfl⟩) fun _ => ⟨_, hl ▸ rfl, fr⟩
  obtain ⟨v, n'⟩ := vals_of c ⟨_, _, rfl⟩
  rw [v]
  generalize ht : ([(11, _), (16, _), (17, _), (24, _), (25, _)] ++ _ : List (ℕ × List ℕ)) = T
  obtain ⟨len, size, all⟩ := k.places z
  obtain ⟨r, a, b⟩ := hg P T ⟨hx, hy, hP⟩ (by
    have len : l.length = 32 := hl.length_eq.symm.trans len
    refine ⟨Z, _, Z0, Chain.tabled all hl, fun m hm => ?_, ?_, ht ▸ ⟨rfl, rfl, rfl⟩⟩
    · have look (u v w a b) (F : ℕ → List ℕ) (j) (hj : j < 2 * K.chain.tables) : laid ([(11, u), (16, v), (17, w), (24, a), (25, b)] ++ (List.range (2 * K.chain.tables)).map fun j => (100 + j, F j)) ι (100 + j) = F j := by
        simp [laid, List.lookup, show (100 + j == 11) = false by simp; omega, show (100 + j == 16) = false by simp; omega, show (100 + j == 17) = false by simp; omega, show (100 + j == 24) = false by simp; omega, show (100 + j == 25) = false by simp; omega, lookup_range F 100 _ j hj]
      have fl (F : ℕ → ℕ) (n) : f (S) "table" ((List.range n).map fun e => [F e]) = (List.range n).map F := by
        show List.flatten _ = _
        generalize List.range n = L; induction L <;> simp [*]
      have one (e) (he : e ∈ List.range (2 ^ (K.chain.teeth - 1))) := let lt := (List.idxOf_lt_length_of_mem (all m hm e (List.mem_range.1 he))).trans_eq hl.length_eq; And.intro lt (listed_at l [(Z ^ 2, Z ^ 3)] _ lt)
      rw [laidOut, List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.map_map, List.map_map, ← fl, ← fl, List.getElem_range]
      rw [← ht, show 101 + 2 * m = 100 + (2 * m + 1) by omega, look _ _ _ _ _ _ _ (by omega), look _ _ _ _ _ _ _ (by omega), size]
      constructor <;> refine congrArg _ (List.map_congr_left fun e he => ?_) <;> simp [nth_real, add_comm 1, one e he, show (2 * m + 1) / 2 = m by omega]
    · have := listed_at (l ++ [(Z ^ 2, Z ^ 3)]) [] 32 (by simp [len])
      simp only [List.append_nil] at this
      rw [← ht]
      constructor <;> simp [laid, List.lookup, kept_real, this, len]) (by simp [← ht]; omega)
  refine ⟨r, fork_if (by simp) (fun _ => fork_if (by simp) (fun _ => fork_if n (fun _ => ?_) fun c => absurd on c) fun c => absurd hy c) fun c => absurd hx c, b⟩
  revert a
  cases go _
  exacts [fun a => ⟨List.forall_mem_append.2 ⟨n', a.1⟩, a.2⟩, fun a => ⟨List.forall_mem_append.2 ⟨n', a.1⟩, a.2⟩, id]

theorem comparing_real {n} (N : ∀ x ∈ n, (D).pre x.1 x.2) {r} (r0 : 0 < r) (r1 : r < C.n) (X : C.F) {ZZ : C.F} (z0 : ZZ ≠ 0) :
    (comparing (S) K n [r] [X.val] [ZZ.val]).Holds (D) [[if Matches C r X ZZ then 0 else 1]] := by
  have sm := k.small
  have np := C.n_lt_p
  have n3 := no_third_turn (C := C) r
  have turn {a} (ha : a < C.p) := vals_of (compare_real (R := R) (ι := laid [(10, [a]), (20, [X.val]), (22, [ZZ.val])] (S).inp) rfl ha rfl rfl) ⟨_, _, rfl⟩
  simp only [comparing, num_real, add_real, k.n, k.p, Nat.mod_eq_of_lt (show r + C.n < 2 ^ 576 by omega), Nat.mod_eq_of_lt (show r + C.n + C.n < 2 ^ 576 by omega), with_real,
    show ∀ a m, f (S) "check" [[1], [a], [m]] = [if 0 < a ∧ a < m then 1 else 0] from fun _ _ => rfl]
  have done {a b} : RTree.Holds (D) (.ret [] [isZero (S) (nth (S) [a, b, [ZZ.val]] 2)]) [[0]] := ⟨by simp, by simp [nth_real, zero_real, z0]⟩
  refine fork_if N (fun _ => ?_) fun c => absurd ⟨r0, by omega⟩ c
  rw [(turn (by omega)).1]
  refine fork_if (turn (by omega)).2 (fun c => ?_) fun c => fork_if (by simp) (fun d => ?_) fun d => ?_
  · rw [if_pos (.inl ((ZMod.val_eq_zero _).1 c))]; exact done
  · rw [(turn d.2).1]
    refine fork_if (turn d.2).2 (fun e => ?_) fun e => fork_if (by simp) (fun z => absurd z.2 n3) fun _ => ?_
    · rw [if_pos (.inr ⟨d.2, (ZMod.val_eq_zero _).1 e⟩)]; exact done
    · rw [if_neg fun z => z.elim (fun z => c ((ZMod.val_eq_zero _).2 z)) fun z => e ((ZMod.val_eq_zero _).2 z.2)]; exact status_holds 1
  · rw [if_neg fun z => z.elim (fun z => c ((ZMod.val_eq_zero _).2 z)) fun z => d ⟨by omega, z.1⟩]; exact status_holds 1

theorem scalars'_real {n} {h a b : Bytes} (e2 : ι 2 = values h) (l : h.length = n) (e5 : ι 5 = values a) (e6 : ι 6 = values b) (la : a.length = C.bytes) (lb : b.length = C.bytes)
    {go bad} {v : Prop} (no : ¬ (InRange C a ∧ InRange C b) → ¬ v ∧ RTree.Holds (D) bad [[1]])
    (hg : ∀ N k₁ k₂, InRange C a → InRange C b → (∀ x ∈ N, (D).pre x.1 x.2) → Halves C (Exec.bits2int C.toParams h) (beNat a) (beNat b) k₁ k₂ →
      RTree.Holds (D) (go N [beNat a] [k₂] [k₁]) [[if v then 0 else 1]]) : (scalars' (S) K n go bad).Holds (D) [[if v then 0 else 1]] := by
  simp only [scalars', digest_real k e2 l, with_real]
  have o : ones ≠ 0 := by decide
  have st : nth (S) (vals (scalars (real C.p (D) (laid [(0, (S).inp 5), (1, (S).inp 6), (12, [Exec.bits2int C.toParams h])] (S).inp)) K)) 0 =
      [if ¬ (InRange C a ∧ InRange C b) then 1 else 0] ∧ ∀ x ∈ (needs (scalars (real C.p (D) (laid [(0, (S).inp 5), (1, (S).inp 6), (12, [Exec.bits2int C.toParams h])] (S).inp)) K)).filter
        (·.1 == "status"), (D).pre x.1 x.2 := by
    have l0 := load_real (R := R) (ι := laid [(0, (S).inp 5), (1, (S).inp 6), (12, [Exec.bits2int C.toParams h])] (S).inp) (h := 0) e5 (la.trans k.size.symm)
    have l1 := load_real (R := R) (ι := laid [(0, (S).inp 5), (1, (S).inp 6), (12, [Exec.bits2int C.toParams h])] (S).inp) (h := 1) e6 (lb.trans k.size.symm)
    simp only [scalars, vals, needs, opening, nth_real, List.getD_cons_zero, l0, l1,
      all_real, check_real, status_real, k.n, InRange]
    by_cases x : 0 < beNat a ∧ beNat a < C.n <;> by_cases y : 0 < beNat b ∧ beNat b < C.n <;> simp [x, y, o, pre_status]
  rw [st.1]
  refine fork_if (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨opening_real, fine_real⟩, st.2⟩) (fun c => ?_) fun c => ?_
  · rw [if_neg (no c).1]; exact (no c).2
  · obtain ⟨x, y⟩ := not_not.1 c
    obtain ⟨k₁, k₂, hv, t⟩ := scalars_real (ι := laid [(0, (S).inp 5), (1, (S).inp 6), (12, [Exec.bits2int C.toParams h])] (S).inp) k e5 e6 rfl la lb (bits2int_lt C h) x.1 x.2 y.1 y.2
    obtain ⟨v, N⟩ := vals_of t ⟨_, _, rfl⟩
    rw [v]
    exact hg _ _ _ x y N hv

omit k in
theorem fetched_real {t d} {T : List (C.F × C.F)} (a : ι t = T.map (·.1.val)) (b : ι (t + 1) = T.map (·.2.val)) (c : d / 2 < T.length) :
    (fetched (S) K t [d] false = [((ops C).entry T d).1.val] ∧ fetched (S) K t [d] true = [((ops C).entry T d).2.val]) ∧
      (D).pre "scan.x" [ι t, [d]] ∧ (D).pre (if K.apart then "scan.x" else "scan.n") [ι (t + 1), [d]] := by
  have pm : ((C.p - 1 : ℕ) : C.F) = -1 := by rw [Nat.cast_sub C.p_prime.one_lt.le]; simp
  simp only [fetched, inp_real, a, b, x_real, n_real, sg_real, cast_real, get_real, ops_real, Ops.entry]
  cases K.apart <;> by_cases o : d % 2 = 1 <;> simp [pm, o, c, List.getD_eq_getElem?_getD, Ops.neg, ops, ringOps, pre_x, pre_n]

theorem picking_real {P Q : C.Point} {t t' u u'} (two : Bool) (ht : Begun 1 (K.shape 0) P t) (ht' : Scaled 1 (K.shape 0) Q t')
    (de : Describes ((K.shape 0).count + 1) (fun h => ι (h + 200)) t) (de' : two → Describes ((K.shape 0).count + 1) (fun h => ι (h + 300)) t') {ds n}
    (hn : n = (if two then 2 else 1) * (K.shape 0).count * (K.shape 0).columns) (hd : ds = digitsOf C (K.shape 0) u ++ (if two then digitsOf C (K.shape 0) u' else []) ++ [0]) :
    (∀ x ∈ pickNeeds (S) K (ds.map ([·])) n, (D).pre x.1 x.2) ∧ Picked (picking (S) K (ds.map ([·])) n) (rowsFor C (K.shape 0) (if two then 2 else 1) t t' u u') ∧
      Paired (picking (S) K (ds.map ([·])) n) 30 (startOf (K.shape 0) t) := by
  have f0 := (k.fits 0 (by decide)).1.1
  have sd (j) : side K n j = if j = n then 300 + 2 * (K.shape 0).count else (if j / (K.shape 0).columns < (K.shape 0).count then 300 else 400) + 2 * (j / (K.shape 0).columns % (K.shape 0).count) := rfl
  generalize K.shape 0 = s at *
  have pos := f0.columns
  have len (u) : (digitsOf C s u).length = s.count * s.columns := by simp [digitsOf]
  have ln : ds.length = n + 1 := by cases two <;> simp [hd, hn, len]; ring
  have d (j) (hj : j ≤ n) : nth (S) (ds.map ([·])) j = [ds.getD j 0] := by simp [nth_real, ln, Nat.lt_succ_of_le hj]
  have last : ds.getD n 0 = 0 := by
    rw [hd, List.getD_eq_getElem?_getD, List.getElem?_append_right (by cases two <;> simp [hn, len]; nlinarith)]
    exact (by intro i; cases i <;> rfl : ∀ i, ([0] : List ℕ)[i]?.getD 0 = 0) _
  obtain ⟨q, eq⟩ := List.length_eq_one_iff.1 ht.2.1
  have st := fetched_real (R := R) (K := K) (t := 300 + 2 * s.count) (d := 0) (T := t.getD s.count [])
    ((congrArg ι (by omega)).trans (de _ (Nat.lt_succ_self _)).1) ((congrArg ι (by omega)).trans (de _ (Nat.lt_succ_self _)).2) (by rw [eq]; simp)
  have all (j) (hj : j < n) : ds.getD j 0 = s.mark (if j / s.columns < s.count then u + s.ahead C.n else u' + s.ahead C.n) (j / s.columns % s.count) (j % s.columns) ∧
      (¬ j / s.columns < s.count → two) := by
    simp only [Nat.div_lt_iff_lt_mul pos, hd, List.getD_eq_getElem?_getD]
    by_cases c : j < s.count * s.columns
    · rw [List.append_assoc, List.getElem?_append_left (by rwa [len])]
      simp [digitsOf, c, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul pos).2 c)]
    cases two
    · simp [hn] at hj; omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
    have c' : j < s.count * s.columns := by simp only [hn, if_true] at hj; nlinarith
    rw [List.getElem?_append_left (by simp [len, c']), List.getElem?_append_right (by simp [len])]
    simp [digitsOf, c', mul_comm s.count, Nat.mul_add_div pos, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul pos).2 c'), show j < s.columns * s.count by rwa [mul_comm]]
  have m (j) := Nat.mod_lt (j / s.columns) f0.count.1
  have two' (j) (hj : j < n) : let T := (if j / s.columns < s.count then t else t').getD (j / s.columns % s.count) []
      (ι (side K n j) = T.map (·.1.val) ∧ ι (side K n j + 1) = T.map (·.2.val)) ∧ ds.getD j 0 / 2 < T.length := by
    rw [sd, if_neg hj.ne, (all j hj).1]
    split <;> rename_i c
    · have := de _ ((m j).trans (Nat.lt_succ_self _))
      exact ⟨⟨(congrArg ι (by omega)).trans this.1, (congrArg ι (by omega)).trans this.2⟩, (ht.1 _ (m j)).1 ▸ Shape.mark_lt f0 ..⟩
    · have := de' ((all j hj).2 c) _ ((m j).trans (Nat.lt_succ_self _))
      exact ⟨⟨(congrArg ι (by omega)).trans this.1, (congrArg ι (by omega)).trans this.2⟩, (ht' _ (m j)).1 ▸ Shape.mark_lt f0 ..⟩
  have row (j) (hj : j < n) := fetched_real (R := R) (K := K) (two' j hj).1.1 (two' j hj).1.2 (two' j hj).2
  refine ⟨?_, fun j hj => ?_, ?_⟩
  · simp only [pickNeeds, Bool.false_eq_true, if_false, List.forall_mem_flatMap, List.mem_range, List.forall_mem_cons, inp_real]
    intro j hj
    rw [d j (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
    · exact ⟨(row j c).2.1, (row j c).2.2, nofun⟩
    · rw [sd, if_pos rfl, last]; exact ⟨st.2.1, st.2.2, nofun⟩
  · have e : (rowsFor C s (if two then 2 else 1) t t' u u').length = n := by simp [rowsFor, Ops.rows, hn]
    rw [e] at hj ⊢
    simp only [picking, if_neg (show ¬ (1000 + j = 30 ∨ 1000 + j = 31) by omega), if_neg (show ¬ 1000 + j < 1000 by omega), if_pos (show 1000 + j < 1000 + n by omega),
      if_neg (show ¬ (1000 + (n + j) = 30 ∨ 1000 + (n + j) = 31) by omega), if_neg (show ¬ 1000 + (n + j) < 1000 by omega),
      if_neg (show ¬ 1000 + (n + j) < 1000 + n by omega), Nat.add_sub_cancel_left, d j hj.le, (row j hj).1, rowsFor, Ops.rows, List.getElem_map, List.getElem_range, ← (all j hj).1, and_self]
  · simp only [Paired, picking, sd, if_true, d n le_rfl, last, true_or, or_true, startOf]
    rw [eq] at st ⊢
    simpa [Ops.entry] using st.1

omit k in
/-- Without the digit of the start, the same points are picked. -/
theorem picking_top {ds : List ℕ} {n ps} (l : ds.length = n) (lp : ps.length = n) (h : (∀ x ∈ pickNeeds (S) K ((ds ++ [0]).map ([·])) n, (D).pre x.1 x.2) ∧ Picked (picking (S) K ((ds ++ [0]).map ([·])) n) ps) :
    (∀ x ∈ pickNeeds (S) K (ds.map ([·])) n true, (D).pre x.1 x.2) ∧ Picked (C := C) (picking (S) K (ds.map ([·])) n) ps := by
  have e (j) (hj : j < n) : nth (S) (ds.map ([·])) j = nth (S) ((ds ++ [0]).map ([·])) j := by simp [nth_real, List.getElem?_append_left, l, hj]
  refine ⟨fun x hx => h.1 x ?_, fun j hj => ?_⟩
  · simp only [pickNeeds, List.mem_flatMap, List.mem_range, if_true, add_zero] at hx ⊢
    obtain ⟨j, hj, hx⟩ := hx
    exact ⟨j, by simp; omega, e j hj ▸ hx⟩
  · have := h.2 j hj
    rw [lp] at hj
    simp only [lp, picking, if_neg (show ¬ (1000 + j = 30 ∨ 1000 + j = 31) by omega), if_neg (show ¬ 1000 + j < 1000 by omega), if_pos (show 1000 + j < 1000 + n by omega),
      if_neg (show ¬ (1000 + (n + j) = 30 ∨ 1000 + (n + j) = 31) by omega), if_neg (show ¬ 1000 + (n + j) < 1000 by omega),
      if_neg (show ¬ 1000 + (n + j) < 1000 + n by omega), Nat.add_sub_cancel_left, e j hj] at this ⊢
    exact this

theorem apart_real (G : HasPublic C K ι 300 C.G) {P : C.Point} (hP : P ≠ 0) {tables} (hc : ∀ l rest, (∀ a ∈ l, a.1 < 24) → HasComb K 2 (laid (l ++ tables) rest) P)
    {e r σ k₁ k₂ : ℕ} (r0 : 0 < r) (r1 : r < C.n) (s0 : 0 < σ) (s1 : σ < C.n) (hv : Halves C e r σ k₁ k₂) :
    (apart (S) K tables [r] [k₂] [k₁]).Holds (D) [[if C.EcdsaValid P e r σ then 0 else 1]] := by
  obtain ⟨c1, c2, c3, c4⟩ := once_decides (Q := P) r0 r1 s0 s1 hv
  have key {u} (u1 : u < C.n) (u0 : u ≠ 0) := onceKey_real (ι := laid ((11, [u]) :: tables) (S).inp) k hP (hc [(11, [u])] _ (by simp)) rfl u1 u0
  obtain ⟨E, v, E0, o, t⟩ := key hv.2.1 hv.2.2.1
  obtain ⟨va, na⟩ := vals_of t ⟨_, _, rfl⟩
  simp only [apart, with_real, va, zero_real, kept_real, List.getD_cons_succ, List.getD_cons_zero]
  refine fork_if na (fun z => ?_) fun z => ?_
  · simp only [c1 z E v E0 o]; exact comparing_real k (by simp) r0 r1 _ (pow_ne_zero 2 E0)
  obtain ⟨vd, nd⟩ := vals_of (onceDigits_real (ι := laid [(12, [k₁])] (S).inp) k rfl hv.1) ⟨_, _, rfl⟩
  obtain ⟨t, ht, de⟩ := G
  obtain ⟨np, pk, ps⟩ := picking_real (R := R) k (u := k₁) (u' := k₁) false ht ht.1 de nofun (n := (K.shape 0).count * (K.shape 0).columns) (ds := digitsOf C (K.shape 0) k₁ ++ [0]) (by simp) (by simp)
  rw [vd, List.tail_cons]
  obtain ⟨u, X, ZZ, t', s1, s2⟩ := onceG_real (ι := laid ((List.range 4).map fun j => (20 + j, [[0], [v.1.val], [v.2.val], [(E ^ 2).val], [(E ^ 3).val]].getD (1 + j) [0]))
    (picking (S) K ((digitsOf C (K.shape 0) k₁ ++ [0]).map ([·])) ((K.shape 0).count * (K.shape 0).columns))) k ht (fun j hj => by
      simp only [laid]
      rw [List.lookup_eq_none_iff.2 (by simp; omega), List.lookup_eq_none_iff.2 (by simp; omega)]
      exact pk j hj) (by exact ps) hv.1 z E0 o ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  obtain ⟨vs, ns⟩ := vals_of t' ⟨_, _, rfl⟩
  simp only [vs, nth_real, zero_real, List.getD_cons_succ, List.getD_cons_zero, ZMod.val_eq_zero]
  refine ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨nd, np⟩, ns⟩, 0, rfl, ?_⟩
  rw [if_neg (by simp)]
  refine fork_if (by simp) (fun z => fork_if (by simp) (fun e => ?_) fun e => ?_) fun z => ?_
  · obtain ⟨q0, q⟩ := c4 ((s2 z).1 e)
    have sm := k.small
    have := hv.2.1
    simp only [add_real, Nat.mod_eq_of_lt (show k₂ + k₂ < 2 ^ 576 by omega), reduce_real, k.n, num_real]
    obtain ⟨E', v', E0', o', t⟩ := key (Nat.mod_lt _ C.n_prime.pos) q0
    obtain ⟨va, na⟩ := vals_of t ⟨_, _, rfl⟩
    simp only [va, q E' v' E0' o', List.getD_cons_succ, List.getD_cons_zero]
    exact comparing_real k (List.forall_mem_cons.2 ⟨by rw [pre_reduce]; omega, na⟩) r0 r1 _ (pow_ne_zero 2 E0')
  · rw [if_neg (c3 ((s2 z).2 e))]; exact status_holds 1
  · simp only [c2 _ _ s1 z]; exact comparing_real k (by simp) r0 r1 _ z

omit rt in
omit k in
theorem valid_iff {h x y a b : Bytes} {P : C.Point} (hP : Names C x y P) (ra : InRange C a) (rb : InRange C b) :
    (∃ P, Names C x y P ∧ Valid C P h a b) ↔ C.EcdsaValid P (Exec.bits2int C.toParams h : ℕ) (beNat a) (beNat b) :=
  ⟨fun ⟨_, p, q⟩ => p.2.2.point_eq hP.2.2 ▸ q.2.2, fun z => ⟨P, hP, ra, rb, z⟩⟩

theorem verifyOnce_real (w : Writable (K.shape 2) true) (G : HasPublic C K ι 300 C.G) {n} {h x y a b : Bytes} (e2 : ι 2 = values h) (l : h.length = n)
    (ex : ι 3 = values x) (ey : ι 4 = values y) (e5 : ι 5 = values a) (e6 : ι 6 = values b)
    (lx : x.length = C.bytes) (ly : y.length = C.bytes) (la : a.length = C.bytes) (lb : b.length = C.bytes) {bad}
    (hb : ¬ ((∃ P, Names C x y P) ∧ InRange C a ∧ InRange C b) → RTree.Holds (D) bad [[1]]) :
    (verifyOnce (S) K n bad).Holds (D) [[if ∃ P, Names C x y P ∧ Valid C P h a b then 0 else 1]] := by
  suffices ∃ r, (verifyOnce (S) K n bad).Holds (D) r ∧ r = [[if ∃ P, Names C x y P ∧ Valid C P h a b then 0 else 1]] by obtain ⟨_, a, rfl⟩ := this; exact a
  refine point_real k (seed := false) (sd := []) nofun w ex ey lx ly (fun c => ⟨_, hb fun z => c z.1, by rw [if_neg fun ⟨P, z, _⟩ => c ⟨P, z⟩]⟩) fun P tables hP hc lt => ⟨_, ?_, rfl⟩
  refine scalars'_real k e2 l e5 e6 la lb (fun c => ⟨fun ⟨_, _, z⟩ => c ⟨z.1, z.2.1⟩, hb fun z => c z.2⟩) fun N k₁ k₂ ra rb hN hv => ?_
  have A := apart_real k G hP.2.2.ne_zero hc ra.1 ra.2 rb.1 rb.2 hv
  obtain ⟨vd, nd⟩ := vals_of (bothDigits_real (ι := laid [(12, [k₁]), (11, [k₂])] (S).inp) k rfl hv.1 (fun _ => rfl) hv.2.1) ⟨_, _, rfl⟩
  obtain ⟨t, ht, de⟩ := G
  obtain ⟨np, pk, -⟩ := picking_real (R := R) k (u := k₁ + 2 ^ (K.shape 0).columns) (u' := k₁ + 2 ^ (K.shape 0).columns) false ht ht.1 de nofun
    (n := (K.shape 0).count * (K.shape 0).columns) (ds := digitsOf C (K.shape 0) (k₁ + 2 ^ (K.shape 0).columns) ++ [0]) (by simp) (by simp)
  have ld : (digitsOf C (K.shape 0) (k₁ + 2 ^ (K.shape 0).columns) ++ [0]).length = (K.shape 0).count * (K.shape 0).columns + 1 := by simp [digitsOf]
  simp only [valid_iff hP ra rb, with_real, vd, nth_real, List.tail_cons, ← List.map_take, List.take_left' ld]
  generalize hq : List.getD _ ((K.shape 0).count * (K.shape 0).columns + 2) _ = q
  obtain ⟨X, ZZ, ts, s, -⟩ := bothSum_real (ι := laid ((11, [k₂]) :: (13, q) :: tables) (picking (S) K ((digitsOf C (K.shape 0) (k₁ + 2 ^ (K.shape 0).columns) ++ [0]).map ([·]))
    ((K.shape 0).count * (K.shape 0).columns))) k ht.1 (hc [(11, [k₂]), (13, q)] _ (by simp)) hv.1 hv.2.1 (by
      split <;> rename_i w
      · rfl
      · show q = _
        rw [← hq, if_neg w, List.getD_cons_succ, List.map_append, List.getD_append_right _ _ _ _ (by rw [List.length_map, ld]), List.length_map, ld, Nat.sub_self]; rfl) fun j hj => by
      have no (i) : ((11, [k₂]) :: (13, q) :: tables).lookup (1000 + i) = none :=
        List.lookup_eq_none_iff.2 (List.forall_mem_cons.2 ⟨by simp; omega, List.forall_mem_cons.2 ⟨by simp; omega, fun a ha => by have := lt a ha; simp; omega⟩⟩)
      simp only [laid, no]
      exact pk j hj
  obtain ⟨vs, ns⟩ := vals_of ts ⟨_, _, rfl⟩
  simp only [vs, kept_real, zero_real, List.getD_cons_succ, List.getD_cons_zero, ZMod.val_eq_zero]
  refine fork_if (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨hN, nd⟩, np⟩, ns⟩) (fun _ => A) fun z => ?_
  simp only [matches_iff ra.1 ra.2 rb.1 rb.2 hv s z]
  exact comparing_real k (by simp) ra.1 ra.2 _ z

theorem located_real {x y : Bytes} (ex : ι 3 = values x) (ey : ι 4 = values y) (lx : x.length = C.bytes) (ly : y.length = C.bytes)
    {bad go} {Q : List (List ℕ) → Prop} (hb : (¬ ∃ P, Names C x y P) → ∃ r, RTree.Holds (D) bad r ∧ Q r)
    (hg : ∀ P, Names C x y P → ∃ r, RTree.Holds (D) (go [(16, [beNat x]), (17, [beNat y])]) r ∧ Q r) : ∃ r, (located (S) K bad go).Holds (D) r ∧ Q r := by
  simp only [located, load_real ex (lx.trans k.size.symm), load_real ey (ly.trans k.size.symm), num_real, k.p, with_real, show ∀ a b, f (S) "below" [[a], [b]] = [if a < b then 1 else 0] from fun _ _ => rfl]
  by_cases hx : beNat x < C.p; swap
  · obtain ⟨r, a, b⟩ := hb fun ⟨_, h⟩ => hx h.1
    exact ⟨r, fork_if (by simp) (fun c => absurd c hx) fun _ => a, b⟩
  by_cases hy : beNat y < C.p; swap
  · obtain ⟨r, a, b⟩ := hb fun ⟨_, h⟩ => hy h.2.1
    exact ⟨r, fork_if (by simp) (fun _ => fork_if (by simp) (fun c => absurd c hy) fun _ => a) fun c => absurd hx c, b⟩
  obtain ⟨v, n⟩ := vals_of (pointCheck_real (ι := laid [(13, [K.b]), (16, [beNat x]), (17, [beNat y])] (S).inp) k rfl rfl rfl hx hy) ⟨_, _, rfl⟩
  rw [v, nth_real, List.getD_cons_zero, ← ite_not (offBy C (beNat x) (beNat y) = 0)]
  by_cases on : offBy C (beNat x) (beNat y) = 0
  · obtain ⟨P, hP⟩ := Curve.exists_isAff_of_eqn (offBy_zero.1 on)
    obtain ⟨r, a, b⟩ := hg P ⟨hx, hy, hP⟩
    exact ⟨r, fork_if (by simp) (fun _ => fork_if (by simp) (fun _ => fork_if n (fun c => absurd on c) fun _ => a) fun c => absurd hy c) fun c => absurd hx c, b⟩
  · obtain ⟨r, a, b⟩ := hb fun ⟨_, h⟩ => on (offBy_zero.2 h.2.2.eqn)
    exact ⟨r, fork_if (by simp) (fun _ => fork_if (by simp) (fun _ => fork_if n (fun _ => a) fun c => absurd on c) fun c => absurd hy c) fun c => absurd hx c, b⟩

theorem summedBy_real (w : K.times || K.opens) (G : HasPublic C K ι 300 C.G) {Q : C.Point} {x y k₁ k₂ : ℕ} (h₁ : k₁ < C.n) (h₂ : k₂ < C.n) (z₁ : k₁ ≠ 0) (z₂ : k₂ ≠ 0) (hx : x < C.p) (hy : y < C.p) (hQ : IsAff Q (x : C.F) y) :
    ∃ X ZZ : C.F, (summedBy (S) K [(16, [x]), (17, [y])] [k₂] [k₁]).Holds (D) [[0], [ZZ.val], [X.val], [ZZ.val]] ∧ Decides ((2 * k₁ : C.S) • C.G + (2 * k₂ : C.S) • Q) X ZZ := by
  unfold summedBy
  split <;> rename_i c'
  · obtain ⟨a, b, c, d, e, f, t, jb, ja⟩ := openPair_real (ι := laid [(11, [k₂]), (12, [k₁]), (18, [1]), (16, [x]), (17, [y])] (S).inp) k c' rfl rfl rfl rfl rfl h₁ h₂ z₁ z₂ hx hy hQ
    obtain ⟨v, n⟩ := vals_of t ⟨_, _, rfl⟩
    simp only [with_real, num_real, v, nth_real]
    obtain ⟨X, ZZ, t', z⟩ := openSum_real (ι := laid ([44, 45, 46, 16, 17, 18].zipIdx.map fun h => (h.1, [[0], [a.val], [b.val], [c.val], [d.val], [e.val], [f.val]].getD (1 + h.2) [0])) (S).inp) k ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ jb ja
    obtain ⟨v', n'⟩ := vals_of t' ⟨_, _, rfl⟩
    exact ⟨X, ZZ, ⟨List.forall_mem_append.2 ⟨n, n'⟩, v'⟩, z⟩
  replace w : K.times := by simpa [c'] using w
  split <;> rename_i c
  · exact summed_real (ι := laid [(11, [k₂]), (12, [k₁]), (18, [1]), (16, [x]), (17, [y])] (S).inp) k ⟨(Bool.and_eq_true_iff.1 c).1, w⟩ rfl rfl rfl rfl rfl h₁ h₂ z₁ z₂ hx hy hQ
  obtain ⟨E, v, E0, o, t⟩ := timesKey_real (ι := laid [(11, [k₂]), (18, [1]), (16, [x]), (17, [y])] (S).inp) k w rfl rfl rfl rfl h₂ z₂ hx hy hQ
  obtain ⟨va, na⟩ := vals_of t ⟨_, _, rfl⟩
  obtain ⟨vd, nd⟩ := vals_of (onceDigits_real (ι := laid [(12, [k₁])] (S).inp) k rfl h₁) ⟨_, _, rfl⟩
  obtain ⟨t, ht, de⟩ := G
  obtain ⟨np, pk, ps⟩ := picking_real (R := R) k (u := k₁) (u' := k₁) false ht ht.1 de nofun (n := (K.shape 0).count * (K.shape 0).columns) (ds := digitsOf C (K.shape 0) k₁ ++ [0]) (by simp) (by simp)
  simp only [with_real, num_real, va, vd, kept_real, List.tail_cons]
  obtain ⟨u, X, ZZ, t', s1, -⟩ := onceG_real (ι := laid ((List.range 4).map fun j => (20 + j, [[0], [v.1.val], [v.2.val], [(E ^ 2).val], [(E ^ 3).val]].getD (1 + j) [0]))
    (picking (S) K ((digitsOf C (K.shape 0) k₁ ++ [0]).map ([·])) ((K.shape 0).count * (K.shape 0).columns))) k ht (fun j hj => by
      simp only [laid]
      rw [List.lookup_eq_none_iff.2 (by simp; omega), List.lookup_eq_none_iff.2 (by simp; omega)]
      exact pk j hj) (by exact ps) h₁ z₁ E0 o ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  obtain ⟨vs, ns⟩ := vals_of t' ⟨_, _, rfl⟩
  exact ⟨X, ZZ, ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨na, nd⟩, np⟩, ns⟩, by rw [vs]; rfl⟩, add_comm _ ((2 * k₁ : C.S) • C.G) ▸ s1⟩

theorem verify_real (w : Writable (K.shape 2) true) (G : HasPublic C K ι 300 C.G) {n} {h x y a b : Bytes} (e2 : ι 2 = values h) (l : h.length = n)
    (ex : ι 3 = values x) (ey : ι 4 = values y) (e5 : ι 5 = values a) (e6 : ι 6 = values b)
    (lx : x.length = C.bytes) (ly : y.length = C.bytes) (la : a.length = C.bytes) (lb : b.length = C.bytes) :
    (verify (S) K n).Holds (D) [[if ∃ P, Names C x y P ∧ Valid C P h a b then 0 else 1]] := by
  have V := @verifyOnce_real _ _ _ _ _ k w G _ _ _ _ _ _ e2 l ex ey e5 e6 lx ly la lb
  unfold verify
  split <;> [rename_i c; exact V fun _ => status_holds 1]
  suffices ∃ r, RTree.Holds (D) _ r ∧ r = [[if ∃ P, Names C x y P ∧ Valid C P h a b then 0 else 1]] by obtain ⟨_, a, rfl⟩ := this; exact a
  refine located_real k ex ey lx ly (fun c => ⟨_, status_holds 1, by rw [if_neg fun ⟨P, z, _⟩ => c ⟨P, z⟩]⟩) fun P hP => ⟨_, ?_, rfl⟩
  refine scalars'_real k e2 l e5 e6 la lb (fun c => ⟨fun ⟨_, _, z⟩ => c ⟨z.1, z.2.1⟩, status_holds 1⟩) fun N k₁ k₂ ra rb hN hv => ?_
  replace V := V (bad := .more) fun c => absurd ⟨⟨P, hP⟩, ra, rb⟩ c
  simp only [zero_real]
  refine fork_if hN (fun _ => V) fun z => ?_
  obtain ⟨X, ZZ, ts, s⟩ := summedBy_real k c G hv.1 hv.2.1 z hv.2.2.1 hP.1 hP.2.1 hP.2.2
  obtain ⟨vs, ns⟩ := vals_of ts (by unfold summedBy; split_ifs <;> exact ⟨_, _, rfl⟩)
  simp only [vs, nth_real, kept_real, zero_real, List.getD_cons_succ, List.getD_cons_zero, ZMod.val_eq_zero]
  refine ⟨ns, 0, rfl, ?_⟩
  rw [if_neg (by simp)]
  refine fork_if (by simp) (fun _ => V) fun z => ?_
  simp only [valid_iff hP ra rb, matches_iff ra.1 ra.2 rb.1 rb.2 hv s z]
  exact comparing_real k (by simp) ra.1 ra.2 _ z

theorem verifyPrepared_real (w : Writable (K.shape 2) true) (G : HasPublic C K ι 300 C.G) {n} {h x y a b : Bytes} {ok : ℕ} (e2 : ι 2 = values h) (l : h.length = n)
    (ex : ι 3 = values x) (ey : ι 4 = values y) (e5 : ι 5 = values a) (e6 : ι 6 = values b) (e7 : ι 7 = [ok])
    (lx : x.length = C.bytes) (ly : y.length = C.bytes) (la : a.length = C.bytes) (lb : b.length = C.bytes) (key : ok ≠ 0 → ∃ P, Names C x y P ∧ HasPublic C K ι 400 P) :
    (verifyPrepared (S) K n).Holds (D) [[if ok ≠ 0 ∧ ∃ P, Names C x y P ∧ Valid C P h a b then 0 else 1]] := by
  refine ⟨by simp, ok, show ((ι 7).map ([·])).getD 0 [] = _ by rw [e7]; rfl, ?_⟩
  split <;> rename_i z; swap
  · rw [if_neg fun c => z c.1]; exact status_holds 1
  obtain ⟨P, hP, t', ht', de'⟩ := key z
  simp only [z, ne_eq, not_false_eq_true, true_and]
  refine scalars'_real k e2 l e5 e6 la lb (fun c => ⟨fun ⟨_, _, z⟩ => c ⟨z.1, z.2.1⟩, status_holds 1⟩) fun N k₁ k₂ ra rb hN hv => ?_
  have V := verify_real k w G e2 l ex ey e5 e6 lx ly la lb
  obtain ⟨t, ht, de⟩ := G
  obtain ⟨vd, nd⟩ := vals_of (prepared_real (ι := laid [(12, [k₁]), (11, [k₂])] (S).inp) k rfl rfl hv.1 hv.2.1) ⟨_, _, rfl⟩
  obtain ⟨np, pk, ps⟩ := picking_real (R := R) k true ht ht'.1 de (fun _ => de') (n := 2 * (K.shape 0).count * (K.shape 0).columns)
    (ds := digitsOf C (K.shape 0) (k₁ + K.lift) ++ digitsOf C (K.shape 0) (k₂ + 2 ^ (K.shape 0).columns) ++ [0]) rfl rfl
  generalize hd : digitsOf C (K.shape 0) (k₁ + K.lift) ++ digitsOf C (K.shape 0) (k₂ + 2 ^ (K.shape 0).columns) = ds at vd np pk ps
  obtain ⟨np, pk, ps⟩ : (∀ x ∈ pickNeeds (S) K ((ds ++ K.last).map ([·])) (2 * (K.shape 0).count * (K.shape 0).columns) K.top, (D).pre x.1 x.2) ∧
      Picked (picking (S) K ((ds ++ K.last).map ([·])) (2 * (K.shape 0).count * (K.shape 0).columns)) (rowsFor C (K.shape 0) 2 t t' (k₁ + K.lift) (k₂ + 2 ^ (K.shape 0).columns)) ∧
      (K.top = false → Paired (picking (S) K ((ds ++ K.last).map ([·])) (2 * (K.shape 0).count * (K.shape 0).columns)) 30 (startOf (K.shape 0) t)) := by
    unfold Consts.last
    cases K.top
    · exact ⟨np, pk, fun _ => ps⟩
    · simpa using picking_top (by simp [← hd, digitsOf]; ring) (by simp [rowsFor, Ops.rows]) ⟨np, pk⟩
  simp only [with_real, vd, List.tail_cons]
  obtain ⟨X, ZZ, ts, s, -⟩ := preparedSum_real (R := R) (ι := laid [] (picking (S) K ((ds ++ K.last).map ([·]))
    (2 * (K.shape 0).count * (K.shape 0).columns))) k ht ht'.1 hv.1 hv.2.1 (by exact pk) (by exact ps)
  obtain ⟨vs, ns⟩ := vals_of ts ⟨_, _, rfl⟩
  simp only [vs, nth_real, kept_real, zero_real, List.getD_cons_succ, List.getD_cons_zero, ZMod.val_eq_zero]
  refine fork_if (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨hN, nd⟩, np⟩, ns⟩) (fun _ => V) fun z => ?_
  simp only [valid_iff hP ra rb, matches_iff ra.1 ra.2 rb.1 rb.2 hv s z]
  exact comparing_real k (by simp) ra.1 ra.2 _ z

end NistP.Small
