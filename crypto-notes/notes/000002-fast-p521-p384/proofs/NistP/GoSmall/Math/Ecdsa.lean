import NistP.GoSmall.Math.Comb
import NistP.Protocol.Ecdsa
import NistP.Protocol.Ecdh
/-! # ECDSA and ECDH on the model -/
namespace NistP.GoSmall
open SmallBase Finset
variable {C : Curve} {s : Shape}

/-- The shapes of a verification: that of G's comb, and that of a key seen once. -/
structure Sums where
  base : Shape
  once : Option Shape := none

/-- X and F² of the result of `sum` in `VerifyRaw`, for the half scalars `k₁` and `k₂`; h is the head of G. -/
def verifySum (C : Curve) (s : Shape) (h : Ops.Head C.F) (t t' : List (List (C.F × C.F))) (k₁ k₂ : ℕ) : C.F × C.F :=
  let r := (ops C).summed s.columns h ((ops C).rows s 2 t t' (k₁ + s.ahead C.n) (k₂ + s.offset C.n))
  (r.1.1, r.2.1)
/-- The same for `sumOnce`; h is the head of the key. -/
def verifyOnce (C : Curve) (s s' : Shape) (h : Ops.Head C.F) (t t' : List (List (C.F × C.F))) (k₁ k₂ : ℕ) : C.F × C.F :=
  let r := (ops C).bothSum s.columns ((ops C).rows s 1 t t (k₁ + s.offset C.n) (k₁ + s.offset C.n)) h.1 h.2 ((ops C).rows s' 1 t' t' (k₂ + s'.ahead C.n) (k₂ + s'.ahead C.n))
  (r.1.1, r.2.1)

theorem summed_eq (c h ps) : (ops C).summed c h ps = (((ops C).rowsSum c h.1 ps).1, (ops C).raise ((ops C).rowsSum c h.1 ps).2 h.2) := by
  simp only [Ops.summed, Ops.rowsSum]
  split <;> simp only [Ops.raise, ops, ringOps, Prod.mk.injEq, true_and] <;> constructor <;> ring

section
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

/-- An addition fails if the difference or the sum is zero. -/
def either (a b : G) : List G := [a - b, a + b]
/-- The additions in the tree of a column of n rows. -/
def treeTerms (f : ℕ → G) (n : ℕ) : List G := (meets n ([·]) n).flatMap fun x => either (x.1.map f).sum (x.2.map f).sum
/-- A step R ← 2R + T fails if R − T or 2R + T is zero. -/
def climbTerms (T : ℕ → G) : ℕ → G → List G
  | 0, _ => []
  | j + 1, R => (R - T j) :: (2 • R + T j) :: climbTerms T j (2 • R + T j)

theorem either_iff (φ : G →+ H) {a b : G} : (∀ r ∈ either a b, φ r ≠ 0) ↔ Fine (φ a) (φ b) := by simp [either, SmallBase.Fine]
theorem tree_iff (φ : G →+ H) {f : ℕ → G} {n} : (∀ r ∈ treeTerms f n, φ r ≠ 0) ↔ ∀ x ∈ meets n ([·]) n, Fine (x.1.map fun m => φ (f m)).sum (x.2.map fun m => φ (f m)).sum := by
  simp only [treeTerms, List.forall_mem_flatMap, either_iff, map_list_sum, List.map_map, Function.comp_def]
theorem climb_iff (φ : G →+ H) {T : ℕ → G} : ∀ {j R}, (∀ r ∈ climbTerms T j R, φ r ≠ 0) ↔ ClimbOk (fun i => φ (T i)) j (φ R)
  | 0, _ => by simp [climbTerms, ClimbOk]
  | j + 1, R => by simp only [climbTerms, ClimbOk, List.forall_mem_cons, climb_iff φ (j := j), map_sub, map_add, map_nsmul, sub_ne_zero, and_assoc]
theorem map_climb (φ : G →+ H) (T : ℕ → G) : ∀ j R, φ (climb T j R) = climb (fun i => φ (T i)) j (φ R)
  | 0, _ => rfl
  | j + 1, R => by rw [climb, climb, map_climb φ T j, map_add, map_nsmul]
theorem climb_split {T : ℕ → G} {c : ℕ} : ∀ {k R}, ClimbOk T (c + k) R → ClimbOk (fun j => T (c + j)) k R ∧ ClimbOk T c (climb (fun j => T (c + j)) k R)
  | 0, _, h => ⟨trivial, h⟩
  | _ + 1, _, h => ⟨⟨h.1, (climb_split h.2).1⟩, (climb_split h.2).2⟩

theorem length_meets : ∀ (d : ℕ) (S : ℕ → List ℕ) (n : ℕ), 2 ≤ n → n ≤ d + 2 → (meets d S n).length + 1 = n
  | 0, _, _, _, _ => by simp [meets]; omega
  | d + 1, S, n, a, b => by
    rw [meets]; split
    · simp; omega
    · rw [List.length_append, add_assoc, length_meets d _ _ (by omega) (by omega)]; simp; omega
theorem length_climb (T : ℕ → G) : ∀ j R, (climbTerms T j R).length = 2 * j
  | 0, _ => rfl
  | j + 1, _ => by simp [climbTerms, length_climb T j]; omega
end

/-- The multiple of the point that table m gives to column j. -/
def weight (s : Shape) (u m j : ℕ) : ℤ := s.val (s.seg u (s.first m) (s.first (m + 1)) j)

/-- Pairs (x, y) such that an addition fails only if x·G + y·Q is zero.  For a key that is kept the rows of G and those of Q meet in the trees,
and the sum starts at 2G.  For a key seen once it starts at 2Q, and the columns of G join the lowest of Q. -/
def relations (n : ℕ) : Sums → ℕ → ℕ → List (ℤ × ℤ)
  | ⟨s, none⟩, k₁, k₂ =>
    let (u, v) := (k₁ + s.ahead n, k₂ + s.offset n)
    (List.range s.columns).flatMap (fun j => treeTerms (fun m => if m < s.count then (weight s u m j, 0) else (0, weight s v (m % s.count) j)) (2 * s.count)) ++
      climbTerms (fun j => (s.col u 0 s.count j, s.col v 0 s.count j)) s.columns (2, 0)
  | ⟨s, some s'⟩, k₁, k₂ =>
    let (a, b) := (s.col (k₁ + s.offset n) 0 s.count, s'.col (k₂ + s'.ahead n) 0 s'.count)
    (List.range s.columns).flatMap (fun j => either (a j, 0) (0, b j)) ++
      climbTerms (fun j => (a j, b j)) s.columns (0, climb (fun j => b (s.columns + j)) (s'.columns - s.columns) 2)

/-- The numbers among which the private key lies if `VerifyRaw` is inconclusive; they follow from the two scalars. -/
def suspects (C : Curve) (z : Sums) (k₁ k₂ : ℕ) : List C.S := (relations C.n z k₁ k₂).map fun x => -x.1 / x.2

/-- STATUS: `suspects` has 4 · columns · count entries, and 4 · columns for a key seen once. -/
theorem length_suspects (z : Sums) (h : 1 ≤ z.base.count) (k₁ k₂ : ℕ) : (suspects C z k₁ k₂).length = 4 * z.base.columns * if z.once.isSome then 1 else z.base.count := by
  obtain ⟨s, _ | s'⟩ := z
  · have (f : ℕ → ℤ × ℤ) : (treeTerms f (2 * s.count)).length + 2 = 4 * s.count := by
      have := length_meets (2 * s.count) ([·]) (2 * s.count) (by simp at h; omega) (by omega)
      simp [treeTerms, either, List.length_flatMap]; omega
    simp only [suspects, relations, List.length_map, List.length_append, List.length_flatMap, length_climb, Nat.eq_sub_of_add_eq (this _), List.map_const', List.sum_replicate,
      List.length_range, smul_eq_mul, Option.isSome_none, Bool.false_eq_true, if_false]
    obtain ⟨k, e⟩ : ∃ k, s.count = k + 1 := ⟨_, (Nat.sub_add_cancel h).symm⟩
    rw [e, show 4 * (k + 1) - 2 = 4 * k + 2 by omega]; ring
  · simp [suspects, relations, either, List.length_flatMap, length_climb]; ring

/-- x·P + y·Q. -/
def pair (P Q : C.Point) : ℤ × ℤ →+ C.Point := (zmultiplesHom _ P).coprod (zmultiplesHom _ Q)
@[simp] theorem pair_apply (P Q : C.Point) (x y : ℤ) : pair P Q (x, y) = x • P + y • Q := rfl
@[simp high] theorem pair_left (P : C.Point) (x y : ℤ) : pair P 0 (x, y) = x • P := by rw [pair_apply, zsmul_zero, add_zero]
@[simp high] theorem pair_right (Q : C.Point) (x y : ℤ) : pair 0 Q (x, y) = y • Q := by rw [pair_apply, zsmul_zero, zero_add]
theorem climb_smul (P : C.Point) (b : ℕ → ℤ) (n : ℕ) : climb b n 2 • P = climb (fun i => b i • P) n (2 • P) := by
  have := map_climb (zmultiplesHom _ P) b n 2
  rwa [zmultiplesHom_apply, zmultiplesHom_apply, two_zsmul, ← two_nsmul] at this

theorem suspect {z : Sums} {k₁ k₂} {Q : C.Point} (nz : ∀ r ∈ relations C.n z k₁ k₂, pair C.G 0 r ≠ 0 ∨ pair 0 C.G r ≠ 0) (h : ¬ ∀ r ∈ relations C.n z k₁ k₂, pair C.G Q r ≠ 0) :
    ∃ y ∈ suspects C z k₁ k₂, Q = y • C.G := by
  push Not at h
  obtain ⟨⟨x, y⟩, hr, e⟩ := h
  refine ⟨_, List.mem_map_of_mem hr, ?_⟩
  have n := nz _ hr
  simp only [pair_apply, ← C.intCast_smul, smul_zero, add_zero, zero_add] at e n ⊢
  have y0 : (y : C.S) ≠ 0 := fun c => by simp [c] at e n; exact n.1 (e.resolve_right n.2)
  rw [div_eq_inv_mul, mul_smul, neg_smul, neg_eq_of_add_eq_zero_right e, smul_smul, inv_mul_cancel₀ y0, one_smul]

/-- What a verification decides. -/
def Decides (C : Curve) (z : Sums) (Q : C.Point) (e r σ k₁ k₂ : ℕ) (x : C.F × C.F) : Prop :=
  (x.2 = 0 → ∃ y ∈ suspects C z k₁ k₂, Q = y • C.G) ∧
    (x.2 ≠ 0 → (C.EcdsaValid Q e r σ ↔ (r : C.F) * x.2 = x.1 ∨ (r + C.n < C.p ∧ ((r + C.n : ℕ) : C.F) * x.2 = x.1)))

/-- `w` is what `inverse` gives for `σ`, `k₁` and `k₂` what `mul` gives, and `R` is the number by which it divides. -/
structure Halves (C : Curve) (e r σ k₁ k₂ : ℕ) (w R : C.S) : Prop where
  first : 0 < r ∧ r < C.n
  second : 0 < σ ∧ σ < C.n
  radix : R ≠ 0 ∧ 2 * w * σ = R
  lt : k₁ < C.n ∧ k₂ < C.n
  eq : k₁ * R = e * w ∧ k₂ * R = r * w

theorem Halves.decides {z : Sums} {Q : C.Point} {e r σ k₁ k₂ w R} (H : Halves C e r σ k₁ k₂ w R) {E : C.F} {p z'} (hz : z' = (E ^ 2, E ^ 3))
    (a : k₂ ≠ 0 → E = 0 → ∃ y ∈ suspects C z k₁ k₂, Q = y • C.G) (b : E ≠ 0 → Over E ((2 * k₁ : C.S) • C.G + (2 * k₂ : C.S) • Q) p) : Decides C z Q e r σ k₁ k₂ (p.1, z'.1) := by
  subst hz
  have s0 := (Curve.natCast_S_ne_zero_iff H.second.2).2 H.second.1
  have r0 := (Curve.natCast_S_ne_zero_iff H.first.2).2 H.first.1
  have q (k a : C.S) (e : k * R = a * w) : 2 * k = a * (σ : C.S)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ s0]; apply mul_right_cancel₀ H.radix.1; linear_combination 2 * σ * e + a * H.radix.2
  refine ⟨fun z => a (fun z => ?_) (pow_eq_zero_iff two_ne_zero |>.1 z), fun hz => ?_⟩
  · have := q _ _ H.eq.2
    rw [z, Nat.cast_zero, mul_zero] at this
    exact mul_ne_zero r0 (inv_ne_zero s0) this.symm
  obtain ⟨x, y, i, rfl⟩ := b fun c => hz (by simp [c])
  rw [q _ _ H.eq.1, q _ _ H.eq.2] at i
  have cand {t : ℕ} (ht : t < C.p) : (t : C.F) * E ^ 2 = x * E ^ 2 ↔ x.val = t := by
    rw [mul_left_inj' hz]
    exact ⟨fun h => by rw [← h, ZMod.val_cast_of_lt ht], fun h => by rw [← h, ZMod.natCast_zmod_val]⟩
  rw [Curve.EcdsaValid, Curve.xModN_iff_of_isAff i H.first.2, Curve.mod_n_eq_iff (ZMod.val_lt x) H.first.2, cand (H.first.2.trans C.n_lt_p), and_iff_right r0, and_iff_right s0]
  refine or_congr Iff.rfl ⟨fun h => ?_, fun h => (cand h.1).1 h.2⟩
  have hl : r + C.n < C.p := h ▸ ZMod.val_lt x
  exact ⟨hl, (cand hl).2 h⟩

/-- The tables with the start behind them. -/
theorem begun {F : C.F} {P g t} (hg : Starts F P g) (ht : Tables s F P t) (h : 1 ≤ s.count) : ∃ t₀, Begun F s P t₀ ∧ startOf s t₀ = g.1 ∧
    (∀ n t' u u', (ops C).rows s n t t' u u' = (ops C).rows s n t₀ t' u u') ∧ ∀ u, (ops C).rows s 1 t t u u = (ops C).rows s 1 t₀ t₀ u u := by
  have e (m) (hm : m < s.count) : ((List.range s.count).map (t.getD · []) ++ [[g.1]]).getD m [] = t.getD m [] := by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, hm]
  have l : ((List.range s.count).map (t.getD · []) ++ [[g.1]]).getD s.count [] = [g.1] := by simp [List.getD_eq_getElem?_getD]
  refine ⟨_, ⟨fun m hm => e m hm ▸ ht m hm, by rw [l]; exact holds_one.2 hg.1⟩, by rw [startOf, l]; rfl, fun _ _ _ _ => ?_, fun _ => ?_⟩ <;>
    exact List.map_congr_left fun k _ => by dsimp only; split <;> simp only [e _ (Nat.mod_lt _ h)]

theorem split_rows {G : Type} [AddCommGroup G] (f : ℕ → G) {n} {S : Finset ℕ} (h : S ⊆ range (2 * n)) :
    ∑ m ∈ S, f m = ∑ m ∈ (range n).filter (· ∈ S), f m + ∑ m ∈ (range n).filter (n + · ∈ S), f (n + m) := by
  rw [sum_filter, sum_filter, ← sum_range_add (fun m => if m ∈ S then f m else 0), ← two_mul, sum_ite_mem, inter_eq_right.2 h]

/-- STATUS: `VerifyRaw` on the model, for a key that is kept: its sum gives ECDSA's verdict, or the private key is among `suspects` (`Decides`). -/
theorem verify_spec (h : Suits C s) {Q : C.Point} {g t t'} (hg : Starts 1 C.G g) (ht : Tables s 1 C.G t) (ht' : Tables s 1 Q t')
    {e r σ k₁ k₂ w R} (H : Halves C e r σ k₁ k₂ w R) : Decides C ⟨s, none⟩ Q e r σ k₁ k₂ (verifySum C s g t t' k₁ k₂) := by
  obtain ⟨f, a, -⟩ := h
  obtain ⟨t₀, b, st, e₀, -⟩ := begun hg ht f.count.1
  obtain ⟨E, p, e₁, o⟩ := rows_public f a b ht' H.lt.1 H.lt.2
  have K := rows_holds f ht ht' 2 (k₁ + s.ahead C.n) (k₂ + s.offset C.n)
  obtain ⟨E', p', e₂, k⟩ := rowsSum_spec (K := C.F) (a := -3) (b := C.b) two_ne three_ne a.1 (n := 2 * s.count) (by have := f.count.1; omega) g.1 K.1
  rw [a.add, st, ← e₀] at e₁
  have zero : E = 0 → E' = 0 := fun c => by simpa [c] using (Prod.ext_iff.1 (Prod.ext_iff.1 (e₂.symm.trans e₁)).2).1
  simp only [verifySum, summed_eq, e₁]
  refine H.decides (by simp [hg.2, Ops.raise, ops, ringOps]) (fun k0 c => suspect ?_ fun all => (k 1 _ _ one_ne_zero K hg.1).1.2 ?_ (zero c)) o <;>
    simp only [relations, List.forall_mem_append, List.forall_mem_flatMap, List.mem_range] at *
  · refine ⟨fun j hj => ?_, ?_⟩
    · have := (tree_iff ((pair C.G 0).prod (pair 0 C.G)) (n := 2 * s.count)).2 ((thinOk_iff _ _ ([·]) _).1 (by
        simp only [List.map_singleton, List.sum_singleton]
        refine Apart.thin _ (f := fun m => (pair C.G 0).prod (pair 0 C.G) (if m < s.count then (weight s (k₁ + s.ahead C.n) m j, 0) else (0, weight s (k₂ + s.offset C.n) (m % s.count) j)))
          (fun S T ⟨m, hm⟩ _ d u v => ?_) (by have := f.count.1; omega)
        have side (S : Finset ℕ) (u : S ⊆ range (2 * s.count)) : ∑ m ∈ S, (pair C.G 0).prod (pair 0 C.G) (if m < s.count then (weight s (k₁ + s.ahead C.n) m j, 0) else (0, weight s (k₂ + s.offset C.n) (m % s.count) j)) =
            (∑ m ∈ (range s.count).filter (· ∈ S), s.part C.G (k₁ + s.ahead C.n) m j, ∑ m ∈ (range s.count).filter (s.count + · ∈ S), s.part C.G (k₂ + s.offset C.n) m j) := by
          rw [split_rows _ u, sum_congr rfl fun m hm => by rw [if_pos (mem_range.1 (mem_filter.1 hm).1)],
            sum_congr (s₁ := (range s.count).filter (s.count + · ∈ S)) rfl fun m hm => by rw [if_neg (by omega), Nat.add_mod_left, Nat.mod_eq_of_lt (mem_range.1 (mem_filter.1 hm).1)]]
          simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, weight, Shape.part, Shape.point_apply]
        rw [side S u, side T v]
        have lt := mem_range.1 (u hm)
        by_cases c : m < s.count
        · have := f.apart' C.G_ne_zero (k₁ + s.ahead C.n) j (S := (range s.count).filter (· ∈ S)) (T := (range s.count).filter (· ∈ T)) (m := m) (by simp [c, hm])
            (disjoint_filter.2 fun _ _ x => disjoint_left.1 d x) (filter_subset ..)
          exact ⟨fun z => this.1 (congrArg Prod.fst z), fun z => this.2 (congrArg Prod.fst z)⟩
        · have := f.apart' C.G_ne_zero (k₂ + s.offset C.n) j (S := (range s.count).filter (s.count + · ∈ S)) (T := (range s.count).filter (s.count + · ∈ T)) (m := m - s.count)
            (by simp [Nat.add_sub_cancel' (Nat.le_of_not_lt c), hm]; omega) (disjoint_filter.2 fun _ _ x => disjoint_left.1 d x) (filter_subset ..)
          exact ⟨fun z => this.1 (congrArg Prod.snd z), fun z => this.2 (congrArg Prod.snd z)⟩))
      exact fun r hr => by simpa [Prod.ext_iff, not_and_or, -not_and] using this r hr
    · obtain ⟨ρ, top, G⟩ := f.steps a C.G_ne_zero H.lt.1
      obtain ⟨c, hc⟩ : ∃ c, s.columns = c + 1 := ⟨_, (Nat.sub_add_cancel f.columns).symm⟩
      have := (climb_iff ((pair C.G 0).prod (pair 0 C.G)) (T := fun j => (s.col (k₁ + s.ahead C.n) 0 s.count j, s.col (k₂ + s.offset C.n) 0 s.count j)) (j := s.columns) (R := (2, 0))).2 (by
        have := climbOk_of (T := fun j => (s.col (k₁ + s.ahead C.n) 0 s.count j • C.G, s.col (k₂ + s.offset C.n) 0 s.count j • C.G))
          (ρ := fun i => (ρ i • C.G, acc (s.col (k₂ + s.offset C.n) 0 s.count) c i • C.G)) s.columns fun i hi =>
          ⟨by rw [(G i hi).1, acc_succ _ (show i ≤ c by omega), Prod.ext_iff]; constructor <;> simp only [Prod.smul_mk, Prod.mk_add_mk] <;> module, fun z => (G i hi).2.1 (congrArg Prod.fst z),
            fun z => f.acc_not_dvd hc H.lt.2 (show i ≤ c by omega) (fun _ => k0) ((C.zsmul_eq_zero_iff C.G_ne_zero _).1 (congrArg Prod.snd z))⟩
        rw [top] at this
        simpa [acc, hc] using this)
      exact fun r hr => by simpa [Prod.ext_iff, not_and_or, -not_and] using this r hr
  · refine ⟨fun _ j hj x hx => ?_, climb_congr (fun j hj => (s.column hj).2) (by simpa [two_zsmul, two_nsmul] using (climb_iff _).1 all.2)⟩
    have := (tree_iff _).1 (all.1 j hj) x hx
    have e (m) : s.cell C.G Q (k₁ + s.ahead C.n) (k₂ + s.offset C.n) (s.columns * m + j) =
        pair C.G Q (if m < s.count then (weight s (k₁ + s.ahead C.n) m j, 0) else (0, weight s (k₂ + s.offset C.n) (m % s.count) j)) := by
      simp only [Shape.cell, Nat.mul_add_div (Nat.zero_lt_of_lt hj), Nat.div_eq_of_lt hj, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, add_zero]
      split <;> rename_i c <;> simp [weight, Shape.part, Shape.point_apply, Nat.mod_eq_of_lt, c]
    simpa only [e] using this

/-- STATUS: `VerifyRaw` on the model, for a key that is seen once: its sum meets `Decides` too. -/
theorem verifyOnce_spec {s'} (h : Suits C s) (h' : Suits C s') (fit : 2 ≤ s.count ∧ s'.count = 1 ∧ s.columns < s'.columns) {Q : C.Point} (hQ : Q ≠ 0) {F g t t'} (hF : F ≠ 0)
    (ht : Tables s 1 C.G t) (hg : Starts F Q g) (ht' : Tables s' F Q t')
    {e r σ k₁ k₂ w R} (H : Halves C e r σ k₁ k₂ w R) : Decides C ⟨s, some s'⟩ Q e r σ k₁ k₂ (verifyOnce C s s' g t t' k₁ k₂) := by
  obtain ⟨f, a, -⟩ := h
  obtain ⟨f', a', -⟩ := h'
  obtain ⟨t₀, b, st, -, e₀⟩ := begun hg ht' f'.count.1
  obtain ⟨E, p, e₁, o⟩ := rows_both f a f' a' fit.1 fit.2.1 fit.2.2 hF ht b H.lt.1 H.lt.2
  have K := rows_holds f ht ht 1 (k₁ + s.offset C.n) (k₁ + s.offset C.n)
  have K' := rows_holds f' ht' ht' 1 (k₂ + s'.ahead C.n) (k₂ + s'.ahead C.n)
  have l : _ = s'.columns := K'.1.trans (by simp [fit.2.1])
  obtain ⟨D, p', e₂, k⟩ := bothSum_spec (K := C.F) (a := -3) (b := C.b) two_ne three_ne a.1 (n := 1 * s.count) (by omega) K.1 (l ▸ fit.2.2) g.1 F
  rw [a.add, st, ← e₀] at e₁
  have zero : E = 0 → D = 0 := fun c => by simpa [c, hF] using (Prod.ext_iff.1 (Prod.ext_iff.1 (e₂.symm.trans e₁)).2).1
  have whole {P : C.Point} (hP : P ≠ 0) (k0 : k₂ ≠ 0) := climb_split (c := s.columns) (k := s'.columns - s.columns) (Nat.add_sub_cancel' fit.2.2.le ▸ f'.climbOk a' hP H.lt.2 k0)
  have cell (j) (hj : j < s'.columns) : s'.cell Q Q (k₂ + s'.ahead C.n) (k₂ + s'.ahead C.n) j = s'.col (k₂ + s'.ahead C.n) 0 s'.count j • Q := by
    simpa [fit.2.1] using (s'.column (P := Q) (Q := Q) (u := k₂ + s'.ahead C.n) (u' := k₂ + s'.ahead C.n) hj).1
  simp only [verifyOnce, hg.2, e₁]
  refine H.decides rfl (fun k0 c => suspect ?_ fun all => (k _ _ _ hF K (K'.1 ▸ K') hg.1).1.2 ?_ (zero c)) o <;>
    simp only [relations, List.forall_mem_append, List.forall_mem_flatMap, List.mem_range] at *
  · refine ⟨fun j _ r hr => .inl ?_, fun r hr => .inr ((climb_iff (pair 0 C.G)).2 ?_ r hr)⟩
    · have : s.col (k₁ + s.offset C.n) 0 s.count j • C.G ≠ 0 := fun z => not_dvd_odd (f.col_odd _ j f.count.1)
        ((Fits.col_le ..).trans_lt (by exact_mod_cast f.small)) ((C.zsmul_eq_zero_iff C.G_ne_zero _).1 z)
      exact (either_iff _).2 (by simpa [SmallBase.Fine]) r hr
    · simpa only [pair_right, climb_smul] using (whole C.G_ne_zero k0).2
  · rw [l]
    refine ⟨fun n => (colsOk_iff n).2 (fun j hj => Apart.thin _ (fun S T x y d u v => ?_) n) n, fun j hj => ?_,
      climb_congr (fun j hj => cell _ (by omega)) (whole hQ k0).1, climb_congr (fun j hj => by rw [(s.column hj).1, cell j (by omega)]) ?_⟩
    · rw [one_mul] at u v
      rw [sum_congr rfl fun m hm => (s.cell_at hj (mem_range.1 (u hm))).1, sum_congr rfl fun m hm => (s.cell_at hj (mem_range.1 (v hm))).1]
      exact f.apart C.G_ne_zero _ j S T x y d u v
    · rw [(s.column hj).1, cell j (by omega)]; simpa using (either_iff _).1 (all.1 j hj)
    · have := (climb_iff _).1 all.2
      rw [pair_apply, zero_zsmul, zero_add, climb_smul] at this
      rw [climb_eq, sum_congr rfl fun j hj => by rw [cell _ (by have := mem_range.1 hj; omega)], ← climb_eq]
      exact this

/-- What `sum` gives `multiple` for the half scalar `k`. -/
def product (C : Curve) (s : Shape) (g : Ops.Head C.F) (t : List (List (C.F × C.F))) (k : ℕ) : Ops.Head C.F :=
  (ops C).summed s.columns g ((ops C).rows s 1 t t (k + s.ahead C.n) (k + s.ahead C.n))

/-- STATUS: for a shape with `Suits`, no secret scalar meets equal x-coordinates, and the sum is [k]P at a nonzero scale.  `H` is the constant `half`, `k'` what `mul` gives, `R` the number by which it divides. -/
theorem product_spec (h : Suits C s) {P : C.Point} (hP : P ≠ 0) {F g t} (hF : F ≠ 0) (hg : Starts F P g) (ht : Tables s F P t)
    {k' : ℕ} {k H R : C.S} (hk : k ≠ 0) (hR : R ≠ 0) (hH : 2 * H = R) (hk' : k' < C.n) (e₁ : k' * R = k * H) :
    2 * (k' : C.S) = k ∧ ∃ E x y, E ≠ 0 ∧ IsAff (k • P) x y ∧ product C s g t k' = ((x * E ^ 2, 2 * y * E ^ 3), E ^ 2, E ^ 3) := by
  have q : 2 * (k' : C.S) = k := by apply mul_right_cancel₀ hR; linear_combination 2 * e₁ + k * hH
  obtain ⟨t₀, b, st, -, e₀⟩ := begun hg ht h.1.count.1
  obtain ⟨E, r, z, e, x, y, i, rfl⟩ := rows_secret h.1 h.2.1 hP hF b hk' fun z => hk (by rw [← q, z]; simp)
  refine ⟨q, F * E, x, y, mul_ne_zero hF z, q ▸ i, ?_⟩
  simp only [product, summed_eq, e₀, ← st, e, hg.2]
  simp only [Ops.raise, ops, ringOps, Prod.mk.injEq, true_and]
  constructor <;> ring

/-- What `multiple` returns without the y-coordinate, and with it. -/
def abscissa (r : Ops.Head C.F) : C.F := r.1.1 * r.2.1⁻¹
def affinePoint (r : Ops.Head C.F) : C.F × C.F := (ops C).nth ((ops C).affine ([r.1], r.2) r.2.2⁻¹) 0

variable (h : Suits C s) {P : C.Point} {F : C.F} {g t} (hF : F ≠ 0) {k' : ℕ} {k H R : C.S} (hk : k ≠ 0) (hR : R ≠ 0) (hH : 2 * H = R) (hk' : k' < C.n) (e₁ : k' * R = k * H)
include h hF hk hR hH hk' e₁

/-- STATUS: `ECDHWith` on the model gives the shared secret, and its check does not fail. -/
theorem ecdh_spec (hP : P ≠ 0) (hg : Starts F P g) (ht : Tables s F P t) : C.EcdhSecret k P (abscissa (product C s g t k')) ∧ (product C s g t k').2.1 ≠ 0 := by
  obtain ⟨-, E, x, y, z, i, e⟩ := product_spec h hP hF hg ht hk hR hH hk' e₁
  rw [e, abscissa, mul_inv_cancel_right₀ (pow_ne_zero 2 z)]
  exact ⟨⟨y, i⟩, pow_ne_zero 2 z⟩

/-- STATUS: `signWith` on the model: for every nonce in `[1, n - 1]`, `r` and `σ` are ECDSA's numbers. `a` and `σ` are what `mul` gives,
`w` what `inverse` gives, and `D` the stored key. -/
theorem sign_values (hg : Starts F C.G g) (ht : Tables s F C.G t) {key e D a w σ : C.S} (hD : D = key * R) :
    let r : C.S := (abscissa (product C s g t k')).val
    C.XModN (k • C.G) r ∧ (a * R = r * D → 2 * w * k' = R → σ * R = (a + e) * w → σ = k⁻¹ * (e + r * key)) := by
  intro r
  have q := (product_spec h C.G_ne_zero hF hg ht hk hR hH hk' e₁).1
  obtain ⟨⟨y, i⟩, -⟩ := ecdh_spec h hF hk hR hH hk' e₁ C.G_ne_zero hg ht
  refine ⟨⟨_, y, i, rfl⟩, fun e₂ e₃ e₄ => ?_⟩
  have ea : a = r * key := by apply mul_right_cancel₀ hR; rw [e₂, hD]; ring
  rw [eq_inv_mul_iff_mul_eq₀ hk]; apply mul_right_cancel₀ hR
  linear_combination k * e₄ + (a + e) * e₃ - (a + e) * w * q + R * ea

/-- STATUS: `multiply` on the model: the reduced coordinates of `[k] G`. -/
theorem point_spec (hg : Starts F C.G g) (ht : Tables s F C.G t) :
    let q := affinePoint (product C s g t k')
    ∃ y : C.F, IsAff (k • C.G) q.1 y ∧ (q.2.val + if q.2.val % 2 = 1 then C.p else 0) / 2 = y.val := by
  obtain ⟨-, E, x, y, z, i, e⟩ := product_spec h C.G_ne_zero hF hg ht hk hR hH hk' e₁
  have : affinePoint (product C s g t k') = (x, 2 * y) := by
    simp only [e, affinePoint, Ops.affine, Ops.nth, Ops.raise, ops, ringOps, List.map_cons, List.getD_cons_zero, Prod.mk.injEq]; constructor <;> field_simp
  refine ⟨y, this ▸ i, ?_⟩
  simp only [this, two_mul, ZMod.val_add]
  have lt := ZMod.val_lt y
  have := C.p_mod_four
  by_cases c : y.val + y.val < C.p
  · rw [Nat.mod_eq_of_lt c]; split <;> omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt c), Nat.mod_eq_of_lt (show y.val + y.val - C.p < C.p by omega)]; split <;> omega

end NistP.GoSmall
