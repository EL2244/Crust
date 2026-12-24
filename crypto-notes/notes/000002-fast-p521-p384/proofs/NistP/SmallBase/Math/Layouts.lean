import NistP.SmallBase.Math.Rows
/-! # Sums without a start: from the top column down, and with each column as two sums -/
namespace NistP.SmallBase
open Finset

section group
variable {G : Type} [AddCommGroup G]

/-- The points and their number after the levels that leave four -/
def folds : ℕ → (ℕ → G) → ℕ → ℕ → G
  | 0, f, _ => f
  | d + 1, f, n => if n ≤ 4 then f else folds d (fold f (n / 2) (n - n / 2)) (n - n / 2)
def remain : ℕ → ℕ → ℕ
  | 0, n => n
  | d + 1, n => if n ≤ 4 then n else remain d (n - n / 2)

theorem map_folds {H : Type} [AddCommGroup H] (φ : G →+ H) : ∀ d (f : ℕ → G) n i, φ (folds d f n i) = folds d (φ <| f ·) n i
  | 0, _, _, _ => rfl
  | d + 1, f, n, i => by
    simp only [folds]; split
    · rfl
    · rw [map_folds φ d]; congr 1; funext j; unfold fold; split <;> simp

theorem sum_folds : ∀ d (f : ℕ → G) n, ∑ i ∈ range (remain d n), folds d f n i = ∑ i ∈ range n, f i
  | 0, _, _ => rfl
  | d + 1, f, n => by
    simp only [folds, remain]; split
    · rfl
    · rw [sum_folds d, sum_fold_all f (by omega), show n - n / 2 + n / 2 = n by omega]

/-- R ← (R + A) + (R + B), or A + B at first -/
def up : Option G → List (ℕ → G) → G
  | R, [] => R.getD 0
  | R, T :: l => up (some (2 • R.getD 0 + (T 0 + T 2 + (T 1 + T 3)))) l
def UpOk : Option G → List (ℕ → G) → Prop
  | _, [] => True
  | R, T :: l => (Fine (T 0) (T 2) ∧ Fine (T 1) (T 3) ∧ R.elim (Fine (T 0 + T 2) (T 1 + T 3)) fun r => Fine r (T 0 + T 2) ∧ Fine r (T 1 + T 3) ∧ Fine (r + (T 0 + T 2)) (r + (T 1 + T 3))) ∧
      UpOk (some (2 • R.getD 0 + (T 0 + T 2 + (T 1 + T 3)))) l

theorem up_of {T : ℕ → ℕ → G} {ρ : ℕ → G} : ∀ j : ℕ, (∀ i < j, ρ i = 2 • ρ (i + 1) + (T i 0 + T i 2 + (T i 1 + T i 3)) ∧ Fine (T i 0) (T i 2) ∧ Fine (T i 1) (T i 3) ∧
      Fine (ρ (i + 1)) (T i 0 + T i 2) ∧ Fine (ρ (i + 1)) (T i 1 + T i 3) ∧ Fine (ρ (i + 1) + (T i 0 + T i 2)) (ρ (i + 1) + (T i 1 + T i 3))) →
    UpOk (some (ρ j)) ((List.range j).reverse.map T) ∧ up (some (ρ j)) ((List.range j).reverse.map T) = ρ 0
  | 0, _ => ⟨trivial, rfl⟩
  | j + 1, h => by
    obtain ⟨e, H⟩ := h j (by omega)
    have := up_of j fun i hi => h i (by omega)
    simp only [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons, UpOk, up, Option.getD_some, Option.elim, ← e]
    exact ⟨⟨H, this.1⟩, this.2⟩

/-- Signs at different teeth, and at some tooth below t -/
def Split (A : ℕ → ℕ → ℤ) (n t : ℕ) : Prop := ∀ i < n, (∀ v, |A i v| ≤ 1 ∧ ∀ j < n, i ≠ j → A i v = 0 ∨ A j v = 0) ∧ ∃ v < t, A i v ≠ 0

theorem Split.fold {A k o t} (h : Split A (o + k) t) (ko : k ≤ o) : Split (fold A k o) o t := fun i hi => by
  have z (v) {x y} (hx : x < o + k) (hy : y < o + k) (e : x ≠ y) := ((h x hx).1 v).2 y hy e
  refine ⟨fun v => ⟨?_, fun j hj e => ?_⟩, ?_⟩
  · unfold SmallBase.fold; split
    · rcases z v (x := i) (y := o + i) (by omega) (by omega) (by omega) with e | e <;> simp only [Pi.add_apply, e, zero_add, add_zero]
      exacts [((h _ (by omega)).1 v).1, ((h _ (by omega)).1 v).1]
    · exact ((h _ (by omega)).1 v).1
  · have := z v (x := i) (y := j) (by omega) (by omega) e
    unfold SmallBase.fold; split <;> split <;> try simp only [Pi.add_apply]
    · have := z v (x := i) (y := o + j) (by omega) (by omega) (by omega); have := z v (x := o + i) (y := j) (by omega) (by omega) (by omega)
      have := z v (x := o + i) (y := o + j) (by omega) (by omega) (by omega); omega
    · have := z v (x := o + i) (y := j) (by omega) (by omega) (by omega); omega
    · have := z v (x := i) (y := o + j) (by omega) (by omega) (by omega); omega
    · exact this
  · obtain ⟨v, hv, e⟩ := (h i (by omega)).2
    refine ⟨v, hv, ?_⟩
    unfold SmallBase.fold; split
    · have := z v (x := i) (y := o + i) (by omega) (by omega) (by omega); simp only [Pi.add_apply]; omega
    · exact e

theorem Split.folds {t} : ∀ d {A n}, Split A n t → Split (folds d A n) (remain d n) t
  | 0, _, _, h => h
  | d + 1, A, n, h => by
    simp only [SmallBase.folds, remain]; split
    · exact h
    · exact folds d (Split.fold (by rwa [show n - n / 2 + n / 2 = n by omega]) (by omega))
end group

section field
variable {K : Type} [Field K] [DecidableEq K] {a b : K} (h2 : (2 : K) ≠ 0)
include h2

/-- STATUS: the denominator of a sum from the top column is zero exactly if an addition on the way fails. -/
theorem topSum_spec (h3 : (3 : K) ≠ 0) {c n : ℕ} (hc : 1 ≤ c) (hn : 2 ≤ n) {ps : List (K × K)} (l : ps.length = (c + 1) * n) :
    ∃ E r, (ringOps K).topSum (c + 1) ps = (r, E ^ 2, E ^ 3) ∧ ∀ (F : K) (f : ℕ → Pt a b), F ≠ 0 → Holds F f ((c + 1) * n) ps →
      let T j := ∑ m ∈ range n, f ((c + 1) * m + j)
      (E ≠ 0 ↔ ColsOk f (c + 1) n ∧ ClimbOk T c (T c)) ∧ (E ≠ 0 → Over (F * E) (climb T c (T c)) r) := by
  obtain ⟨Z, z1, z2, z3⟩ := cols_spec (a := a) (b := b) h2 (c := c + 1) (by omega) hn l
  simp only [Ops.topSum, show ((ringOps K).one, (ringOps K).one) = ((1 : K) ^ 2, (1 : K) ^ 3) by simp [ringOps], Nat.add_sub_cancel]
  generalize (ringOps K).cols _ ps = t at z1 z2 z3
  have lt : (t.1.take c).length = c := by simp [z2]
  obtain ⟨D, r, e, H⟩ := chainUp_spec (a := a) (b := b) h2 h3 false ((ringOps K).nth t.1 c) (E := 1) (fun _ => rfl) (ts := t.1.take c) (List.ne_nil_of_length_pos (by omega))
  refine ⟨Z * D, r, by simp only [e]; simp only [z1, Ops.raise, ringOps, mul_pow, one_mul], fun F f hF h => ?_⟩
  obtain ⟨y1, y2⟩ := z3 F f hF h
  have k (z : Z ≠ 0) := H (F * Z) _ _ (by simp [hF, z]) (by simpa using (y2 z).nth (Nat.lt_succ_self c)) (by rw [lt]; exact (y2 z).take (Nat.le_succ c))
  simp only [lt, one_mul, mul_assoc] at k
  exact ⟨by rw [mul_ne_zero_iff, ← y1]; exact and_congr_right fun z => (k z).1, fun z => (k (left_ne_zero_of_mul z)).2 (right_ne_zero_of_mul z)⟩

theorem thin4_spec : ∀ (d : ℕ) (ps : List (K × K)) (z F : K) (f : ℕ → Pt a b), F ≠ 0 → Holds F f ps.length ps → Apart f ps.length →
    ∃ D, D ≠ 0 ∧ ((ringOps K).thin4 d (ps, z)).2 = z * D ∧ Holds (F * D) (folds d f ps.length) (remain d ps.length) ((ringOps K).thin4 d (ps, z)).1
  | 0, _, _, _, _, _, h, _ => ⟨1, one_ne_zero, (mul_one _).symm, by simpa [Ops.thin4, folds, remain] using h⟩
  | d + 1, ps, z, F, f, hF, h, A => by
    simp only [Ops.thin4, folds, remain]
    split
    · exact ⟨1, one_ne_zero, (mul_one _).symm, by simpa using h⟩
    obtain ⟨k, o, hk, ho, n, ko⟩ : ∃ k o, ps.length / 2 = k ∧ ps.length - k = o ∧ ps.length = o + k ∧ k ≤ o := ⟨_, _, rfl, rfl, by omega, by omega⟩
    rw [hk, ho]
    have lz : ((ps.take k).zip (ps.drop o)).length = k := by simp; omega
    obtain ⟨e, l, H⟩ := adds_spec (a := a) (b := b) h2 false (ps := (ps.take k).zip (ps.drop o)) (List.ne_nil_of_length_pos (by omega)) ((ps.take o).drop k)
    generalize (ringOps K).adds _ _ _ = r at e l H
    simp only [lz, Bool.false_eq_true, if_false, one_mul] at l H
    rw [List.map_fst_zip (by simp; omega), List.map_snd_zip (by simp; omega)] at H
    have ln : (r.1 ++ r.2.1).length = o := by simp [l, e]; omega
    obtain ⟨i1, i2⟩ := H F f (fun i => f (o + i)) hF (h.take (by omega)) (by simpa [n] using h.drop o)
    have z0 := i1.2 fun i hi => A.pair (by omega) (by omega) (by omega)
    obtain ⟨D, D0, e', H'⟩ := thin4_spec d (r.1 ++ r.2.1) (z * r.2.2) (F * r.2.2) (fold f k o) (mul_ne_zero hF z0) (by
      have := (i2 z0).append (e ▸ ((h.take (k := o) (by omega)).drop k).raise (D := r.2.2))
      rw [l, show k + (o - k) = o by omega] at this
      exact ln.symm ▸ this.congr fun i _ => by
        unfold fold; split
        · rfl
        · congr 1; omega) (ln.symm ▸ Apart.fold (n ▸ A))
    exact ⟨r.2.2 * D, mul_ne_zero z0 D0, by rw [← mul_assoc]; exact e', by rw [← mul_assoc]; rw [ln] at H'; exact H'⟩

theorem Over.meet {F l Q E : K} (hF : F ≠ 0) (hl : l ≠ 0) {P P' : Pt a b} {p q} (hp : Over F P p) (hq : Over F P' q) (f : Fine P P') (e : Q = l * (p.1 - q.1)) (e' : E = F * (Q + Q)) :
    p.1 - q.1 ≠ 0 ∧ Over E (P + P') ((ringOps K).meet Q l p q) := by
  have n : p.1 - q.1 ≠ 0 := by rw [← neg_sub, neg_ne_zero]; exact (hp.fine_iff hF hq).2 f
  exact ⟨n, e' ▸ hp.secant h2 hF (e ▸ mul_ne_zero hl n) hq e.symm⟩

/-- STATUS: if no chord fails, the columns as two sums give the point that `up` names, at a scale that is not zero. -/
theorem twoUp_spec {F : K} (hF : F ≠ 0) : ∀ {l : List (List (K × K) × K)} {Ts : List (ℕ → Pt a b)}, List.Forall₂ (fun t T => t.2 ≠ 0 ∧ Holds (F * t.2) T 4 t.1) l Ts → ∀ R r z, z ≠ 0 → UpOk R Ts →
    (R = none ∧ r = none ∧ l ≠ [] ∨ ∃ P p, R = some P ∧ r = some p ∧ Over (F * (l.head?.elim 1 (ringOps K).ahead4 * z)) P p) →
    ((ringOps K).twoUp r z l).2 ≠ 0 ∧ Over (F * ((ringOps K).twoUp r z l).2) (up R Ts) ((ringOps K).twoUp r z l).1
  | _, _, .nil, _, _, _, z0, _, h => by
    obtain ⟨-, -, h⟩ | ⟨P, p, rfl, rfl, o⟩ := h
    · exact absurd rfl h
    · exact ⟨z0, by simpa [Ops.twoUp, up] using o⟩
  | t :: l, T :: Ts, .cons ⟨d0, H⟩ rest, R, r, z, z0, ⟨⟨f0, f1, f2⟩, ok⟩, h => by
    have FD := mul_ne_zero hF d0
    have n0 : ((ringOps K).nth t.1 0).1 - ((ringOps K).nth t.1 2).1 ≠ 0 := by rw [← neg_sub, neg_ne_zero]; exact ((H.nth (by decide)).fine_iff FD (H.nth (by decide))).2 f0
    have n1 : ((ringOps K).nth t.1 1).1 - ((ringOps K).nth t.1 3).1 ≠ 0 := by rw [← neg_sub, neg_ne_zero]; exact ((H.nth (by decide)).fine_iff FD (H.nth (by decide))).2 f1
    have g0 : l.head?.elim 1 (ringOps K).ahead4 ≠ 0 := by
      rcases rest with _ | @⟨u, U, _, _, ⟨e0, J⟩, _⟩
      · exact one_ne_zero
      have FE := mul_ne_zero hF e0
      have x := ((J.nth (i := 0) (by decide)).fine_iff FE (J.nth (i := 2) (by decide))).2 ok.1.1
      have y := ((J.nth (i := 1) (by decide)).fine_iff FE (J.nth (i := 3) (by decide))).2 ok.1.2.1
      rw [← neg_sub, neg_ne_zero] at x y
      simpa [Ops.ahead4, Ops.dbl, ringOps, ← two_mul, h2, e0, Ops.nth] using And.intro x y
    simp only [Ops.twoUp, up, show (ringOps K).one = 1 from rfl, show (ringOps K).sub = (· - ·) from rfl, show (ringOps K).mul = (· * ·) from rfl]
    simp only [List.head?_cons, Option.elim_some] at h
    have ea : (ringOps K).ahead4 t = 2 * ((((ringOps K).nth t.1 0).1 - ((ringOps K).nth t.1 2).1) * (((ringOps K).nth t.1 1).1 - ((ringOps K).nth t.1 3).1)) * t.2 := by
      simp only [Ops.ahead4, Ops.dbl, show (ringOps K).sub = (· - ·) from rfl, show (ringOps K).mul = (· * ·) from rfl, show (ringOps K).add = (· + ·) from rfl]; ring
    have A := (Over.meet h2 FD (mul_ne_zero n1 z0) (H.nth (i := 0) (by decide)) (H.nth (i := 2) (by decide)) f0 (E := F * ((ringOps K).ahead4 t * z))
      (Q := (((ringOps K).nth t.1 0).1 - ((ringOps K).nth t.1 2).1) * (((ringOps K).nth t.1 1).1 - ((ringOps K).nth t.1 3).1) * z) (by ring) (by rw [ea]; ring)).2
    have B := (Over.meet h2 FD (mul_ne_zero n0 z0) (H.nth (i := 1) (by decide)) (H.nth (i := 3) (by decide)) f1 (E := F * ((ringOps K).ahead4 t * z))
      (Q := (((ringOps K).nth t.1 0).1 - ((ringOps K).nth t.1 2).1) * (((ringOps K).nth t.1 1).1 - ((ringOps K).nth t.1 3).1) * z) (by ring) (by rw [ea]; ring)).2
    have y0 : (ringOps K).ahead4 t * z ≠ 0 := by simp [ea, h2, n0, n1, d0, z0]
    generalize (ringOps K).meet _ _ _ ((ringOps K).nth t.1 2) = p at A
    generalize (ringOps K).meet _ _ _ ((ringOps K).nth t.1 3) = q at B
    generalize (ringOps K).ahead4 t * z = Y at A B y0 h
    obtain ⟨g, hg⟩ : ∃ g, g = l.head?.elim 1 (ringOps K).ahead4 := ⟨_, rfl⟩
    rw [← hg] at g0 ⊢
    have last {X : K} (x0 : X ≠ 0) {U V : Pt a b} {u v} (hu : Over (F * X) U u) (hv : Over (F * X) V v) (f : Fine U V) :
        (ringOps K).dbl X * (u.1 - v.1) ≠ 0 ∧ Over (F * (g * ((ringOps K).dbl X * (u.1 - v.1)))) (U + V) ((ringOps K).meet ((u.1 - v.1) * g) g u v) :=
      have := Over.meet h2 (mul_ne_zero hF x0) g0 hu hv f (Q := (u.1 - v.1) * g) (E := F * (g * ((ringOps K).dbl X * (u.1 - v.1)))) (mul_comm ..) (by simp only [Ops.dbl, ringOps]; ring)
      ⟨by simp [Ops.dbl, ringOps, ← two_mul, h2, x0, this.1], this.2⟩
    rcases h with ⟨rfl, rfl, -⟩ | ⟨P, s, rfl, rfl, o⟩
    · have := last y0 A B f2
      exact twoUp_spec hF rest _ _ _ this.1 ok (.inr ⟨_, _, rfl, rfl, by simpa [← hg] using this.2⟩)
    obtain ⟨a1, a2, a3⟩ := f2
    have FY := mul_ne_zero hF y0
    have e0 : s.1 - p.1 ≠ 0 := by rw [← neg_sub, neg_ne_zero]; exact (o.fine_iff FY A).2 a1
    have e1 : s.1 - q.1 ≠ 0 := by rw [← neg_sub, neg_ne_zero]; exact (o.fine_iff FY B).2 a2
    have U := (Over.meet h2 FY e1 o A a1 (Q := (s.1 - p.1) * (s.1 - q.1)) (E := F * ((ringOps K).dbl Y * ((s.1 - p.1) * (s.1 - q.1)))) (mul_comm ..) (by simp only [Ops.dbl, ringOps]; ring)).2
    have V := (Over.meet h2 FY e0 o B a2 (Q := (s.1 - p.1) * (s.1 - q.1)) (E := F * ((ringOps K).dbl Y * ((s.1 - p.1) * (s.1 - q.1)))) rfl (by simp only [Ops.dbl, ringOps]; ring)).2
    have := last (by simp [Ops.dbl, ringOps, ← two_mul, h2, y0, e0, e1]) U V a3
    exact twoUp_spec hF rest _ _ _ this.1 ok (.inr ⟨_, _, rfl, rfl, by rw [← hg]; convert this.2 using 1; simp only [Option.getD_some, two_nsmul]; abel⟩)
end field

variable {C : Curve} {s : Shape}

/-- What a shape without a start has to meet (layouts.c). -/
def Topped (C : Curve) (s : Shape) : Prop := Room C s ∧ 2 ≤ s.columns ∧ 2 ≤ s.count ∧
  (if s.shift = 0 then C.n < 2 ^ (s.columns * s.teeth) else C.n < 2 ^ (s.columns * (s.teeth - 1)) ∧ 2 ^ (s.shift - 1) ≤ (2 ^ (s.columns * (s.teeth - 1)) - C.n) / 2) ∧
  if s.join = 1 then s.shift = 0 → C.n < 2 ^ (s.columns * (s.teeth - 1) + 1) else s.shift = 0 ∧ 3 * s.bound < C.n ∧ remain s.count s.count = 4

theorem acc_sum {G : Type} [AddCommGroup G] (α : ℕ → G) (c : ℕ) : acc α c 0 = ∑ j ∈ range (c + 1), 2 ^ j • α j := by simp [acc]

/-- All columns give 2k − n; and where the sum begins at the top, the last tooth has one sign there and the other below. -/
theorem Topped.all (h : Topped C s) {c t k : ℕ} (hc : s.columns = c + 1) (ht : s.teeth = t + 1) (hk : k < C.n) :
    acc (s.col (k + s.bare C.n) 0 s.count) c 0 = 2 * k - C.n ∧ (s.join = 1 → (k + s.bare C.n) / 2 ^ (s.columns * t) = 2 ^ c ∨ (k + s.bare C.n) / 2 ^ (s.columns * t) = 2 ^ c - 1) := by
  obtain ⟨r, c2, -, p, j⟩ := h
  have o := n_odd (C := C)
  have pw : 2 ^ (s.columns * s.teeth) = 2 * (2 ^ c * 2 ^ (s.columns * t)) := by rw [ht, hc]; ring
  have g : 0 < 2 ^ (s.columns * t) := by positivity
  have gc : 0 < 2 ^ c := by positivity
  by_cases z : s.shift = 0
  · rw [if_pos z] at p
    refine ⟨by rw [Shape.bare, if_pos z]; exact Fits.acc_all ⟨r, p, z⟩ hc hk, fun e => ?_⟩
    rw [if_pos e, ht, Nat.add_sub_cancel, pow_succ] at j
    have := j z
    rw [pw] at p
    rw [Shape.bare, if_pos z, pw]
    generalize 2 ^ (s.columns * t) = x at *
    obtain ⟨y, hy⟩ : ∃ y, 2 ^ c = y + 1 := ⟨_, (Nat.sub_add_cancel gc).symm⟩
    rw [hy] at p ⊢
    rw [Nat.add_sub_cancel]
    rcases le_or_gt ((y + 1) * x) (k + (2 * ((y + 1) * x) - C.n) / 2) with l | l
    · exact .inl (Nat.div_eq_of_lt_le l (by rw [add_mul (y + 1) 1]; omega))
    · exact .inr (Nat.div_eq_of_lt_le (by simp only [add_mul, one_mul] at *; omega) l)
  rw [if_neg z, ht, Nat.add_sub_cancel] at p
  obtain ⟨sc, t3⟩ := r.shifted.resolve_left z
  obtain rfl : s.shift = c := by omega
  have ev : 2 ∣ 2 ^ (s.columns * t) := dvd_pow_self 2 (Nat.mul_pos (by omega) (by omega)).ne'
  have hs : 2 ^ s.shift = 2 * 2 ^ (s.shift - 1) := by rw [← pow_succ']; congr 1; omega
  obtain ⟨u, hu⟩ : ∃ u, u = k + ((2 ^ (s.columns * t) - C.n) / 2 - 2 ^ (s.shift - 1)) := ⟨_, rfl⟩
  have lt : u < 2 ^ (s.columns * t) := by omega
  have e : k + s.bare C.n = 2 ^ (s.columns * t) * 2 ^ s.shift + u := by
    rw [Shape.bare, if_neg z, ht, Nat.add_sub_cancel, show s.columns * (t + 1) - 1 = s.columns * t + s.shift by rw [mul_add]; omega, pow_add]; omega
  have top : (k + s.bare C.n) / 2 ^ (s.columns * t) = 2 ^ s.shift := by rw [e, Nat.mul_add_div g, Nat.div_eq_of_lt lt, add_zero]
  refine ⟨?_, fun _ => .inl top⟩
  have a := Shape.acc_all (s := ⟨s.columns, t, s.count, 0, 0⟩) rfl hc lt
  have b := sum_sg (2 ^ s.shift) (s.shift + 1)
  rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))] at b
  rw [acc_sum] at a ⊢
  rw [sum_congr rfl (g := fun j => 2 ^ j • Shape.val ⟨s.columns, t, s.count, 0, 0⟩ (Shape.seg ⟨s.columns, t, s.count, 0, 0⟩ u 0 t j) + sg ((2 ^ s.shift).testBit j) * 2 ^ j * 2 ^ s.shift) fun j hj => by
    have hj := mem_range.1 hj
    rw [Shape.col, Shape.first_zero, Shape.first_count r.count.1, Shape.val_shift z ht, Shape.val_plain rfl, smul_add, Shape.seg, if_pos (by omega), ← top, Nat.testBit_div_two_pow, add_comm j]
    congr 1
    · refine congrArg _ (sum_congr rfl fun v hv => ?_)
      have hv : v < t := mem_range.1 hv
      have : s.columns * v + j < s.columns * t := lt_of_lt_of_le (b := s.columns * (v + 1)) (by rw [mul_add]; omega) (Nat.mul_le_mul_left _ hv)
      simp only [Shape.seg, e, Nat.testBit_two_pow_mul_add _ lt, if_pos this, if_pos (And.intro (Nat.zero_le v) hv), if_pos (And.intro (Nat.zero_le v) (show v < s.teeth by omega))]
    · simp only [smul_eq_mul, nsmul_eq_mul]; push_cast; ring, sum_add_distrib, a, ← sum_mul, b]
  have : ((2 : ℤ) ^ (s.columns * t)) = ((2 ^ (s.columns * t) : ℕ) : ℤ) := by push_cast; rfl
  have : ((2 : ℤ) ^ s.shift) = ((2 ^ s.shift : ℕ) : ℤ) := by push_cast; rfl
  simp only [pow_succ]; push_cast; omega

theorem acc_val (α : ℕ → ℕ → ℤ) (c i : ℕ) : acc (fun j => s.val (α j)) c i = s.val fun v => acc (α · v) c i := by
  simp only [acc, ← map_nsmul, ← map_sum]; congr 1; funext v; simp

/-- The accumulator is odd and small. -/
theorem acc_small (h : Room C s) {u c k : ℕ} (all : acc (s.col u 0 s.count) c 0 = 2 * k - C.n) (hk : k < C.n) (h0 : k ≠ 0) {i} (hi : i ≤ c) :
    acc (s.col u 0 s.count) c i % 2 = 1 ∧ |acc (s.col u 0 s.count) c i| < C.n ∧ 2 * |acc (s.col u 0 s.count) c (i + 1)| ≤ C.n + s.bound := by
  have sm := h.small
  have two := two_abs_acc_le (S := s.bound) (n := C.n) (Fits.col_le u 0 s.count) (by omega) (top := c) (by rw [all, abs_le]; omega)
  refine ⟨acc_odd (fun j => h.col_odd _ j h.count.1) hi, ?_, two i hi⟩
  match i with
  | 0 => rw [all, abs_lt]; omega
  | i + 1 => have := two i (by omega); omega

/-- From the top column down no step meets R = T or 2R = −T. -/
theorem Topped.climbOk (h : Topped C s) (j1 : s.join = 1) {c k : ℕ} (hc : s.columns = c + 1) {P : C.Point} (hP : P ≠ 0) (hk : k < C.n) (h0 : k ≠ 0) :
    ClimbOk (fun j => s.col (k + s.bare C.n) 0 s.count j • P) c (s.col (k + s.bare C.n) 0 s.count c • P) := by
  have r := h.1
  obtain ⟨t, ht⟩ : ∃ t, s.teeth = t + 1 := ⟨s.teeth - 1, by have := r.teeth; omega⟩
  obtain ⟨all, top⟩ := h.all hc ht hk
  generalize k + s.bare C.n = u at all top ⊢
  rw [← acc_top (s.col u 0 s.count) c]
  refine climbOk_of (ρ := fun i => acc (s.col u 0 s.count) c i • P) c fun i hi => ⟨by rw [acc_succ _ hi.le]; module, ?_, ?_⟩
  case refine_2 => rw [Ne, C.zsmul_eq_zero_iff hP]; exact not_dvd_odd (acc_small r all hk h0 hi.le).1 (acc_small r all hk h0 hi.le).2.1
  rw [← sub_ne_zero, ← sub_smul, Ne, C.zsmul_eq_zero_iff hP]
  have a := (acc_small r all hk h0 hi.le).2.2
  have := (acc_small r all hk h0 (i := i + 1) hi).1
  have := r.col_odd u i r.count.1
  have b := abs_le.1 (Fits.col_le (s := s) u 0 s.count i)
  have := r.small; have := n_odd (C := C)
  refine not_dvd_two (by rw [abs_lt]; rcases abs_cases (acc (s.col u 0 s.count) c (i + 1)) with e | e <;> omega) ?_ (by omega) (by omega)
  let α (j v : ℕ) := s.seg u (s.first 0) (s.first s.count) j v
  have sgn (j v) (hv : v < s.teeth) : α j v = sg (u.testBit (s.columns * v + j)) := if_pos (by simpa [Shape.first_zero, Shape.first_count r.count.1] using hv)
  rw [show acc (s.col u 0 s.count) c (i + 1) - s.col u 0 s.count i = s.val fun v => acc (α · v) c (i + 1) - α i v from (congrArg (· - _) (acc_val α c _)).trans (map_sub s.val ..).symm]
  have size (v) : |acc (α · v) c (i + 1) - α i v| ≤ 2 ^ c := by
    have x := abs_lt.1 (abs_acc_lt (fun j => s.abs_seg_le u (s.first 0) (s.first s.count) j v) c (i + 1))
    have y := abs_le.1 (s.abs_seg_le u (s.first 0) (s.first s.count) i v)
    have : (2 : ℤ) ^ (c + 1 - (i + 1)) ≤ 2 ^ c := pow_le_pow_right₀ (by decide) (by omega)
    rw [abs_le]; simp only [α]; omega
  obtain ⟨σ, hσ, low, high⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ (∀ j < c, α j t = -σ) ∧ α c t = σ := by
    simp only [sgn _ t (by omega), add_comm (s.columns * t), ← Nat.testBit_div_two_pow]
    rcases top j1 with e | e <;> rw [e]
    · exact ⟨1, .inl rfl, fun j hj => by simp [Nat.testBit_two_pow_of_ne hj.ne', sg], by simp [sg]⟩
    · exact ⟨-1, .inr rfl, fun j hj => by simp [hj, sg], by simp [sg]⟩
  have one : ∀ d j, j + d = c → acc (α · t) c j = σ := fun d => by
    induction d with
    | zero => rintro _ rfl; exact (acc_top ..).trans high
    | succ d ih => intro j e; rw [acc_succ _ (by omega), ih _ (by omega), low j (by omega)]; module
  have last : acc (α · t) c (i + 1) - α i t = 2 * σ := by rw [one (c - (i + 1)) _ (by omega), low i hi]; ring
  have g : (0 : ℤ) < 2 ^ c := by positivity
  by_cases z : s.shift = 0
  · exact Shape.val_ne_zero z (fun v => (size v).trans_lt (by rw [hc, pow_succ]; omega)) (v := t) (by omega) (by omega)
  obtain ⟨sc, t3⟩ := r.shifted.resolve_left z
  intro q
  have c2 : (2 : ℤ) ≤ 2 ^ c := le_self_pow₀ (by decide) (by omega)
  have := Shape.radix s.columns t (fun v => acc (α · v) c (i + 1) - α i v + if v = 1 then σ else 0) (fun v => by
    have := abs_le.1 (size v); rw [hc, pow_succ, abs_lt]; split <;> omega) (by
      rw [Shape.sum_add_single _ _ _ (by omega), ← q, Shape.val_shift z ht, last, mul_one, ← sc]; ring) 1 (by omega)
  have o (j) : α j 1 % 2 = 1 := by rw [sgn j 1 (by omega), sg_odd]
  have := acc_odd (α := (α · 1)) o (top := c) (i := i + 1) hi
  have := o i
  simp only [if_true] at *; omega

theorem rows_apart (h : Room C s) {P : C.Point} (hP : P ≠ 0) (u : ℕ) {j} (hj : j < s.columns) : Apart (fun m => s.cell P P u u (s.columns * m + j)) (1 * s.count) := fun S T x y d a b => by
  rw [one_mul] at a b
  rw [sum_congr rfl fun m hm => (s.cell_at hj (mem_range.1 (a hm))).1, sum_congr rfl fun m hm => (s.cell_at hj (mem_range.1 (b hm))).1]
  exact h.apart hP _ j S T x y d a b

theorem climb_top {G : Type} [AddCommGroup G] (T : ℕ → G) (c : ℕ) : climb T c (T c) = ∑ j ∈ range (c + 1), 2 ^ j • T j := by rw [climb_eq, sum_range_succ, add_comm]

/-- STATUS: for a shape with `Topped` and k in [1, n − 1], no addition of a sum from the top column fails, and the result is [2k]P. -/
theorem rows_top (h : Topped C s) (j1 : s.join = 1) {P : C.Point} (hP : P ≠ 0) {F : C.F} (hF : F ≠ 0) {t} (ht : Scaled F s P t) {k : ℕ} (hk : k < C.n) (h0 : k ≠ 0) :
    ∃ E r, E ≠ 0 ∧ (ops C).topSum s.columns ((ops C).rows s 1 t t (k + s.bare C.n) (k + s.bare C.n)) = (r, E ^ 2, E ^ 3) ∧ Over (F * E) ((2 * k : C.S) • P) r := by
  have H := rows_holds h.1 ht ht 1 (k + s.bare C.n) (k + s.bare C.n)
  obtain ⟨c, hc⟩ : ∃ c, s.columns = c + 1 := ⟨_, (Nat.sub_add_cancel h.1.columns).symm⟩
  have n2 : 2 ≤ 1 * s.count := by have := h.2.2.1; omega
  obtain ⟨E, r, e, g⟩ := topSum_spec (K := C.F) (a := -3) (b := C.b) two_ne three_ne (c := c) (by have := h.2.1; omega) n2 (hc ▸ H.1)
  obtain ⟨g1, g2⟩ := g F _ hF (hc ▸ H)
  have col (j) (hj : j < c + 1) := (s.column (P := P) (Q := P) (u := k + s.bare C.n) (u' := k + s.bare C.n) (hc ▸ hj)).1
  rw [hc] at col
  have z := g1.2 ⟨(colsOk_iff n2).2 fun j hj => Apart.thin _ (hc ▸ rows_apart h.1 hP _ (hc ▸ hj)) n2, by
    beta_reduce; rw [col c (by omega)]; exact climb_congr (fun j hj => col j (by omega)) (h.climbOk j1 hc hP hk h0)⟩
  refine ⟨E, r, z, hc ▸ e, ?_⟩
  have := g2 z
  rwa [climb_top, sum_congr rfl fun j hj => congrArg _ (col j (mem_range.1 hj)), sum_smul_col, ← acc_sum,
    (h.all hc (Nat.sub_add_cancel (by have := h.1.teeth; omega)).symm hk).1, smul_two_sub] at this

/-- STATUS: the same where each column is taken as two sums. -/
theorem rows_two (h : Topped C s) (j2 : s.join ≠ 1) {P : C.Point} (hP : P ≠ 0) {F : C.F} (hF : F ≠ 0) {t} (ht : Scaled F s P t) {k : ℕ} (hk : k < C.n) (h0 : k ≠ 0) :
    ∃ E r, E ≠ 0 ∧ (ops C).twoSums s.columns ((ops C).rows s 1 t t (k + s.bare C.n) (k + s.bare C.n)) = (r, E ^ 2, E ^ 3) ∧ Over (F * E) ((2 * k : C.S) • P) r := by
  have r := h.1
  have H := rows_holds r ht ht 1 (k + s.bare C.n) (k + s.bare C.n)
  obtain ⟨c, hc⟩ : ∃ c, s.columns = c + 1 := ⟨_, (Nat.sub_add_cancel r.columns).symm⟩
  have all := (h.all hc (Nat.sub_add_cancel (by have := r.teeth; omega)).symm hk).1
  obtain ⟨z, b3, four⟩ := (if_neg j2).mp h.2.2.2.2
  generalize k + s.bare C.n = u at all H ⊢
  rw [one_mul] at H
  generalize (ops C).rows s 1 t t u u = ps at H
  let A (j) := folds s.count (fun m => s.seg u (s.first m) (s.first (m + 1)) j) s.count
  have sp (j) : Split (A j) 4 s.teeth := four ▸ Split.folds _ fun m hm => ⟨fun v => ⟨s.abs_seg_le .., fun l _ e => by
      rcases Nat.lt_or_gt_of_ne e with x | x <;> have := Shape.first_mono (s := s) (Nat.add_one_le_iff.2 x) <;> simp only [Shape.seg] <;> split_ifs <;> omega⟩,
    s.first m, (r.first_lt m).trans_le (r.first_le hm), by rw [Shape.seg, if_pos ⟨le_rfl, r.first_lt m⟩]; intro e; have := sg_odd (u.testBit (s.columns * s.first m + j)); omega⟩
  have tot (j) : A j 0 + A j 2 + (A j 1 + A j 3) = s.seg u (s.first 0) (s.first s.count) j := by
    have := sum_folds s.count (fun m => s.seg u (s.first m) (s.first (m + 1)) j) s.count
    have e := Shape.sum_seg (s := s) u j 0 s.count
    simp only [zero_add] at e
    rw [four, e] at this
    rw [← this]; simp only [sum_range_succ, sum_range_zero, A]; abel
  have fine (j) {x y : ℕ → ℤ} (m) (hm : m < 4) (e : ∀ v, (|x v| ≤ 1 ∧ |y v| ≤ 1 ∧ (x v = 0 ∨ y v = 0)) ∧ (A j m v ≠ 0 → x v ≠ 0)) : Fine (s.point P x) (s.point P y) :=
    let ⟨v, hv, n⟩ := (sp j m hm).2; r.fine hP (fun v => (e v).1) hv ((e v).2 n)
  have facts (j v) : (|A j 0 v| ≤ 1 ∧ |A j 1 v| ≤ 1 ∧ |A j 2 v| ≤ 1 ∧ |A j 3 v| ≤ 1) ∧ (A j 0 v = 0 ∨ A j 1 v = 0) ∧ (A j 0 v = 0 ∨ A j 2 v = 0) ∧ (A j 0 v = 0 ∨ A j 3 v = 0) ∧
      (A j 1 v = 0 ∨ A j 2 v = 0) ∧ (A j 1 v = 0 ∨ A j 3 v = 0) ∧ (A j 2 v = 0 ∨ A j 3 v = 0) :=
    have p (m) (hm : m < 4) := (sp j m hm).1 v
    ⟨⟨(p 0 (by decide)).1, (p 1 (by decide)).1, (p 2 (by decide)).1, (p 3 (by decide)).1⟩, (p 0 (by decide)).2 1 (by decide) (by decide), (p 0 (by decide)).2 2 (by decide) (by decide),
      (p 0 (by decide)).2 3 (by decide) (by decide), (p 1 (by decide)).2 2 (by decide) (by decide), (p 1 (by decide)).2 3 (by decide) (by decide), (p 2 (by decide)).2 3 (by decide) (by decide)⟩
  have f02 (j) : Fine (s.point P (A j 0)) (s.point P (A j 2)) := fine j 0 (by decide) fun v => by have := facts j v; tauto
  have f13 (j) : Fine (s.point P (A j 1)) (s.point P (A j 3)) := fine j 1 (by decide) fun v => by have := facts j v; tauto
  have fAB (j) : Fine (s.point P (A j 0) + s.point P (A j 2)) (s.point P (A j 1) + s.point P (A j 3)) := by
    rw [← map_add, ← map_add]; exact fine j 0 (by decide) fun v => by have := facts j v; simp only [Pi.add_apply, abs_le] at *; omega
  have col (j) : s.point P (A j 0) + s.point P (A j 2) + (s.point P (A j 1) + s.point P (A j 3)) = s.col u 0 s.count j • P := by simp only [← map_add, tot]; rfl
  -- R ± A has odd coefficients at the teeth of B
  have beside {i} (hi : i < c) {x : ℕ → ℤ} (hx : ∀ v, |x v| ≤ 1) {v} (hv : v < s.teeth) (x0 : x v = 0) : Fine (acc (s.col u 0 s.count) c (i + 1) • P) (s.point P x) := by
    have key (x : ℕ → ℤ) (hx : ∀ v, |x v| ≤ 1) (x0 : x v = 0) : acc (s.col u 0 s.count) c (i + 1) • P + s.point P x ≠ 0 := by
      rw [s.point_apply, ← add_zsmul, Ne, C.zsmul_eq_zero_iff hP]
      have a := (acc_small r all hk h0 hi.le).2.2
      have b := abs_le.1 (Shape.abs_val_le (s := s) hx)
      refine not_dvd ?_ (by rw [abs_lt]; rcases abs_cases (acc (s.col u 0 s.count) c (i + 1)) with e | e <;> omega)
      rw [show acc (s.col u 0 s.count) c (i + 1) = _ from acc_val (fun j => s.seg u (s.first 0) (s.first s.count) j) c _, ← map_add]
      refine Shape.val_ne_zero z (fun w => ?_) hv ?_
      · have y := abs_lt.1 (abs_acc_lt (fun j => s.abs_seg_le u (s.first 0) (s.first s.count) j w) c (i + 1))
        have := abs_le.1 (hx w)
        have : (2 : ℤ) ^ (c + 1 - (i + 1)) ≤ 2 ^ c := pow_le_pow_right₀ (by decide) (by omega)
        have : (0 : ℤ) < 2 ^ c := by positivity
        rw [hc, pow_succ, abs_lt, Pi.add_apply]; omega
      · have := acc_odd (α := fun j => s.seg u (s.first 0) (s.first s.count) j v) (fun j => by
          rw [Shape.seg, if_pos (by simpa [Shape.first_zero, Shape.first_count r.count.1] using hv), sg_odd]) (top := c) (i := i + 1) hi
        rw [Pi.add_apply, x0]; omega
    exact ⟨by rw [sub_eq_add_neg, ← map_neg]; exact key (-x) (by simpa using hx) (by simpa using x0), key x hx x0⟩
  obtain ⟨ok, sum⟩ := up_of (T := fun j m => s.point P (A j m)) (ρ := fun i => acc (s.col u 0 s.count) c i • P) c fun i hi => by
    have step : acc (s.col u 0 s.count) c i • P = 2 • acc (s.col u 0 s.count) c (i + 1) • P + s.col u 0 s.count i • P := by rw [acc_succ _ hi.le]; module
    obtain ⟨v, hv, n⟩ := (sp i 1 (by decide)).2
    obtain ⟨w, hw, m⟩ := (sp i 0 (by decide)).2
    refine ⟨by rw [col, step], f02 i, f13 i, ?_, ?_, by simpa using (fAB i).1, ?_⟩
    · rw [← map_add]; exact beside hi (fun v => by have := facts i v; simp only [Pi.add_apply, abs_le] at *; omega) hv (by have := facts i v; simp only [Pi.add_apply]; omega)
    · rw [← map_add]; exact beside hi (fun v => by have := facts i v; simp only [Pi.add_apply, abs_le] at *; omega) hw (by have := facts i w; simp only [Pi.add_apply]; omega)
    · rw [add_add_add_comm, col, ← two_nsmul, ← step, Ne, C.zsmul_eq_zero_iff hP]
      exact not_dvd_odd (acc_small r all hk h0 hi.le).1 (acc_small r all hk h0 hi.le).2.1
  have top : 2 • (none : Option C.Point).getD 0 + (s.point P (A c 0) + s.point P (A c 2) + (s.point P (A c 1) + s.point P (A c 3))) = acc (s.col u 0 s.count) c c • P := by simp [col, acc_top]
  have len : ps.length / s.columns = s.count := by rw [H.1, Nat.mul_div_cancel_left _ r.columns]
  obtain ⟨z0, o⟩ := twoUp_spec (K := C.F) (a := -3) (b := C.b) two_ne hF (Ts := (List.range (c + 1)).reverse.map fun j m => s.point P (A j m))
    (l := (List.range (c + 1)).reverse.map fun j => (ops C).thin4 s.count ((List.range s.count).map fun m => (ops C).nth ps (s.columns * m + j), 1)) (by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro j hj
      have hj : j < s.columns := by simpa [hc] using hj
      obtain ⟨D, D0, e, g⟩ := thin4_spec (K := C.F) (a := -3) (b := C.b) two_ne s.count ((List.range s.count).map fun m => (ops C).nth ps (s.columns * m + j)) 1 F (s.part P u · j) hF
        ⟨rfl, fun m hm => by
          have hm : m < s.count := by simpa using hm
          simpa [(s.cell_at hj hm).1] using H.nth (i := s.columns * m + j) (lt_of_lt_of_le (b := s.columns * (m + 1)) (by rw [mul_add]; omega) (Nat.mul_le_mul_left _ hm))⟩
        (by simpa using r.apart hP u j)
      simp only [List.length_map, List.length_range, four, one_mul] at e g
      exact ⟨e ▸ D0, e ▸ g.congr fun m _ => map_folds (s.point P) ..⟩) none none 1 one_ne_zero (by
      simp only [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons, UpOk, top]
      exact ⟨⟨f02 c, f13 c, fAB c⟩, ok⟩) (.inl ⟨rfl, rfl, by simp⟩)
  rw [show up none _ = (2 * k : C.S) • P by simp only [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons, up, top, sum, all, smul_two_sub]] at o
  refine ⟨_, _, z0, ?_, o⟩
  rw [← hc, Ops.twoSums, len]
  exact Prod.ext rfl (Prod.ext (pow_two _).symm (pow_three _).symm)

/-- STATUS: the sum over two combs from the top column is right unless its denominator is zero. -/
theorem rows_publicTop (h : Fits C s) (a : Ahead C s) {P Q : C.Point} {t t'} (ht : Scaled 1 s P t) (ht' : Scaled 1 s Q t') {k₁ k₂ : ℕ} (h₁ : k₁ < C.n) (h₂ : k₂ < C.n) :
    ∃ E r, (ops C).topSum s.columns ((ops C).rows s 2 t t' (k₁ + 2 ^ s.columns + s.ahead C.n) (k₂ + 2 ^ s.columns + s.ahead C.n)) = (r, E ^ 2, E ^ 3) ∧
      (E ≠ 0 → Over E ((2 * k₁ : C.S) • P + (2 * k₂ : C.S) • Q) r) := by
  have H := rows_holds h.toRoom ht ht' 2 (k₁ + 2 ^ s.columns + s.ahead C.n) (k₂ + 2 ^ s.columns + s.ahead C.n)
  obtain ⟨c, hc⟩ : ∃ c, s.columns = c + 1 := ⟨_, (Nat.sub_add_cancel h.columns).symm⟩
  obtain ⟨E, r, e, g⟩ := topSum_spec (K := C.F) (a := -3) (b := C.b) two_ne three_ne (c := c) (by have := a.1; omega) (n := 2 * s.count) (by have := h.count.1; omega) (hc ▸ H.1)
  refine ⟨E, r, hc ▸ e, fun z => ?_⟩
  have := (g 1 _ one_ne_zero (hc ▸ H)).2 z
  rw [climb_top, ← hc, sum_congr rfl fun j hj => congrArg _ (s.column (mem_range.1 hj)).2] at this
  simpa only [one_mul, smul_add, sum_add_distrib, sum_smul_col, (h.all a h₁).1, (h.all a h₂).1, smul_two_sub] using this

end NistP.SmallBase
