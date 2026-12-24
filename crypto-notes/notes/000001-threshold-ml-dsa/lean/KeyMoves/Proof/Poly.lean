import KeyMoves.Statement.Symbols

/-! # Polynomials as lists of coefficients, with values in a module -/
namespace KeyMoves
open Finset
variable {T : Sorts} {M N : Type} [AddCommGroup M] [Module T.A M] [AddCommGroup N] [Module T.A N] {R : Rings T} {e₁ e₂ e₃ : ℝ}

/-- `F` is a polynomial map of degree at most `d`. -/
def Deg (d : ℕ) (F : T.A → M) : Prop := ∃ c : List M, c.length = d + 1 ∧ ∀ x, F x = poly c x

theorem poly_nil (x : T.A) : poly ([] : List M) x = 0 := rfl
theorem poly_cons (a : M) (c : List M) (x : T.A) : poly (a :: c) x = a + x • poly c x := rfl
theorem poly_at_zero (c : List M) : poly c (0 : T.A) = c.headD 0 := by cases c <;> simp [poly_nil, poly_cons]
theorem poly_eq_sum (c : List M) (x : T.A) : poly c x = ∑ h ∈ range c.length, x ^ h • c.getD h 0 := by
  induction c with
  | nil => simp [poly_nil]
  | cons a c ih =>
    rw [poly_cons, ih, List.length_cons, sum_range_succ', smul_sum, add_comm]
    simp [pow_succ', mul_smul]
theorem poly_range (n : ℕ) (c : ℕ → M) (x : T.A) : poly ((List.range n).map c) x = ∑ h ∈ range n, x ^ h • c h := by
  rw [poly_eq_sum, List.length_map, List.length_range]
  exact sum_congr rfl fun h hh => by simp [List.getD_eq_getElem?_getD, mem_range.1 hh]
theorem poly_map (f : M →ₗ[T.A] N) (c : List M) (x : T.A) : poly (c.map f) x = f (poly c x) := by
  induction c with
  | nil => simp [poly_nil]
  | cons a c ih => simp [poly_cons, ih]
theorem poly_zipWith_add {c c' : List M} (h : c.length = c'.length) (x : T.A) : poly (List.zipWith (· + ·) c c') x = poly c x + poly c' x := by
  induction c generalizing c' with
  | nil => cases c' <;> simp_all [poly_nil]
  | cons a c ih =>
    cases c' with
    | nil => simp at h
    | cons b c' => simp only [List.zipWith_cons_cons, poly_cons, ih (by simpa using h), smul_add]; abel
theorem poly_zipWith_sub {c c' : List M} (h : c.length = c'.length) (x : T.A) : poly (List.zipWith (· - ·) c c') x = poly c x - poly c' x := by
  induction c generalizing c' with
  | nil => cases c' <;> simp_all [poly_nil]
  | cons a c ih =>
    cases c' with
    | nil => simp at h
    | cons b c' => simp only [List.zipWith_cons_cons, poly_cons, ih (by simpa using h), smul_sub]; abel
theorem poly_mapIdx_add (c : List M) (g : ℕ → M) (x : T.A) :
    poly (c.mapIdx fun h a => a + g h) x = poly c x + poly ((List.range c.length).map g) x := by
  rw [← poly_zipWith_add (by simp)]; congr 1
  exact List.ext_getElem (by simp) fun i _ _ => by simp
theorem poly_ofFn {w : ℕ} (c : Fin w → M) (x : T.A) : poly (List.ofFn c) x = ∑ h : Fin w, x ^ (h : ℕ) • c h := by
  rw [poly_eq_sum, List.length_ofFn, sum_range]
  exact sum_congr rfl fun h _ => by simp [List.getD_eq_getElem?_getD]
theorem poly_zeros {c : List M} (h : ∀ a ∈ c, a = 0) (x : T.A) : poly c x = 0 := by
  induction c with
  | nil => rfl
  | cons a c ih => rw [poly_cons, h a (by simp), ih fun b hb => h b (by simp [hb]), smul_zero, add_zero]

/-- The values at `p` of all tails. Those of the proper tails are the coefficients of the quotient by `X - p`. -/
def quo (p : T.A) : List M → List M
  | [] => []
  | a :: c => poly (a :: c) p :: quo p c
theorem length_quo (p : T.A) (c : List M) : (quo p c).length = c.length := by induction c <;> simp [quo, *]
theorem poly_quo (p : T.A) (a : M) (c : List M) (x : T.A) : poly (a :: c) x = poly (a :: c) p + (x - p) • poly (quo p c) x := by
  induction c generalizing a with
  | nil => simp [quo, poly_cons, poly_nil]
  | cons b c ih => rw [poly_cons a _ x, poly_cons a _ p, quo, poly_cons (poly (b :: c) p), ih b]; module
theorem zeros_of_quo {p : T.A} {c : List M} (h : ∀ a ∈ quo p c, a = 0) : ∀ a ∈ c, a = 0 := by
  induction c with
  | nil => simp
  | cons a c ih =>
    have hc := ih fun b hb => h b (by simp [quo, hb])
    have ha := h (poly (a :: c) p) (by simp [quo])
    rw [poly_cons, poly_zeros hc, smul_zero, add_zero] at ha
    simpa [ha] using hc

theorem deg_iff {d : ℕ} {F : T.A → M} : Deg d F ↔ ∃ c : ℕ → M, ∀ x, F x = ∑ h ∈ range (d + 1), x ^ h • c h :=
  ⟨fun ⟨c, hc, h⟩ => ⟨fun i => c.getD i 0, fun x => by rw [h, poly_eq_sum, hc]⟩,
    fun ⟨c, h⟩ => ⟨(List.range (d + 1)).map c, by simp, fun x => by rw [h, poly_range]⟩⟩
theorem Deg.congr {d : ℕ} {F G : T.A → M} (h : Deg d F) (e : ∀ x, F x = G x) : Deg d G := funext e ▸ h
theorem Deg.poly {c : List M} {d : ℕ} (h : c.length ≤ d + 1) : Deg (T := T) d (poly c) :=
  deg_iff.2 ⟨fun i => c.getD i 0, fun x => by
    rw [poly_eq_sum]
    exact sum_subset (range_subset_range.2 h) fun i _ hi => by rw [List.getD_eq_default _ _ (by simpa using hi), smul_zero]⟩
theorem Deg.const (d : ℕ) (a : M) : Deg (T := T) d fun _ => a :=
  (Deg.poly (c := [a]) (by simp)).congr fun x => by simp [poly_cons, poly_nil]
theorem Deg.mono {d d' : ℕ} {F : T.A → M} (h : Deg d F) (hd : d ≤ d') : Deg d' F := by
  obtain ⟨c, hc, h⟩ := h
  exact (Deg.poly (c := c) (by omega)).congr fun x => (h x).symm
theorem Deg.add {d : ℕ} {F G : T.A → M} (h : Deg d F) (h' : Deg d G) : Deg d fun x => F x + G x := by
  obtain ⟨c, hc, h⟩ := h; obtain ⟨c', hc', h'⟩ := h'
  exact ⟨List.zipWith (· + ·) c c', by simp [hc, hc'], fun x => by rw [poly_zipWith_add (hc.trans hc'.symm), ← h, ← h']⟩
theorem Deg.sub {d : ℕ} {F G : T.A → M} (h : Deg d F) (h' : Deg d G) : Deg d fun x => F x - G x := by
  obtain ⟨c, hc, h⟩ := h; obtain ⟨c', hc', h'⟩ := h'
  exact ⟨List.zipWith (· - ·) c c', by simp [hc, hc'], fun x => by rw [poly_zipWith_sub (hc.trans hc'.symm), ← h, ← h']⟩
theorem Deg.map {d : ℕ} {F : T.A → M} (f : M →ₗ[T.A] N) (h : Deg d F) : Deg d fun x => f (F x) := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c.map f, by simp [hc], fun x => by rw [poly_map, ← h]⟩
theorem Deg.sum {X : Type} {d : ℕ} (s : Finset X) {F : X → T.A → M} (h : ∀ i ∈ s, Deg d (F i)) : Deg d fun x => ∑ i ∈ s, F i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using Deg.const d (0 : M)
  | cons i s hi ih => simpa only [sum_cons] using (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
theorem Deg.listSum {X : Type} {d : ℕ} (l : List X) {F : X → T.A → M} (h : ∀ i ∈ l, Deg d (F i)) : Deg d fun x => (l.map (F · x)).sum := by
  induction l with
  | nil => simpa using Deg.const d (0 : M)
  | cons i s ih => simpa only [List.map_cons, List.sum_cons] using (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
theorem Deg.shift {d : ℕ} {F : T.A → M} (h : Deg d F) : Deg (d + 1) fun x => x • F x := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨0 :: c, by simp [hc], fun x => by rw [poly_cons, zero_add, ← h]⟩
/-- Degrees add under a bilinear map. -/
theorem Deg.bilinear {P : Type} [AddCommGroup P] [Module T.A P] (β : M →ₗ[T.A] N →ₗ[T.A] P) {d d' : ℕ} {F : T.A → M} {G : T.A → N}
    (h : Deg d F) (h' : Deg d' G) : Deg (d + d') fun x => β (F x) (G x) := by
  induction d generalizing F with
  | zero =>
    obtain ⟨c, hc, h⟩ := h
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hc
    simpa [h, poly_cons, poly_nil] using h'.map (β a)
  | succ d ih =>
    obtain ⟨_ | ⟨a, c⟩, hc, h⟩ := h
    · simp at hc
    · have := ((h'.map (β a)).mono (d' := d + 1 + d') (by omega)).add
        ((ih (Deg.poly (c := c) (by simpa using hc.le))).shift.mono (by omega))
      exact this.congr fun x => by simp [h, poly_cons]
theorem Deg.smul {d d' : ℕ} {a : T.A → T.A} {F : T.A → M} (h : Deg d a) (h' : Deg d' F) : Deg (d + d') fun x => a x • F x :=
  h.bilinear (LinearMap.lsmul T.A M) h'
theorem Deg.mul {d d' : ℕ} {F G : T.A → T.B} (h : Deg d F) (h' : Deg d' G) : Deg (d + d') fun x => F x * G x :=
  h.bilinear (LinearMap.mul T.A T.B) h'
theorem Deg.pow (n : ℕ) : Deg (T := T) n fun x => x ^ n := by
  induction n with
  | zero => simpa using Deg.const 0 (1 : T.A)
  | succ n ih => exact ih.shift.congr fun x => by rw [smul_eq_mul, pow_succ']
theorem Deg.prod {X : Type} (s : Finset X) (p q : X → T.A) : Deg #s fun x => ∏ u ∈ s, (x - p u) * q u := by
  induction s using Finset.cons_induction with
  | empty => simpa using Deg.const 0 (1 : T.A)
  | cons i s hi ih =>
    have : Deg 1 fun x : T.A => (x - p i) * q i := ⟨[- p i * q i, q i], rfl, fun x => by simp only [poly_cons, poly_nil, smul_eq_mul]; ring⟩
    simpa only [prod_cons, card_cons, add_comm, smul_eq_mul] using this.smul ih

end KeyMoves
