import NistP.Inversion.Inverse

/-!
# Applying the matrix one pass late

The steps of a pass are one long chain of dependent instructions; the update of the long numbers by
the matrix of the *previous* pass fills the idle slots between them (as in section 5.3 of
Bernstein et al., EUROCRYPT 2026).  The invariant below is
relational and says nothing about limbs or about how the matrix was found.
-/
namespace NistP.Inversion

/-- The stored numbers `f, g, d, e` with the waiting matrix `P`, which takes `(f, g)` to
`2^K (F, G)`; `d x = f` and `e x = g` modulo `M`, `|d|, |e| ≤ B`; for `x = 0`, `d` is a multiple of
`M` and the waiting matrix keeps it so. -/
structure Lag (M x : Int) (K : Nat) (B F G f g d e : Int) (P : Mat) : Prop where
  row_f : 2 ^ K * F = P.u * f + P.v * g
  row_g : 2 ^ K * G = P.q * f + P.r * g
  tracks_d : Tracks M x 1 f d
  tracks_e : Tracks M x 1 g e
  rows : P.RowsLe (2 ^ K)
  size_d : |d| ≤ B
  size_e : |e| ≤ B
  zero : x = 0 → M ∣ d ∧ P.v = 0

/-- At the start the waiting matrix is `2^K` times the unit matrix; `f` is `M` or `-M`. -/
theorem Lag.start (M x : Int) (K : Nat) {f : Int} (hf : f = M ∨ f = -M) :
    Lag M x K 1 f x f x 0 1 ⟨2 ^ K, 0, 0, 2 ^ K⟩ where
  row_f := by simp
  row_g := by simp
  tracks_d := by rcases hf with rfl | rfl <;> simp [Tracks]
  tracks_e := by simp [Tracks]
  rows := by simp [Mat.RowsLe]
  size_d := by simp
  size_e := by simp
  zero _ := by simp

/-- A quotient with any remainder below `2^K` is the exact quotient. -/
theorem eq_of_quotient {K : Nat} {F a f' l : Int} (h : 2 ^ K * F = a) (h' : 2 ^ K * f' + l = a)
    (l0 : 0 ≤ l) (l1 : l < 2 ^ K) : f' = F ∧ l = 0 := by
  have hp : (0 : Int) < 2 ^ K := by positivity
  have : l = 2 ^ K * (F - f') := by linear_combination h' - h
  have h2 : F - f' = 0 := by
    have : 0 ≤ F - f' := by by_contra hc; nlinarith
    have : F - f' < 1 := by by_contra hc; nlinarith
    omega
  constructor
  · omega
  · rw [this, h2, mul_zero]

/-- One row of the update of the cofactors. -/
theorem Lag.row {M x B F G f g d e : Int} {K : Nat} {P : Mat} (h : Lag M x K B F G f g d e P)
    (hM : M % 2 = 1) (h0 : 0 ≤ M) {s d' t : Int} (hs : s = 1 ∨ s = -1) (ht : |t| ≤ 2 ^ K)
    (hd : 2 ^ K * d' = s * P.u * d + s * P.v * e + t * M) :
    Tracks M x 1 (s * F) d' ∧ |d'| ≤ B + M ∧ (x = 0 → M ∣ d') := by
  refine ⟨h.tracks_d.update (a := 1) (u := s * P.u) (v := s * P.v) (N := K) (k := K) hM h.tracks_e
    (by linear_combination s * h.row_f) (by rw [hd]; simp) (by simp), ?_, fun hx => ?_⟩
  · have := update_size (j := 0) (u := s * P.u) (v := s * P.v) h0
      (by rcases hs with rfl | rfl <;> simpa using h.rows.1) h.size_d h.size_e ht hd
    simpa using this
  · apply odd_dvd_of_dvd_pow_mul hM K
    rw [hd, (h.zero hx).2]
    simpa using ((h.zero hx).1.mul_left _)

/-- STATUS: One pass with the matrix applied late: after the update by `P` the stored numbers are
`F, G` and new cofactors whose bound has grown by `M`; any matrix `P'` that takes `(F, G)` to
`2^K (F', G')` may wait next. -/
theorem Lag.pass {M x B F G f g d e : Int} {K : Nat} {P : Mat} (h : Lag M x K B F G f g d e P)
    (hM : M % 2 = 1) (h0 : 0 ≤ M) {d' e' t t' F' G' : Int} {P' : Mat}
    (ht : |t| ≤ 2 ^ K) (ht' : |t'| ≤ 2 ^ K)
    (hd : 2 ^ K * d' = P.u * d + P.v * e + t * M) (he : 2 ^ K * e' = P.q * d + P.r * e + t' * M)
    (hF : 2 ^ K * F' = P'.u * F + P'.v * G) (hG : 2 ^ K * G' = P'.q * F + P'.r * G)
    (hP : P'.RowsLe (2 ^ K)) (hz : x = 0 → P'.v = 0) :
    Lag M x K (B + M) F' G' F G d' e' P' := by
  obtain ⟨a1, a2, a3⟩ := h.row hM h0 (s := 1) (.inl rfl) ht (by simpa using hd)
  refine ⟨hF, hG, by simpa using a1, ?_, hP, a2, ?_, fun hx => ⟨a3 hx, hz hx⟩⟩
  · exact h.tracks_d.update (a := 1) (N := K) (k := K) hM h.tracks_e h.row_g
      (by rw [he]; simp) (by simp)
  · simpa using update_size (j := 0) h0 h.rows.2 h.size_d h.size_e ht' he

/-- STATUS: The end: the first row of the last matrix, times the sign `s` of `F = ±1`, gives the
inverse up to a small multiple of `M`; for `x = 0` it gives a multiple of `M` whatever `s` is. -/
theorem Lag.tail {M x B F G f g d e : Int} {K : Nat} {P : Mat} (h : Lag M x K B F G f g d e P)
    (hM : M % 2 = 1) (h0 : 0 ≤ M) {s d' t : Int} (hs : s = 1 ∨ s = -1) (ht : |t| ≤ 2 ^ K)
    (hd : 2 ^ K * d' = s * P.u * d + s * P.v * e + t * M) :
    (F = s → M ∣ d' * x - 1) ∧ (x = 0 → M ∣ d') ∧ |d'| ≤ B + M := by
  obtain ⟨a1, a2, a3⟩ := h.row hM h0 hs ht hd
  refine ⟨fun hF => ?_, a3, a2⟩
  rcases hs with rfl | rfl <;> simpa [Tracks, hF] using a1

end NistP.Inversion
