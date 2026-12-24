import TagTreeLabels
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
/-! Cancellation and modulus switch (any Q, q), node invariant, ys identity, filing, cover, single use -/
namespace BalancedTreeRelease
open Matrix TagTreeLabels Finset
variable {R : Type} [CommRing R] {ν m a w : Type} [Fintype ν] [Fintype m] [Fintype a]
/-- big layer: from the key encoding (C P - B Y = Z H), z H + (y + u) Y = [C P]_r + u Y -/
theorem cs_big {r : ν → R} {Z : Matrix ν a R} {B : Matrix ν m R} {CP : Matrix ν w R} {H Y z y bz by' h γ}
    (u : m → R) (ke : CP - B * up (R := R) Y = Z * up (R := R) H) (hH : Col H h) (hY : Col Y γ)
    (hz : Enc r Z z bz) (hy : Enc r B y by') (h0 : 0 ≤ bz) (h1 : 0 ≤ by') :
    Enc r CP (z ᵥ* up H + (y + u) ᵥ* up Y - u ᵥ* up Y) (bz*h + by'*γ) := by
  have := (hz.mul h0 hH).add (hy.mul h1 hY)
  rw [← ke, sub_add_cancel] at this
  convert this using 1; rw [add_vecMul]; abel
/-- one coordinate of Eval over ℤ. A ≡ Σ bit·pw + Σ u·Y + e (Q); u ≈ (Q/q) μ, π ≈ (q/Q) pw, ρ ≈ (q/Q) A.
Then ρ ≡ Σ bit·π + Σ μ·Y + err (q), 2|err| ≤ #bits + 3. No divisibility between q and Q. -/
theorem cs_switch {Q q A ρ e k γ : ℤ} (hQ : 0 < Q) (hq : 0 < q) (bit pw π : a → ℤ) (u μ Y : m → ℤ)
    (hb : ∀ i, |bit i| ≤ 1) (hπ : ∀ i, 2 * |Q * π i - q * pw i| ≤ Q) (hu : ∀ i, 2 * |q * u i - Q * μ i| ≤ q)
    (hY : ∑ i, |Y i| ≤ γ) (hA : A = ∑ i, bit i * pw i + ∑ i, u i * Y i + e + Q * k)
    (hρ : 2 * |Q * ρ - q * A| ≤ Q) (hr : q * (|e| + γ) ≤ Q) :
    2 * |ρ - (∑ i, bit i * π i + ∑ i, μ i * Y i + q * k)| ≤ Fintype.card a + 3 := by
  have s1 : 2 * |∑ i, bit i * (Q * π i - q * pw i)| ≤ Fintype.card a * Q :=
    calc _ ≤ 2 * ∑ i, |bit i * (Q * π i - q * pw i)| := by linarith [abs_sum_le_sum_abs (fun i => bit i * (Q * π i - q * pw i)) univ]
      _ ≤ ∑ _i : a, Q := by
        rw [mul_sum]; exact sum_le_sum fun i _ => by
          rw [abs_mul]; nlinarith [hb i, hπ i, abs_nonneg (Q * π i - q * pw i), abs_nonneg (bit i)]
      _ = _ := by simp
  have s2 : 2 * |∑ i, (q * u i - Q * μ i) * Y i| ≤ q * γ :=
    calc _ ≤ 2 * ∑ i, |(q * u i - Q * μ i) * Y i| := by linarith [abs_sum_le_sum_abs (fun i => (q * u i - Q * μ i) * Y i) univ]
      _ ≤ ∑ i, q * |Y i| := by
        rw [mul_sum]; exact sum_le_sum fun i _ => by rw [abs_mul]; nlinarith [hu i, abs_nonneg (Y i)]
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hY hq.le
  have id : Q * (ρ - (∑ i, bit i * π i + ∑ i, μ i * Y i + q * k)) = (Q * ρ - q * A)
      - ∑ i, bit i * (Q * π i - q * pw i) + ∑ i, (q * u i - Q * μ i) * Y i + q * e := by
    have a1 : ∑ i, bit i * (Q * π i - q * pw i) = Q * ∑ i, bit i * π i - q * ∑ i, bit i * pw i := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    have a2 : ∑ i, (q * u i - Q * μ i) * Y i = q * ∑ i, u i * Y i - Q * ∑ i, μ i * Y i := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [a1, a2, hA]; ring
  have g0 : 0 ≤ γ := le_trans (sum_nonneg fun _ _ => abs_nonneg _) hY
  have : |q * e| = q * |e| := by rw [abs_mul, abs_of_pos hq]
  refine le_of_mul_le_mul_left ?_ hQ
  rw [mul_left_comm, ← abs_of_pos hQ, ← abs_mul, abs_of_pos hQ, id]
  generalize Q * ρ - q * A = x1 at *; generalize ∑ i, bit i * (Q * π i - q * pw i) = x2 at *
  generalize ∑ i, (q * u i - Q * μ i) * Y i = x3 at *
  have := abs_add_le (x1 - x2 + x3) (q*e); have := abs_add_le (x1 - x2) x3; have := abs_sub x1 x2
  nlinarith [mul_nonneg hq.le g0]
def bit (e j : ℕ) : Prop := e / 2^j % 2 = 1
instance (e j) : Decidable (bit e j) := by unfold bit; infer_instance
theorem half (e j : ℕ) : e / 2^j = 2 * (e / 2^(j+1)) + if bit e j then 1 else 0 := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul]; by_cases h : bit e j <;> simp only [h, ite_true, ite_false] <;> unfold bit at h <;> omega
/-- public side. Node (j,i); block 0 is P, block b+1 is selector b. Xl: pads X_x(a) (any), gi = G^-1 -/
structure Pub (R ν m : Type) [CommRing R] [Fintype m] where
  G : Matrix ν m R
  gi : Matrix ν m R → Matrix m m ℤ
  γ : ℤ
  hg : ∀ X, G * up (R := R) (gi X) = X
  hc : ∀ X, Col (gi X) γ
  h1 : 1 ≤ γ
  P0 : ℕ → Matrix ν m R
  Xl : ℕ → ℕ → ℕ → Matrix ν m R
namespace Pub
variable (k : Pub R ν m)
def mux (E X : ℕ → Matrix ν m R) : ℕ → ℕ → Matrix ν m R
  | 0, i => X i
  | j+1, i => mux E X j (2*i) + E (j+1) * up (R := R) (k.gi (mux E X j (2*i+1) - mux E X j (2*i)))
def msum (E X : ℕ → Matrix ν m R) (ee : ℕ → m → R) (e : ℕ) : ℕ → m → R
  | 0 => 0
  | j+1 => msum E X ee e j + ee (j+1) ᵥ* up (k.gi (k.mux E X j (2*(e/2^(j+1))+1) - k.mux E X j (2*(e/2^(j+1)))))
def T (j : ℕ) (l r X : ℕ → Matrix ν m R) (c : ℕ) : Matrix ν m R :=
  X c + if c = 0 then r 0 * up (R := R) (k.gi (k.G - X 0)) else if c ≤ j then r c - l c else k.G
def D : ℕ → ℕ → ℕ → Matrix ν m R
  | 0, i => fun _ => k.P0 i
  | j+1, i => fun c => D j (2*i) 0 * up (R := R) (k.gi (k.T j (D j (2*i)) (D j (2*i+1))
      (fun c => k.mux (D j (2*i+1)) (k.Xl j c) j (2*i+1)) c)) + if c ≠ 0 ∧ c ≤ j then D j (2*i) c else 0
def X (j i c : ℕ) := k.mux (k.D j (2*i+1)) (k.Xl j c) j (2*i+1)
def Zt (j i c : ℕ) := k.gi (k.T j (k.D j (2*i)) (k.D j (2*i+1)) (k.X j i) c)
def off (e c : ℕ) : Matrix ν m R := if c ≠ 0 ∧ bit e (c-1) then k.G else 0
theorem mux_enc (s : ν → R) (E X ee) (e : ℕ) {N : ℤ} (hN : 0 ≤ N) : ∀ j,
    (∀ c ≤ j, Enc s (E c - k.off e c) (ee c) N) →
    Enc s (k.mux E X j (e / 2^j) - X e) (k.msum E X ee e j) (j * (N * k.γ))
  | 0, _ => ⟨0, by simp, by ext; simp [mux, msum]⟩
  | j+1, h => by
      have := (mux_enc s E X ee e hN j fun c hc => h c (by omega)).add ((h (j+1) le_rfl).mul hN
        (k.hc (k.mux E X j (2*(e/2^(j+1))+1) - k.mux E X j (2*(e/2^(j+1))))))
      convert this using 1
      · rw [half e j, Matrix.sub_mul]; by_cases hb : bit e j <;> simp [mux, off, hb, k.hg] <;> abel
      · rfl
      · push_cast; ring
/-- the builder's climb from public data yb, ev (= Eval) and the leaf sum p -/
def climb (e : ℕ) (p : m → R) (yb : ℕ → m → R) (ev : ℕ → ℕ → m → R) : ℕ → ℕ → m → R
  | 0 => fun _ => p
  | j+1 => fun c => let i := e / 2^(j+1); let u := climb e p yb ev j
      (if bit e j then yb j ᵥ* up (k.Zt j i c) + ev j c + k.msum (k.D j (2*i+1)) (k.Xl j c) u e j +
        (if c = 0 then u 0 ᵥ* up (k.gi (k.G - k.X j i 0)) else 0) else u 0 ᵥ* up (k.Zt j i c))
      + if c ≠ 0 ∧ c ≤ j then u c else 0
theorem enc0 (s : ν → R) {N : ℤ} (h : 0 ≤ N) : Enc s (0 : Matrix ν m R) 0 N := ⟨0, fun _ => by simpa, by ext; simp⟩
/-- invariant: any t, Bo, pads and admissible noise -/
theorem inv (s t : ν → R) (e : ℕ) (p yb ev) (Bo : ℕ → Matrix ν m R) (φ N : ℕ → ℤ) (nu : ℤ)
    (hφ : ∀ j, 0 ≤ φ j) (hn : 0 ≤ nu) (h0 : ∀ j, 0 ≤ N j) (hp : Enc s (k.P0 e) p (N 0))
    (hy : ∀ j, bit e j → Enc s (k.D j (2*(e/2^(j+1))) 0 - k.G) (yb j - t ᵥ* Bo j) (φ j))
    (hv : ∀ j c, bit e j → Enc s (k.Xl j c e) (ev j c + t ᵥ* (Bo j * up (R := R) (k.Zt j (e/2^(j+1)) c))) nu)
    (hN : ∀ j, φ j * k.γ + nu + (j+2) * (N j * k.γ) ≤ N (j+1)) :
    ∀ j, ∀ c ≤ j, Enc s (k.D j (e / 2^j) c - k.off e c) (k.climb e p yb ev j c) (N j)
  | 0, c, hc => by obtain rfl : c = 0 := by omega
                   simpa [D, off, climb] using hp
  | j+1, c, hc => by
      have ih := inv s t e p yb ev Bo φ N nu hφ hn h0 hp hy hv hN j
      have g1 := k.h1; have g2 := h0 j; have g3 := hN j; have g4 := hφ j
      have g5 : N j ≤ N j * k.γ := by nlinarith
      have g6 : (0:ℤ) ≤ j * (N j * k.γ) := by positivity
      have g7 : 0 ≤ φ j * k.γ := by positivity
      have i0 := ih 0 (by omega); simp only [off, ne_eq, not_true, false_and, ite_false, sub_zero] at i0
      have hm := fun c => k.mux_enc s _ (k.Xl j c) _ e g2 j ih
      have tl : Enc s (if c ≠ 0 ∧ c ≤ j then k.D j (e/2^j) c - k.off e c else 0)
          (if c ≠ 0 ∧ c ≤ j then k.climb e p yb ev j c else 0) (N j) := by
        split_ifs with h; exact ih c h.2; exact enc0 s g2
      rw [half e j] at i0 tl; simp only [half e j] at hm
      set i := e / 2^(j+1)
      have cs : c = 0 ∨ (c ≠ 0 ∧ c ≤ j) ∨ c = j+1 := by omega
      by_cases hb : bit e j
      · simp only [hb, ite_true] at i0 tl hm
        have t0 : Enc s (if c = 0 then k.D j (2*i+1) 0 * up (R := R) (k.gi (k.G - k.X j i 0)) else 0)
            (if c = 0 then k.climb e p yb ev j 0 ᵥ* up (k.gi (k.G - k.X j i 0)) else 0) (N j * k.γ) := by
          split_ifs; exact i0.mul g2 (k.hc _); exact enc0 s (by linarith)
        have := ((((((hy j hb).mul g4 (k.hc (k.T j (k.D j (2*i)) (k.D j (2*i+1)) (k.X j i) c))).add (hv j c hb)).add
          (hm c)).add t0).add tl).mono (C := N (j+1)) (by linarith)
        convert this using 1
        · rw [Matrix.sub_mul, k.hg]; show k.D j (2*i) 0 * up (R := R) (k.Zt j i c) + _ - _ = k.D j (2*i) 0 * up (R := R) (k.Zt j i c) - _ + _ + (k.X j i c - _) + _ + _
          rcases cs with rfl | h | rfl
          · simp [T, off]; abel
          · simp [T, h]; abel
          · simp [T, off, hb]; abel
        · simp only [climb, hb, ite_true, sub_vecMul, vecMul_vecMul, Zt]; abel
      · simp only [hb, ite_false, add_zero] at i0 tl
        have := ((i0.mul g2 (k.hc (k.T j (k.D j (2*i)) (k.D j (2*i+1)) (k.X j i) c))).add tl).mono
          (C := N (j+1)) (by linarith)
        convert this using 1
        · show k.D j (2*i) 0 * up (R := R) (k.Zt j i c) + _ - _ = k.D j (2*i) 0 * up (R := R) (k.Zt j i c) + _
          rcases cs with rfl | h | rfl
          · simp [off]
          · simp [h]; abel
          · simp [off, hb]
        · simp only [climb, hb, ite_false, Zt, i]
end Pub
/-- ys identity, one step, for any X -/
theorem ys_step {s : ν → R} {G Pl Pr X : Matrix ν m R} {Z1 Z2 yl yr S γ} (h1 : Col Z1 γ) (h2 : Col Z2 γ)
    (e2 : G * up (R := R) Z2 = G - X) (e1 : G * up (R := R) Z1 = X + Pr * up (R := R) Z2) (hS : 0 ≤ S)
    (hl : Enc s (Pl - G) yl S) (hr : Enc s (Pr - G) yr S) :
    Enc s (Pl * up (R := R) Z1 - G) (yl ᵥ* up Z1 + yr ᵥ* up Z2) (2*γ*S) := by
  convert (hl.mul hS h1).add (hr.mul hS h2) using 1
  · rw [Matrix.sub_mul, Matrix.sub_mul, e1, e2]; abel
  · ring
def ys (k : Pub R ν m) (y : ℕ → m → R) : ℕ → ℕ → m → R
  | 0, i => y i
  | j+1, i => ys k y j (2*i) ᵥ* up (k.Zt j i 0) + ys k y j (2*i+1) ᵥ* up (k.gi (k.G - k.X j i 0))
theorem ys_enc (k : Pub R ν m) (s : ν → R) (y) {S : ℤ} (hS : 0 ≤ S) : ∀ j i,
    (∀ x, x / 2^j = i → Enc s (k.P0 x - k.G) (y x) S) → Enc s (k.D j i 0 - k.G) (ys k y j i) ((2*k.γ)^j * S)
  | 0, i, h => by simpa [Pub.D, ys] using h i (by simp)
  | j+1, i, h => by
      have g := k.h1
      have d : ∀ x, x / 2^(j+1) = x / 2^j / 2 := fun x => by rw [pow_succ, Nat.div_div_eq_div_mul]
      have := ys_step (k.hc (k.T j (k.D j (2*i)) (k.D j (2*i+1)) (k.X j i) 0)) (k.hc (k.G - k.X j i 0))
        (k.hg _) (by rw [k.hg]; simp [Pub.T]) (by positivity)
        (ys_enc k s y hS j (2*i) fun x hx => h x (by rw [d]; omega))
        (ys_enc k s y hS j (2*i+1) fun x hx => h x (by rw [d]; omega))
      convert this using 1
      · show k.D j (2*i) 0 * up (R := R) (k.Zt j i 0) + _ - _ = _; simp [Pub.Zt]
      · rfl
      · ring
/-- clean trees of height j, with any X at each inner node -/
inductive Clean (G : Matrix ν m R) (s : ν → R) (γ S : ℤ) : ℕ → Matrix ν m R → (m → R) → Prop
  | leaf {P y} : Enc s (P - G) y S → Clean G s γ S 0 P y
  | node {j Pl Pr yl yr} (X : Matrix ν m R) (Z1 Z2 : Matrix m m ℤ) : Clean G s γ S j Pl yl → Clean G s γ S j Pr yr →
      Col Z1 γ → Col Z2 γ → G * up (R := R) Z1 = X + Pr * up (R := R) Z2 → G * up (R := R) Z2 = G - X →
      Clean G s γ S (j+1) (Pl * up (R := R) Z1) (yl ᵥ* up Z1 + yr ᵥ* up Z2)
theorem clean {G : Matrix ν m R} {s : ν → R} {γ S : ℤ} (hγ : 0 ≤ γ) (hS : 0 ≤ S) {j P y} (h : Clean G s γ S j P y) :
    Enc s (P - G) y ((2*γ)^j * S) := by
  induction h with
  | leaf h => simpa using h
  | node X Z1 Z2 _ _ c c' e e' il ir =>
    convert ys_step c c' e' e (by positivity) il ir using 1
    ring
/-- filing over Z_q, q = pΔ: the reader's label coordinate is in the builder's list, margin Nγ -/
theorem filed {q : ℕ} [NeZero q] {p Δ N γ : ℤ} (hq : (q:ℤ) = p*Δ) (hΔ : 0 < Δ) {s : ν → ZMod q}
    {P : Matrix ν m (ZMod q)} {u} {V : Matrix m w ℤ} (h : Enc s P u N) (hN : 0 ≤ N) (hV : Col V γ)
    (hE : 2*(N*γ) ≤ Δ) (r : ZMod q) (x : w) :
    let tr : ℤ := ((s ᵥ* (P * up (R := ZMod q) V)) x + r).val
    let v : ℤ := ((u ᵥ* up (R := ZMod q) V) x + r).val
    rnd p Δ tr = rnd p Δ (v - N*γ) ∨ rnd p Δ tr = rnd p Δ (v + N*γ) := by
  intro tr v
  obtain ⟨e, he, hv⟩ := h.mul hN hV
  have : ((v - tr - e x : ℤ) : ZMod q) = 0 := by simp only [v, tr, hv]; push_cast; simp
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this
  exact list_filing (k := k) hΔ hE (he _) (by rw [← hq]; linarith)
/-- one coordinate: big-layer value A mod Q, small-layer value ks·Π mod q -/
theorem cs_eval {Q q : ℕ} [NeZero Q] {A ρ e e' γ : ℤ} (hq : 0 < q) (bit pw π : a → ℤ) (u μ Y : m → ℤ)
    (hb : ∀ i, |bit i| ≤ 1) (hπ : ∀ i, 2 * |Q * π i - q * pw i| ≤ Q) (hu : ∀ i, 2 * |q * u i - Q * μ i| ≤ q)
    (hY : ∑ i, |Y i| ≤ γ) (hA : (A : ZMod Q) = (∑ i, bit i * pw i + ∑ i, u i * Y i + e : ℤ))
    (hρ : 2 * |Q * ρ - q * A| ≤ Q) (hr : q * (|e| + γ) ≤ Q) (sX ks : ZMod q)
    (hk : ks = sX + (∑ i, bit i * π i + e' : ℤ)) :
    ∃ err : ℤ, 2 * |err| ≤ 2 * |e'| + Fintype.card a + 3 ∧ ks - ρ = sX - (∑ i, μ i * Y i : ℤ) + err := by
  obtain ⟨k, h⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hA.symm
  have := cs_switch (k := k) (by exact_mod_cast Nat.pos_of_neZero Q) (by exact_mod_cast hq) bit pw π u μ Y
    hb hπ hu hY (by linarith) hρ hr
  refine ⟨e' - (ρ - (∑ i, bit i * π i + ∑ i, μ i * Y i + q * k)), by linarith [abs_sub e' (ρ - (∑ i, bit i * π i + ∑ i, μ i * Y i + q * k))], ?_⟩
  rw [hk]; push_cast; simp; ring
/-- as vectors: Eval + μY = [C Π]_s. hbits is bits·Pow, hPi is gq·gq^-1 -/
theorem cs_vec {Q q : ℕ} [NeZero Q] (hq : 0 < q) {K b g : Type} [Fintype K] [Fintype b] [Fintype g]
    {r : K → ZMod Q} {Z : Matrix K a (ZMod Q)} {B : Matrix K m (ZMod Q)} {CP : Matrix K w (ZMod Q)}
    {H : Matrix a w ℤ} {Y : Matrix m w ℤ} {z y} {bz by' h γ bk W : ℤ} (u μ : m → ℤ)
    (ke : CP - B * up (R := ZMod Q) Y = Z * up (R := ZMod Q) H) (hH : Col H h) (hY : Col Y γ)
    (hz : Enc r Z z bz) (hy : Enc r B y by') (h0 : 0 ≤ bz) (h1 : 0 ≤ by') (h2 : 0 ≤ bk)
    (hu : ∀ i, 2 * |q * u i - Q * μ i| ≤ q) (bit : b → ℤ) (hb : ∀ i, |bit i| ≤ 1) (pw π : b → w → ℤ)
    (hbits : ∀ x, (r ᵥ* CP) x = (∑ i, bit i * pw i x : ℤ)) (hπ : ∀ i x, 2 * |Q * π i x - q * pw i x| ≤ Q)
    (gq : g → ℤ) {Pd : Matrix (b × g) w ℤ} (hP : Col Pd W)
    (hPi : ∀ i x, ∑ j, (gq j : ZMod q) * Pd (i,j) x = π i x)
    {s : ν → ZMod q} {C : Matrix ν (b × g) (ZMod q)} {c} (hc : Enc s C c bk) (ρ : w → ℤ)
    (hρ : ∀ x, 2 * |Q * ρ x - q * (((z ᵥ* up H + (y + fun i => (u i : ZMod Q)) ᵥ* up Y) x).val : ℤ)| ≤ Q)
    (hr : q * (bz*h + (by'+1)*γ) ≤ Q) :
    Enc s (C * up (R := ZMod q) Pd) ((c + fun i => (bit i.1 * gq i.2 : ZMod q)) ᵥ* up Pd
      - (fun x => (ρ x : ZMod q)) + (fun i => (μ i : ZMod q)) ᵥ* up Y) (bk*W + Fintype.card b + 2) := by
  obtain ⟨e, he, hv⟩ := cs_big (fun i => (u i : ZMod Q)) ke hH hY hz hy h0 h1
  obtain ⟨e', he', hv'⟩ := hc.mul h2 hP
  have key := fun x => cs_eval (e := e x) (e' := e' x) hq bit (pw · x) (π · x) u μ (Y · x) hb (hπ · x) hu (hY x)
    (by
      have := congrFun (sub_eq_iff_eq_add.1 hv) x
      rw [Int.cast_natCast, ZMod.natCast_zmod_val, this, Pi.add_apply, Pi.add_apply, hbits]
      simp [vecMul, dotProduct, up]; ring)
    (hρ x) (le_trans (mul_le_mul_of_nonneg_left (by linarith [he x]) (by positivity)) hr)
    ((s ᵥ* (C * up (R := ZMod q) Pd)) x) (((c + fun i => (bit i.1 * gq i.2 : ZMod q)) ᵥ* up Pd) x)
    (by
      rw [add_vecMul, hv']
      simp [vecMul, dotProduct, up, Fintype.sum_prod_type, ← hPi, mul_sum, mul_assoc]; ring)
  choose err h3 h4 using key
  refine ⟨err, fun x => ?_, ?_⟩
  · have := he' x; have := h3 x; have : (0:ℤ) ≤ Fintype.card b := by positivity
    linarith
  · ext x
    rw [Pi.add_apply, Pi.sub_apply, h4 x, Pi.add_apply]
    simp [vecMul, dotProduct, up]; ring
/-- end to end: tag in the leaf tree (tree_enc), climb, list, at every level j -/
theorem release {q : ℕ} [NeZero q] {p Δ B nu : ℤ} (hq : (q:ℤ) = p*Δ) (hΔ : 0 < Δ) (k : Pub (ZMod q) ν m)
    (s t : ν → ZMod q) (e : ℕ) (A Bo : ℕ → Matrix ν m (ZMod q)) (c yb : ℕ → m → ZMod q) (τ Tr)
    (ev : ℕ → ℕ → m → ZMod q) (φ N : ℕ → ℤ) (hB : 0 ≤ B) (hP : k.P0 e = root k.G k.gi A 0 Tr)
    (hin : mem τ 0 Tr = true) (hc : ∀ d, Enc s (A d - if τ d then k.G else 0) (c d) B)
    (hφ : ∀ j, 0 ≤ φ j) (hn : 0 ≤ nu) (h0 : ∀ j, 0 ≤ N j) (hl : depth Tr * (B * k.γ) ≤ N 0)
    (hy : ∀ j, bit e j → Enc s (k.D j (2*(e/2^(j+1))) 0 - k.G) (yb j - t ᵥ* Bo j) (φ j))
    (hv : ∀ j c, bit e j → Enc s (k.Xl j c e) (ev j c + t ᵥ* (Bo j * up (R := ZMod q) (k.Zt j (e/2^(j+1)) c))) nu)
    (hN : ∀ j, φ j * k.γ + nu + (j+2) * (N j * k.γ) ≤ N (j+1)) (j : ℕ) {V : Matrix m w ℤ} (hV : Col V k.γ)
    (hE : 2*(N j * k.γ) ≤ Δ) (r : ZMod q) (x : w) :
    let tr : ℤ := ((s ᵥ* (k.D j (e/2^j) 0 * up (R := ZMod q) V)) x + r).val
    let v : ℤ := ((k.climb e (psum k.G k.gi A τ c 0 Tr) yb ev j 0 ᵥ* up (R := ZMod q) V) x + r).val
    rnd p Δ tr = rnd p Δ (v - N j * k.γ) ∨ rnd p Δ tr = rnd p Δ (v + N j * k.γ) := by
  have h := tree_enc k.G k.gi A k.hg k.hc hB (by linarith [k.h1]) s τ c hc Tr 0
  simp only [hin, ite_true, sub_zero, ← hP] at h
  have := k.inv s t e _ yb ev Bo φ N nu hφ hn h0 (h.mono hl) hy hv hN j 0 (by omega)
  simp only [Pub.off, ne_eq, not_true, false_and, ite_false, sub_zero] at this
  exact filed hq hΔ this (h0 j) hV hE r x
/-- the left siblings on e's path tile [0,e) exactly (one per level) -/
theorem sib_iff : ∀ e x : ℕ, x < e ↔ ∃ j, bit e j ∧ x / 2^j = 2 * (e / 2^(j+1)) := by
  intro e x
  refine ⟨?_, fun ⟨j, hb, h⟩ => ?_⟩
  · induction e using Nat.strong_induction_on generalizing x with
    | _ e ih =>
      intro h
      by_cases c : x / 2 = e / 2
      · exact ⟨0, by unfold bit; simp; omega, by simp; omega⟩
      · obtain ⟨j, hb, hj⟩ := ih (e/2) (by omega) (x/2) (by omega)
        refine ⟨j+1, ?_, ?_⟩
        · unfold bit at *; rwa [pow_succ', ← Nat.div_div_eq_div_mul]
        · rwa [pow_succ' 2 j, pow_succ' 2 (j+1), ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul e 2]
  · have := half e j; rw [if_pos hb] at this
    exact Nat.lt_of_div_lt_div (c := 2^j) (by omega)
/-- a node (j,i) is itself if of level 0 or ready, else the expansions of its two children -/
def expand (ready : ℕ × ℕ → Prop) [DecidablePred ready] : ℕ → ℕ → List (ℕ × ℕ)
  | 0, i => [(0, i)]
  | j+1, i => if ready (j+1, i) then [(j+1, i)] else expand ready j (2*i) ++ expand ready j (2*i+1)
/-- the lagged cover of place e: expansions of the left siblings of e at levels j < J -/
def lagCover (ready : ℕ × ℕ → Prop) [DecidablePred ready] (e : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | J+1 => lagCover ready e J ++ (if bit e J then expand ready J (2*(e/2^(J+1))) else [])
theorem expand_node (ready : ℕ × ℕ → Prop) [DecidablePred ready] (x : ℕ) :
    ∀ j i, ∀ B ∈ expand ready j i, x / 2^B.1 = B.2 → x / 2^j = i
  | 0, i, B, hB, h => by
      simp only [expand, List.mem_singleton] at hB; subst hB; exact h
  | j+1, i, B, hB, h => by
      simp only [expand] at hB
      split_ifs at hB with hc
      · simp only [List.mem_singleton] at hB; subst hB; exact h
      · have key : x / 2^j / 2 = i := by
          rcases List.mem_append.mp hB with hB | hB
          · have := expand_node ready x j _ B hB h; omega
          · have := expand_node ready x j _ B hB h; omega
        rw [pow_succ, ← Nat.div_div_eq_div_mul]; exact key
theorem expand_covers (ready : ℕ × ℕ → Prop) [DecidablePred ready] (x : ℕ) :
    ∀ j i, x / 2^j = i → ∃ B ∈ expand ready j i, x / 2^B.1 = B.2
  | 0, i, h => ⟨(0,i), by simp [expand], h⟩
  | j+1, i, h => by
      simp only [expand]
      split_ifs with hc
      · exact ⟨(j+1,i), by simp, h⟩
      · have h3 : x / 2^j / 2 = i := by rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact h
        have h4 : x / 2^j = 2*i ∨ x / 2^j = 2*i+1 := by omega
        rcases h4 with h4 | h4
        · obtain ⟨B, hB, he⟩ := expand_covers ready x j _ h4
          exact ⟨B, List.mem_append_left _ hB, he⟩
        · obtain ⟨B, hB, he⟩ := expand_covers ready x j _ h4
          exact ⟨B, List.mem_append_right _ hB, he⟩
theorem expand_eq (ready : ℕ × ℕ → Prop) [DecidablePred ready] (x : ℕ) :
    ∀ j i, ∀ B ∈ expand ready j i, ∀ B' ∈ expand ready j i,
      x / 2^B.1 = B.2 → x / 2^B'.1 = B'.2 → B = B'
  | 0, i, B, hB, B', hB', _, _ => by
      simp only [expand, List.mem_singleton] at hB hB'; rw [hB, hB']
  | j+1, i, B, hB, B', hB', h, h' => by
      simp only [expand] at hB hB'
      split_ifs at hB hB' with hc
      · simp only [List.mem_singleton] at hB hB'; rw [hB, hB']
      · rcases List.mem_append.mp hB with hB | hB <;>
          rcases List.mem_append.mp hB' with hB' | hB'
        · exact expand_eq ready x j _ B hB B' hB' h h'
        · have g1 := expand_node ready x j _ B hB h
          have g2 := expand_node ready x j _ B' hB' h'
          exfalso; omega
        · have g1 := expand_node ready x j _ B hB h
          have g2 := expand_node ready x j _ B' hB' h'
          exfalso; omega
        · exact expand_eq ready x j _ B hB B' hB' h h'
theorem mem_lag (ready : ℕ × ℕ → Prop) [DecidablePred ready] (e : ℕ) (B : ℕ × ℕ) :
    ∀ J, B ∈ lagCover ready e J ↔ ∃ j, j < J ∧ bit e j ∧ B ∈ expand ready j (2*(e/2^(j+1)))
  | 0 => by simp [lagCover]
  | J+1 => by
      rw [lagCover, List.mem_append, mem_lag ready e B J]
      constructor
      · rintro (⟨j, hj, hb, hB⟩ | hB)
        · exact ⟨j, by omega, hb, hB⟩
        · split_ifs at hB with hb
          · exact ⟨J, by omega, hb, hB⟩
          · simp at hB
      · rintro ⟨j, hj, hb, hB⟩
        by_cases hjJ : j < J
        · exact Or.inl ⟨j, hjJ, hb, hB⟩
        · obtain rfl : j = J := by omega
          exact Or.inr (by rw [if_pos hb]; exact hB)
theorem sib_lt (e x a b : ℕ) (ha : x / 2^a = 2*(e/2^(a+1))) (hb : bit e b)
    (hb2 : x / 2^b = 2*(e/2^(b+1))) (hab : a < b) : False := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a+1+d := ⟨b-(a+1), by omega⟩
  have s1 : x / 2^(a+1) = x / 2^a / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have s2 : x / 2^(a+1) = e / 2^(a+1) := by omega
  have s3 : x / 2^(a+1+d) = e / 2^(a+1+d) := by
    rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, s2]
  unfold bit at hb; omega
/-- for e < 2^J the lagged cover partitions [0,e): x < e iff some node holds x, and at most one does -/
theorem lagCover_part (ready : ℕ × ℕ → Prop) [DecidablePred ready] (e J x : ℕ) (hJ : e < 2^J) :
    (x < e ↔ ∃ B ∈ lagCover ready e J, x / 2^B.1 = B.2) ∧
    ∀ B ∈ lagCover ready e J, ∀ B' ∈ lagCover ready e J, x / 2^B.1 = B.2 → x / 2^B'.1 = B'.2 → B = B' := by
  refine ⟨⟨fun h => ?_, fun hh => ?_⟩, fun B hB B' hB' h h' => ?_⟩
  · obtain ⟨j, hb, hj⟩ := (sib_iff e x).1 h
    have hjJ : j < J := by
      by_contra hc
      have h1 : 2^J ≤ 2^j := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : e / 2^j = 0 := Nat.div_eq_of_lt (by omega)
      unfold bit at hb; rw [h2] at hb; simp at hb
    obtain ⟨B, hB, he⟩ := expand_covers ready x j _ hj
    exact ⟨B, (mem_lag ready e B J).2 ⟨j, hjJ, hb, hB⟩, he⟩
  · obtain ⟨B, hB, hx⟩ := hh
    obtain ⟨j, -, hb, hB⟩ := (mem_lag ready e B J).1 hB
    exact (sib_iff e x).2 ⟨j, hb, expand_node ready x j _ B hB hx⟩
  · obtain ⟨j, -, hb, hB⟩ := (mem_lag ready e B J).1 hB
    obtain ⟨j', -, hb', hB'⟩ := (mem_lag ready e B' J).1 hB'
    have g := expand_node ready x j _ B hB h
    have g' := expand_node ready x j' _ B' hB' h'
    rcases lt_trichotomy j j' with c | rfl | c
    · exact (sib_lt e x j j' g hb' g' c).elim
    · exact expand_eq ready x j _ B hB B' hB' h h'
    · exact (sib_lt e x j' j g' hb g c).elim
/-- shape of an expansion: levels at most j, each node of level 0 or ready, and the parent of a replaced node not ready -/
theorem expand_shape (ready : ℕ × ℕ → Prop) [DecidablePred ready] : ∀ j i, ∀ B ∈ expand ready j i,
    B.1 ≤ j ∧ (B.1 = 0 ∨ ready B) ∧ (B = (j,i) ∨ ¬ ready (B.1+1, B.2/2))
  | 0, i, B, hB => by
      simp only [expand, List.mem_singleton] at hB; subst hB
      exact ⟨le_rfl, Or.inl rfl, Or.inl rfl⟩
  | j+1, i, B, hB => by
      simp only [expand] at hB
      split_ifs at hB with hc
      · simp only [List.mem_singleton] at hB; subst hB
        exact ⟨le_rfl, Or.inr hc, Or.inl rfl⟩
      · have key : ∀ i', i' / 2 = i → B ∈ expand ready j i' → B.1 ≤ j+1 ∧ (B.1 = 0 ∨ ready B) ∧
            (B = (j+1,i) ∨ ¬ ready (B.1+1, B.2/2)) := by
          intro i' hi' hB'
          obtain ⟨h1, h2, h3⟩ := expand_shape ready j i' B hB'
          refine ⟨by omega, h2, Or.inr ?_⟩
          rcases h3 with h3 | h3
          · subst h3; simpa [hi'] using hc
          · exact h3
        rcases List.mem_append.mp hB with hB | hB
        · exact key _ (by omega) hB
        · exact key _ (by omega) hB
/-- Single use with lagged covers, any ready: a use at x hit at its leaf and at every node over it that has a
table when y is spent, and a use at y with no hit in the lagged covers of y and y-1, force x into y's window. -/
theorem once_lag (ready : ℕ → ℕ × ℕ → Prop) [∀ z, DecidablePred (ready z)] (hit : ℕ → ℕ → ℕ → Prop)
    (x y J : ℕ)
    (hx : ∀ z, z = y ∨ z + 1 = y → z % 2 = x % 2 → ∀ j, j = 0 ∨ ready z (j, x / 2 / 2^j) → hit (x % 2) j (x / 2 / 2^j))
    (h : x ≤ y) (hJ : y / 2 < 2^J)
    (hy : ∀ z, z = y ∨ z + 1 = y → ∀ B ∈ lagCover (ready z) (z/2) J, ¬ hit (z % 2) B.1 B.2) :
    x = y ∨ x + 1 = y := by
  by_contra c
  obtain ⟨z, hz, h1, h2⟩ : ∃ z, (z = y ∨ z + 1 = y) ∧ z % 2 = x % 2 ∧ x / 2 < z / 2 := by
    by_cases p : y % 2 = x % 2
    · exact ⟨y, .inl rfl, p, by omega⟩
    · exact ⟨y-1, by omega, by omega, by omega⟩
  have hzJ : z / 2 < 2^J := by omega
  obtain ⟨B, hB, he⟩ := (lagCover_part (ready z) (z/2) J (x/2) hzJ).1.1 h2
  apply hy z hz B hB
  obtain ⟨j, -, -, hB⟩ := (mem_lag _ _ B J).1 hB
  rw [h1, ← he]
  exact hx z hz h1 B.1 (by rw [he]; exact (expand_shape _ j _ B hB).2.1)
/-- the nodes that hold a use at x when y is spent: those of its lane over its place that are its leaf or have a table -/
def filedAt (ready : ℕ → ℕ × ℕ → Prop) (x y lane j i : ℕ) : Prop :=
  lane = x % 2 ∧ x / 2 / 2^j = i ∧ (j = 0 ∨ ∃ z, (z = y ∨ z + 1 = y) ∧ z % 2 = lane ∧ ready z (j, i))
/-- With the use at x filed at these nodes and no others, the covers show no hit exactly when x is in y's window. -/
theorem once_lag_filed (ready : ℕ → ℕ × ℕ → Prop) [∀ z, DecidablePred (ready z)] (x y J : ℕ)
    (h : x ≤ y) (hJ : y / 2 < 2^J) :
    (∀ z, z = y ∨ z + 1 = y → ∀ B ∈ lagCover (ready z) (z/2) J, ¬ filedAt ready x y (z % 2) B.1 B.2) ↔
      x = y ∨ x + 1 = y := by
  refine ⟨once_lag ready (filedAt ready x y) x y J
    (fun z hz hl j hj => ⟨rfl, rfl, hj.imp_right fun r => ⟨z, hz, hl, r⟩⟩) h hJ, fun hw z hz B hB hf => ?_⟩
  have := (lagCover_part (ready z) (z/2) J (x/2) (by omega)).1.2 ⟨B, hB, hf.2.1⟩
  have := hf.1
  omega
theorem expand_nodup (ready : ℕ × ℕ → Prop) [DecidablePred ready] : ∀ j i, (expand ready j i).Nodup
  | 0, i => by simp [expand]
  | j+1, i => by
      simp only [expand]
      split_ifs with hc
      · simp
      · refine (expand_nodup ready j _).append (expand_nodup ready j _) ?_
        intro B h1 h2
        have hx : (B.2 * 2^B.1) / 2^B.1 = B.2 := Nat.mul_div_cancel _ (by positivity)
        have g1 := expand_node ready _ j _ B h1 hx
        have g2 := expand_node ready _ j _ B h2 hx
        omega
theorem lagCover_nodup (ready : ℕ × ℕ → Prop) [DecidablePred ready] (e : ℕ) :
    ∀ J, (lagCover ready e J).Nodup
  | 0 => by simp [lagCover]
  | J+1 => by
      rw [lagCover]
      split_ifs with hb
      · refine (lagCover_nodup ready e J).append (expand_nodup ready J _) ?_
        intro B h1 h2
        obtain ⟨j, hj, hbj, hB⟩ := (mem_lag ready e B J).1 h1
        have hx : (B.2 * 2^B.1) / 2^B.1 = B.2 := Nat.mul_div_cancel _ (by positivity)
        exact sib_lt e _ j J (expand_node ready _ j _ B hB hx) hb (expand_node ready _ J _ B h2 hx) hj
      · simpa using lagCover_nodup ready e J
/-- Lemma 5, no late leaf: under the schedule, every node of the lagged cover of place e is ready. -/
theorem lagCover_ready (ready : ℕ × ℕ → Prop) [DecidablePred ready] (e J : ℕ)
    (hr : ∀ j i, (i+1)*2^j + 2^j - 1 ≤ e → ready (j, i)) : ∀ B ∈ lagCover ready e J, ready B := by
  intro B hB
  obtain ⟨j, -, hb, hB⟩ := (mem_lag ready e B J).1 hB
  rcases (expand_shape ready j _ B hB).2.1 with h0 | h0
  · have hx : B.2 / 2^B.1 = B.2 := by rw [h0]; simp
    have hlt := (sib_iff e B.2).2 ⟨j, hb, expand_node ready B.2 j _ B hB hx⟩
    obtain ⟨l, i⟩ := B
    simp only at h0 hlt; subst h0
    apply hr; simp only [pow_zero, mul_one]; omega
  · exact h0
theorem lag_arith (e l i : ℕ) (hA : (i+1)*2^l + 2^l - 1 ≤ e)
    (hB : ¬ (i/2+1)*2^(l+1) + 2^(l+1) - 1 ≤ e) : i + 2 ≤ (e+1)/2^l ∧ (e+1)/2^l ≤ i + 3 := by
  have hp : 0 < 2^l := by positivity
  obtain ⟨q, hq⟩ : ∃ q, i/2 = q := ⟨_, rfl⟩
  rw [hq] at hB
  have e1 : (i+2)*2^l = (i+1)*2^l + 2^l := by ring
  have e2 : (q+1)*2^(l+1) + 2^(l+1) = (2*q+4)*2^l := by ring
  constructor
  · rw [Nat.le_div_iff_mul_le hp]; omega
  · have : (e+1)/2^l < 2*q+4 := by rw [Nat.div_lt_iff_lt_mul hp]; omega
    omega
theorem lagCover_mem_idx (ready : ℕ × ℕ → Prop) [DecidablePred ready] (e J : ℕ)
    (hr : ∀ j i, ready (j, i) ↔ (i+1)*2^j + 2^j - 1 ≤ e) :
    ∀ B ∈ lagCover ready e J, B.1 < J ∧ B.2 + 2 ≤ (e+1)/2^B.1 ∧ (e+1)/2^B.1 ≤ B.2 + 3 := by
  intro B hB
  have hrd := lagCover_ready ready e J (fun j i h => (hr j i).2 h) B hB
  obtain ⟨j, hj, hb, hB'⟩ := (mem_lag ready e B J).1 hB
  obtain ⟨h1, -, h3⟩ := expand_shape ready j _ B hB'
  have hnr : ¬ ready (B.1+1, B.2/2) := by
    rcases h3 with h3 | h3
    · rw [h3, hr]
      show ¬ ((2*(e/2^(j+1))/2 + 1) * 2^(j+1) + 2^(j+1) - 1 ≤ e)
      have hp : 0 < 2^(j+1) := by positivity
      have d : 2*(e/2^(j+1))/2 = e/2^(j+1) := by omega
      rw [d]
      have m1 := Nat.div_add_mod e (2^(j+1))
      have m2 := Nat.mod_lt e hp
      have c : (e/2^(j+1)+1)*2^(j+1) = 2^(j+1)*(e/2^(j+1)) + 2^(j+1) := by ring
      omega
    · exact h3
  have hrd' := (hr B.1 B.2).1 hrd
  have hnr' := mt (hr (B.1+1) (B.2/2)).2 hnr
  exact ⟨by omega, lag_arith e B.1 B.2 hrd' hnr'⟩
theorem expand_length_pos (ready : ℕ × ℕ → Prop) [DecidablePred ready] :
    ∀ j i, 1 ≤ (expand ready j i).length
  | 0, i => by simp [expand]
  | j+1, i => by
      simp only [expand]
      split_ifs with hc
      · simp
      · rw [List.length_append]; have := expand_length_pos ready j (2*i); omega
/-- if ready' implies ready, the expansion under ready is at most as long as under ready' -/
theorem expand_length_mono (ready ready' : ℕ × ℕ → Prop) [DecidablePred ready] [DecidablePred ready']
    (h : ∀ B, ready' B → ready B) : ∀ j i, (expand ready j i).length ≤ (expand ready' j i).length
  | 0, i => by simp [expand]
  | j+1, i => by
      simp only [expand]
      by_cases c' : ready' (j+1, i)
      · rw [if_pos (h _ c'), if_pos c']
      · rw [if_neg c', List.length_append]
        have a1 := expand_length_mono ready ready' h j (2*i)
        have a2 := expand_length_mono ready ready' h j (2*i+1)
        have b1 := expand_length_pos ready' j (2*i)
        by_cases c : ready (j+1, i)
        · rw [if_pos c, List.length_singleton]; omega
        · rw [if_neg c, List.length_append]; omega
/-- if ready' implies ready, the lagged cover under ready is at most as long as under ready' -/
theorem lagCover_length_mono (ready ready' : ℕ × ℕ → Prop) [DecidablePred ready] [DecidablePred ready']
    (h : ∀ B, ready' B → ready B) (e : ℕ) :
    ∀ J, (lagCover ready e J).length ≤ (lagCover ready' e J).length
  | 0 => by simp [lagCover]
  | J+1 => by
      simp only [lagCover, List.length_append]
      have := lagCover_length_mono ready ready' h e J
      split_ifs with hb
      · have := expand_length_mono ready ready' h J (2*(e/2^(J+1))); omega
      · simp only [List.length_nil]; omega
/-- the exact schedule: node (j,i) is ready at place e iff (i+1)2^j + 2^j - 1 ≤ e -/
def sched (e : ℕ) (B : ℕ × ℕ) : Prop := (B.2+1)*2^B.1 + 2^B.1 - 1 ≤ e
instance (e : ℕ) : DecidablePred (sched e) := fun B => by unfold sched; infer_instance
theorem pairs_card (e K : ℕ) : ((Finset.range K).biUnion fun l =>
    ({(l, (e+1)/2^l - 3), (l, (e+1)/2^l - 2)} : Finset (ℕ × ℕ))).card ≤ 2*K :=
  calc _ ≤ ∑ l ∈ Finset.range K, ({(l, (e+1)/2^l - 3), (l, (e+1)/2^l - 2)} : Finset (ℕ × ℕ)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ l ∈ Finset.range K, 2 :=
        Finset.sum_le_sum fun l _ => (Finset.card_insert_le _ _).trans (by simp)
    _ = 2*K := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
/-- under the exact schedule and e < 2^J, the lagged cover has at most 2J - 1 nodes -/
theorem lagCover_length_sched (e J : ℕ) (hJ : 1 ≤ J) (he : e < 2^J) :
    (lagCover (sched e) e J).length ≤ 2*J - 1 := by
  obtain ⟨K, rfl⟩ : ∃ K, J = K+1 := ⟨J-1, by omega⟩
  have hr : ∀ j i, sched e (j, i) ↔ (i+1)*2^j + 2^j - 1 ≤ e := fun j i => Iff.rfl
  have hp : 2^(K+1) = 2*2^K := by ring
  rw [← List.toFinset_card_of_nodup (lagCover_nodup (sched e) e (K+1))]
  calc _ ≤ (((Finset.range K).biUnion fun l =>
          ({(l, (e+1)/2^l - 3), (l, (e+1)/2^l - 2)} : Finset (ℕ × ℕ))) ∪ {(K, 0)}).card := by
        apply Finset.card_le_card
        intro B hB
        rw [List.mem_toFinset] at hB
        obtain ⟨h1, h2, h3⟩ := lagCover_mem_idx (sched e) e (K+1) hr B hB
        obtain ⟨b1, b2⟩ := B
        simp only at h1 h2 h3
        rw [Finset.mem_union]
        by_cases hb1 : b1 < K
        · left
          rw [Finset.mem_biUnion]
          refine ⟨b1, Finset.mem_range.2 hb1, ?_⟩
          have key : b2 = (e+1)/2^b1 - 3 ∨ b2 = (e+1)/2^b1 - 2 := by omega
          rcases key with h | h <;> subst h <;> simp
        · right
          have hK : b1 = K := by omega
          subst hK
          have hk : 0 < 2^b1 := by positivity
          have h4 : (e+1)/2^b1 < 3 := by rw [Nat.div_lt_iff_lt_mul hk]; omega
          have h5 : b2 = 0 := by omega
          subst h5; simp
    _ ≤ 2*(K+1) - 1 := by
        refine (Finset.card_union_le _ _).trans ?_
        rw [Finset.card_singleton]
        have := pairs_card e K
        omega
/-- Lemma 5, one lane: if every node is ready by its schedule, the lagged cover of place e < 2^J has at most 2J - 1 nodes. -/
theorem lagCover_length (ready : ℕ × ℕ → Prop) [DecidablePred ready] (e J : ℕ) (hJ : 1 ≤ J) (he : e < 2^J)
    (hr : ∀ j i, (i+1)*2^j + 2^j - 1 ≤ e → ready (j, i)) :
    (lagCover ready e J).length ≤ 2*J - 1 :=
  (lagCover_length_mono ready (sched e) (fun ⟨j, i⟩ h => hr j i h) e J).trans
    (lagCover_length_sched e J hJ he)
/-- The canonical tree is clean. -/
theorem ys_clean (k : Pub R ν m) (s : ν → R) (y) {S : ℤ} : ∀ j i,
    (∀ x, x / 2^j = i → Enc s (k.P0 x - k.G) (y x) S) →
      Clean k.G s k.γ S j (k.D j i 0) (ys k y j i)
  | 0, i, h => by
      have := h i (by simp)
      simp only [Pub.D, ys]
      exact Clean.leaf this
  | j+1, i, h => by
      have d : ∀ x, x / 2^(j+1) = x / 2^j / 2 := fun x => by rw [pow_succ, Nat.div_div_eq_div_mul]
      have := Clean.node (k.X j i 0) (k.Zt j i 0) (k.gi (k.G - k.X j i 0))
        (ys_clean k s y j (2*i) fun x hx => h x (by rw [d]; omega))
        (ys_clean k s y j (2*i+1) fun x hx => h x (by rw [d]; omega))
        (k.hc _) (k.hc _) (by rw [Pub.Zt, k.hg]; simp [Pub.T]) (k.hg _)
      have e : k.D (j+1) i 0 = k.D j (2*i) 0 * up (R := R) (k.Zt j i 0) := by
        show k.D j (2*i) 0 * up (R := R) (k.Zt j i 0) + _ = _
        simp
      rw [e]
      exact this

/-- With no table missing, a lane's cover has at most one node per level. -/
theorem lagCover_length_full (ready : ℕ × ℕ → Prop) [DecidablePred ready] (e J : ℕ)
    (hr : ∀ j i, (i+1)*2^j ≤ e → ready (j, i)) : (lagCover ready e J).length ≤ J := by
  induction J with
  | zero => simp [lagCover]
  | succ J ih =>
    simp only [lagCover, List.length_append]
    split_ifs with hb
    · have hr' : ready (J, 2*(e/2^(J+1))) := by
        apply hr
        have h1 := half e J
        rw [if_pos hb] at h1
        have h2 := Nat.div_mul_le_self e (2^J)
        rw [← h1]
        exact h2
      have hx : expand ready J (2*(e/2^(J+1))) = [(J, 2*(e/2^(J+1)))] := by
        cases J with
        | zero => simp [expand]
        | succ J => rw [expand, if_pos hr']
      rw [hx, List.length_singleton]
      omega
    · simp only [List.length_nil]
      omega

end BalancedTreeRelease
#print axioms BalancedTreeRelease.lagCover_ready
#print axioms BalancedTreeRelease.lagCover_length
#print axioms BalancedTreeRelease.expand_length_pos
#print axioms BalancedTreeRelease.expand_length_mono
#print axioms BalancedTreeRelease.lagCover_length_mono
#print axioms BalancedTreeRelease.pairs_card
#print axioms BalancedTreeRelease.lagCover_length_sched
#print axioms BalancedTreeRelease.lagCover_part
#print axioms BalancedTreeRelease.once_lag
#print axioms BalancedTreeRelease.once_lag_filed
#print axioms BalancedTreeRelease.clean
#print axioms BalancedTreeRelease.ys_enc
#print axioms BalancedTreeRelease.release
#print axioms BalancedTreeRelease.cs_vec
#print axioms BalancedTreeRelease.cs_eval
#print axioms BalancedTreeRelease.sib_iff
#print axioms BalancedTreeRelease.cs_big
#print axioms BalancedTreeRelease.cs_switch
#print axioms BalancedTreeRelease.Pub.inv
#print axioms BalancedTreeRelease.ys_clean
#print axioms BalancedTreeRelease.lagCover_length_full
