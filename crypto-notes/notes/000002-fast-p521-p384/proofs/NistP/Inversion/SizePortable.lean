import NistP.Inversion.SizeCut

/-!
# The inversion with a lagged update with cuts

The update lags one pass and the steps run on words; this proof leaves half a pass more than there are steps left.
-/
namespace NistP.Inversion

theorem ediv_cong {N k : Nat} {a b : Int} (h : (2 : Int) ^ (N + k) ∣ a - b) :
    (2 : Int) ^ k ∣ a / 2 ^ N - b / 2 ^ N := by
  obtain ⟨c, hc⟩ := h
  rw [show a = b + 2 ^ N * (2 ^ k * c) by linear_combination hc, Int.add_mul_ediv_left _ _ (by positivity)]
  simp

theorem word_ediv_cong {N : Nat} (h30 : N ≤ 30) {a b : Int} (h : (2 : Int) ^ (N + 2 * N) ∣ a - b) :
    (2 : Int) ^ (2 * N) ∣ (word (b / 2 ^ N)).toNat - a / 2 ^ N := by
  have := ((pow_dvd_pow 2 (by omega : 2 * N ≤ 64)).trans (word_dvd (b / 2 ^ N))).sub (ediv_cong h)
  convert this using 1; ring

theorem msb_counter {y : Int} (hy : |y| ≤ 2 ^ 40) : (word (-(y + 1))).msb = decide (0 ≤ y) := by
  rw [abs_le] at hy
  rw [msb_word]; congr 1; apply propext; omega

/-- The two groups of a pass need `f` and `g` modulo `2^(3N)` only. -/
theorem twoGroups {N : Nat} (h1 : 1 ≤ N) (h30 : N ≤ 30) (s : State) (ho : s.f % 2 = 1) (hy : |s.y| ≤ 2 ^ 40)
    {f g : Int} (hf : (2 : Int) ^ (N + 2 * N) ∣ -s.f - f) (hg : (2 : Int) ^ (N + 2 * N) ∣ s.g - g) :
    let A := halvedGroup N (word (-s.f % 2 ^ N)) (word (s.g % 2 ^ N)) (word (-(s.y + 1)))
      (word (f / 2 ^ N)) (word (g / 2 ^ N))
    let B := halvedGroup N A.2.f0 A.2.g0 A.1 (A.2.f >>> N) (A.2.g >>> N)
    B.2.mat.mul A.2.mat = (mat halfDelta s (2 * N)).conj ∧
    B.1 = word (-((run halfDelta s (2 * N)).y + 1)) ∧
    B.2.f0 = word (-(run halfDelta s (2 * N)).f % 2 ^ N) ∧ B.2.g0 = word ((run halfDelta s (2 * N)).g % 2 ^ N) := by
  have p : (2 : Int) ^ N ≤ 2 ^ 62 := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨a1, a2⟩ := halvedGroup_holds h1 h30 (k := 2 * N) (by omega) (by omega) s ho (by omega)
    (word_ediv_cong h30 hf) (word_ediv_cong h30 hg)
  intro A B
  have hy2 := run_y_abs_le halfDelta s N
  obtain ⟨b1, b2⟩ := halvedGroup_holds h1 h30 (le_refl N) (by omega) (run halfDelta s N)
    (run_odd _ _ ho N) (by omega) (fh := A.2.f >>> N) (gh := A.2.g >>> N)
    (shr_dvd ((pow_dvd_pow 2 (by omega)).trans a2.f)) (shr_dvd ((pow_dvd_pow 2 (by omega)).trans a2.g))
  rw [← a1, ← a2.f0, ← a2.g0] at b1 b2
  have ma : A.2.mat = _ := a2.mat_eq ((mat_rowsLe _ _ _).mono p)
  have mb : B.2.mat = _ := b2.mat_eq ((mat_rowsLe _ _ _).mono p)
  have er : run halfDelta (run halfDelta s N) N = run halfDelta s (2 * N) := by
    rw [two_mul, run_add, halfDelta_drop]
  rw [er] at b1 b2
  exact ⟨by rw [ma, mb, two_mul, mat_add, Mat.conj_mul, halfDelta_drop], b1, b2.f0, b2.g0⟩

/-! ## The input 0 -/

theorem run_y_of_g_zero (s : State) (hg : s.g = 0) (n : Nat) : (run halfDelta s n).y = s.y + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := (run_of_g_zero halfDelta s (Nat.zero_le n) hg).1
    rw [run_succ]; simp [step, this, ih, halfDelta, halfKind, bit]; ring

/-- From `x = 0` the words describe some odd `F` with `g = 0`. -/
structure ZeroInv (N i : Nat) (s : Portable) : Prop where
  odd : s.f % 2 = 1
  z : s.z = word (-((2 * N * (i + 1) : Nat) + 1))
  f0 : s.f0 = word (s.f % 2 ^ N)
  g0 : s.g0 = word (0 % 2 ^ N)
  P : s.P = ⟨2 ^ (2 * N), 0, 0, 1⟩
  g : s.g = 0
  d : s.d = 0

theorem ZeroInv.groups {N : Nat} (h1 : 1 ≤ N) (h30 : N ≤ 30) {f : Int} (ho : f % 2 = 1) {y : Nat}
    (hy : y ≤ 2 ^ 40) :
    let A := halvedGroup N (word (f % 2 ^ N)) (word (0 % 2 ^ N)) (word (-(y + 1))) (word (f / 2 ^ N)) (word (0 / 2 ^ N))
    let B := halvedGroup N A.2.f0 A.2.g0 A.1 (A.2.f >>> N) (A.2.g >>> N)
    B.2.mat.mul A.2.mat = ⟨2 ^ (2 * N), 0, 0, 1⟩ ∧ B.1 = word (-((y + 2 * N : Nat) + 1)) ∧
    B.2.f0 = word (f % 2 ^ N) ∧ B.2.g0 = word (0 % 2 ^ N) := by
  have := twoGroups h1 h30 ⟨y, -f, 0⟩ (by simp only; omega) (by simp only [abs_le]; omega) (f := f) (g := 0)
    (by simp) (by simp)
  obtain ⟨e1, e2⟩ := run_of_g_zero halfDelta ⟨y, -f, 0⟩ (Nat.zero_le (2 * N)) rfl
  rw [mat_of_g_zero _ _ rfl, run_y_of_g_zero _ rfl, e1, e2] at this
  simpa [Mat.conj] using this

theorem cutPasses_zero {M w : Int} {N : Nat} (h1 : 1 ≤ N) (h30 : N ≤ 30) (hM : M % 2 = 1) {plan : Nat → Widths}
    (i : Nat) (hi : i < 2 ^ 32) (hp : ∀ j < i, N ≤ (plan j).long) :
    ZeroInv N i (Portable.cutPasses M w N plan 0 i) := by
  have hne : (2 : Int) ^ (2 * N) ≠ 0 := by positivity
  induction i with
  | zero =>
    have := ZeroInv.groups h1 h30 (f := -M) (by omega) (y := 0) (by norm_num)
    simp only [Portable.cutPasses, Portable.pass, Portable.start, zero_mul, mul_zero, add_zero,
      Int.mul_ediv_cancel_left _ hne, Int.zero_ediv] at this ⊢
    exact ⟨by simp only; omega, by simpa using this.2.1, this.2.2.1, this.2.2.2, this.1, rfl,
      by simp [montDiv]⟩
  | succ i ih =>
    obtain ⟨o, z, f0, g0, P, g, d⟩ := ih (by omega) fun j hj => hp j (by omega)
    have hy : 2 * N * (i + 1) ≤ 2 * 30 * 2 ^ 32 := by gcongr
    have hm := msb_counter (y := (2 * N * (i + 1) : Nat)) (by rw [abs_le]; omega)
    have hc := (pow_dvd_pow 2 (hp i (by omega))).trans
      (cut_dvd (plan i).long (Portable.cutPasses M w N plan 0 i).f)
    have o' : cut (plan i).long (Portable.cutPasses M w N plan 0 i).f % 2 = 1 := by
      have := (dvd_pow_self (2 : Int) (by omega : N ≠ 0)).trans hc; omega
    have := ZeroInv.groups h1 h30 o' (y := 2 * N * (i + 1)) (by omega)
    rw [← emod_eq_of_dvd_sub hc] at this
    simp only [Portable.cutPasses, Portable.cutPass, z, f0, g0, P, g, d, hm, Int.natCast_nonneg, decide_true,
      if_true, zero_mul, mul_zero, add_zero, Int.mul_ediv_cancel_left _ hne, Int.zero_ediv, cut_zero] at this ⊢
    refine ⟨o', ?_, ?_, this.2.2.2, this.1, rfl, by simp [montDiv, cut_zero]⟩
    · rw [Nat.mul_succ _ (i + 1)]; exact this.2.1
    · rw [← emod_eq_of_dvd_sub hc]; exact this.2.2.1

/-! ## Inputs prime to the modulus -/

/-- After `i + 1` turns the words describe the true state after `i + 1` passes, and the stored numbers have the bits that
still matter, and the cofactors, of the state one pass before. -/
structure CutInv (M w x : Int) (N b : Nat) (plan : Nat → Widths) (i : Nat) (s : Portable) : Prop where
  z : s.z = word (-((run halfDelta (start M x) (2 * N * (i + 1))).y + 1))
  f0 : s.f0 = word (-(run halfDelta (start M x) (2 * N * (i + 1))).f % 2 ^ N)
  g0 : s.g0 = word ((run halfDelta (start M x) (2 * N * (i + 1))).g % 2 ^ N)
  P : s.P = (blockMat halfDelta (start M x) (2 * N) i).conj
  f : (2 : Int) ^ (2 * N * (b + 1 - i) + N) ∣ -(run halfDelta (start M x) (2 * N * i)).f - s.f
  g : (2 : Int) ^ (2 * N * (b + 1 - i) + N) ∣ (run halfDelta (start M x) (2 * N * i)).g - s.g
  d : s.d = (coSeq M w plan (fun i => (blockMat halfDelta (start M x) (2 * N) i).conj) 1 i).1
  e : s.e = (coSeq M w plan (fun i => (blockMat halfDelta (start M x) (2 * N) i).conj) 1 i).2

theorem run_succ_pass (s : State) (N i : Nat) :
    run halfDelta (run halfDelta s (N * i)) N = run halfDelta s (N * (i + 1)) := by
  rw [Nat.mul_succ, run_add, halfDelta_drop]

theorem cutPasses_true {S : Sizes} (hS : S.Holds halfDelta) {M N b : Nat} {plan : Nat → Widths} (hN : S.N = 2 * N)
    (hb : S.passes = b + 1) (h2 : 2 ≤ N) (h30 : N ≤ 30) (hb' : b < 2 ^ 32) (ha : S.allows M 1 N plan = true)
    {w x : Int} (hM : (M : Int) % 2 = 1) (hle : (M : Int) ≤ 2 ^ S.bits)
    (hw : ∀ i, (2 : Int) ^ (plan i).k ∣ w * M + 1) (h0 : 0 ≤ x) (hx : x ≤ M) (hc : Int.gcd M x = 1)
    (i : Nat) (hi : i ≤ b) : CutInv M w x N b plan i (Portable.cutPasses M w N plan x i) := by
  have hne : (2 : Int) ^ (2 * N) ≠ 0 := by positivity
  induction i with
  | zero =>
    have := twoGroups (by omega) h30 (start M x) hM (by simp [start]) (f := -M) (g := x)
      (by simp [start]) (by simp [start])
    simp only [Portable.cutPasses, Portable.pass, Portable.start, zero_mul, mul_zero, add_zero, zero_add,
      Int.mul_ediv_cancel_left _ hne]
    exact ⟨by simpa [start] using this.2.1, by simpa [start] using this.2.2.1,
      by simpa [start] using this.2.2.2, by simpa [start, blockMat, halfDelta_drop] using this.1,
      by simp [start], by simp [start], by simp [montDiv, coSeq], by simp [montDiv, coSeq, hne]⟩
  | succ i ih =>
    obtain ⟨z, f0, g0, P, cf, cg, d, e⟩ := ih (by omega)
    obtain ⟨m1, m2⟩ := blockMat_spec halfDelta (start M x) hM (2 * N) i
    have ho := run_odd halfDelta (start M x) hM (2 * N * (i + 1))
    have hy := run_y_abs_le halfDelta (start M x) (2 * N * (i + 1))
    have hy' : |(run halfDelta (start M x) (2 * N * (i + 1))).y| ≤ 2 ^ 40 := by
      have : 2 * N * (i + 1) ≤ 2 * 30 * 2 ^ 32 := by gcongr; omega
      simp only [start, abs_zero, zero_add] at hy ⊢; omega
    obtain ⟨b1, b2⟩ := coSeq_le (N := S.N) (e₀ := 1) (T := fun i => (blockMat halfDelta (start M x) (2 * N) i).conj)
      hw (fun _ => hN ▸ (mat_rowsLe _ _ _).conj) (i + 1)
    obtain ⟨f1, f2, f3, f4⟩ := S.fits hS ha h2 hM hle h0 hx hc (i := i) (by omega) rfl b1 b2 fun h => by
      rw [coSeq_exact (P := fun i => (mat halfDelta (start M x) (2 * N * i)).conj) rfl
        (fun i => by rw [mat_succ_pass, Mat.conj_mul]) _ h, hN]
      simp [Mat.conj, abs_mul]
    rw [hN, hb] at f1 f2
    rw [hN] at f3 f4
    rw [show 2 * N * (b + 1 - i) + N = 2 * N + (2 * N * (b + 1 - (i + 1)) + N) by
      rw [show b + 1 - i = b + 1 - (i + 1) + 1 by omega]; ring] at cf cg
    generalize hs : Portable.cutPasses M w N plan x i = s at *
    have r1 : (2 : Int) ^ (2 * N * (b + 1 - (i + 1)) + N) ∣ -(run halfDelta (start M x) (2 * N * (i + 1))).f -
        (s.P.u * s.f + s.P.v * s.g) / 2 ^ (2 * N) := by
      have := ediv_cong (a := 2 ^ (2 * N) * -(run halfDelta (start M x) (2 * N * (i + 1))).f)
        (b := s.P.u * s.f + s.P.v * s.g) (by
          convert (cf.mul_left s.P.u).add (cg.mul_left s.P.v) using 1
          simp only [P, Mat.conj]; linear_combination -m1)
      rwa [Int.mul_ediv_cancel_left _ hne] at this
    have r2 : (2 : Int) ^ (2 * N * (b + 1 - (i + 1)) + N) ∣ (run halfDelta (start M x) (2 * N * (i + 1))).g -
        (s.P.q * s.f + s.P.r * s.g) / 2 ^ (2 * N) := by
      have := ediv_cong (a := 2 ^ (2 * N) * (run halfDelta (start M x) (2 * N * (i + 1))).g)
        (b := s.P.q * s.f + s.P.r * s.g) (by
          convert (cf.mul_left s.P.q).add (cg.mul_left s.P.r) using 1
          simp only [P, Mat.conj]; linear_combination m2)
      rwa [Int.mul_ediv_cancel_left _ hne] at this
    have c1 := cut_cong r1 (by rw [abs_neg]; exact f1)
    have c2 := cut_cong r2 f2
    have hR : N + 2 * N ≤ 2 * N * (b + 1 - (i + 1)) + N := by
      have : 2 * N * 1 ≤ 2 * N * (b + 1 - (i + 1)) := Nat.mul_le_mul_left _ (by omega)
      omega
    have := twoGroups (by omega) h30 _ ho hy' ((pow_dvd_pow 2 hR).trans c1) ((pow_dvd_pow 2 hR).trans c2)
    rw [run_succ_pass] at this
    simp only [Portable.cutPasses, Portable.cutPass, hs, z, f0, g0, msb_counter hy', decide_eq_true_eq]
    exact ⟨this.2.1, this.2.2.1, this.2.2.2, this.1, c1, c2, cut_eq (by simp [P, d, e, coSeq]) f3,
      cut_eq (by simp [P, d, e, coSeq]) f4⟩

/-- STATUS: the inversion with a lagged update (steps on words, the update one pass late) with cuts that a true table allows, half
a pass to spare: modulo a prime `p = 2^n - δ` it returns the canonical inverse of every `0 ≤ x < p`, and 0 for 0, if the
plan divides by as many bits as the steps and its scaling add up to, and the last cofactor is at most `32 p`. -/
theorem portableCut_prime {S : Sizes} (hS : S.Holds halfDelta) {p n N b : Nat} [hp : Fact p.Prime] {δ w x : Int}
    {plan : Nat → Widths} (e : 2 ^ n - δ = p) (hN : S.N = 2 * N) (hb : S.passes = b + 1) (h2 : 2 ≤ N)
    (h30 : N ≤ 30) (hb' : b < 2 ^ 32) (hδ : 0 < δ) (hδ' : 65 * δ < 2 ^ n) (ho : (p : Int) % 2 = 1)
    (hle : (p : Int) ≤ 2 ^ S.bits) (ha : S.allows p 1 N plan = true)
    (hw : ∀ i, (2 : Int) ^ (plan i).k ∣ w * p + 1) (hd : divided plan (b + 1) = 2 * N * (b + 1) + raised plan (b + 1))
    (hB : coBound p (2 * N) 1 plan (b + 1) ≤ 32 * p) (h0 : 0 ≤ x) (hx : x < p) :
    portableCut n δ w N plan b x = ((x : ZMod p)⁻¹).val := by
  have hp0 : (0 : Int) < p := by omega
  unfold portableCut
  simp only [e]
  by_cases h : x = 0
  · subst h
    have z := cutPasses_zero (w := w) (plan := plan) (by omega) h30 ho b hb' fun j hj =>
      (of_decide_eq_true (List.all_eq_true.1 ha j (List.mem_range.2 (by omega)))).1
    rw [z.P, z.d, foldFinish_spec hδ (by omega) (by simp [montDiv, e]) (by norm_num)]
    simp [montDiv]
  have hc := gcd_prime hp.out (not_dvd_of_lt h0 hx h)
  obtain ⟨-, f0, -, P, -, -, d, e'⟩ := cutPasses_true hS hN hb h2 h30 hb' ha ho hle hw h0 hx.le hc b le_rfl
  have hu := (hS p x ho h0 hx.le hle).2 hc
  rw [hN, hb] at hu
  obtain ⟨t1, t2⟩ := coSeq_tracks (N := 2 * N) (e₀ := 1) (x := x) hw
    (T := fun i => (blockMat halfDelta (start p x) (2 * N) i).conj)
    (F := fun i => -(run halfDelta (start p x) (2 * N * i)).f) (G := fun i => (run halfDelta (start p x) (2 * N * i)).g)
    (by simp [start]) rfl (fun i => by
      obtain ⟨m1, m2⟩ := blockMat_spec halfDelta (start p x) ho (2 * N) i
      simp only [Mat.conj]
      exact ⟨by linear_combination -m1, by linear_combination m2⟩) b
  obtain ⟨b1, b2⟩ := coSeq_le (N := 2 * N) (e₀ := 1) (T := fun i => (blockMat halfDelta (start p x) (2 * N) i).conj)
    hw (fun _ => (mat_rowsLe _ _ _).conj) b
  obtain ⟨m1, -⟩ := blockMat_spec halfDelta (start p x) ho (2 * N) b
  have rows : (blockMat halfDelta (start p x) (2 * N) b).conj.RowsLe (2 ^ (2 * N)) := (mat_rowsLe _ _ _).conj
  have hσ : (if (Portable.cutPasses p w N plan x b).f0.getLsbD 1 then (-1 : Int) else 1) =
      -(run halfDelta (start p x) (2 * N * (b + 1))).f := by
    rw [f0]
    obtain hf | hf : (run halfDelta (start p x) (2 * N * (b + 1))).f = 1 ∨
      (run halfDelta (start p x) (2 * N * (b + 1))).f = -1 := by omega
    all_goals rw [hf]; interval_cases N <;> decide +kernel
  rw [hσ, P, d, e']
  push_cast at t1 t2 b1 b2
  simp only [divided, raised, Nat.mul_succ] at hd
  generalize coSeq p w plan _ 1 b = c at *
  generalize (run halfDelta (start (p : Int) x) (2 * N * (b + 1))).f = f at *
  have hf : f * f = 1 := by obtain rfl | rfl : f = 1 ∨ f = -1 := by omega
                            all_goals rfl
  generalize hT : (blockMat halfDelta (start (p : Int) x) (2 * N) b) = T at *
  have size := montDiv_le (hw b) (abs_raise_le (a := (plan b).a) (N := 2 * N) (u := -f * T.conj.u)
    (v := -f * T.conj.v) (by
      obtain rfl | rfl : f = 1 ∨ f = -1 := by omega
      all_goals simpa using rows.1) b1 b2)
  have size' : |montDiv p w (plan b).k (2 ^ (plan b).a * (-f * T.conj.u * c.1 + -f * T.conj.v * c.2))| ≤
      32 * (2 ^ n - δ) := by
    rw [e]; exact size.trans (by exact_mod_cast hB)
  rw [foldFinish_spec hδ (by omega) size' (by norm_num), e]
  refine eq_inv_val (Int.emod_nonneg _ hp0.ne') (Int.emod_lt_of_pos _ hp0)
    (.inr (odd_dvd_of_dvd_pow_mul ho (divided plan b + (plan b).k) ?_))
  have k1 := montDiv_dvd (hw b) (2 ^ (plan b).a * (-f * T.conj.u * c.1 + -f * T.conj.v * c.2))
  generalize montDiv p w (plan b).k _ = y at *
  have k2 : (p : Int) ∣ y % p - y := Int.dvd_emod_sub_self
  have k3 : (2 : Int) ^ divided plan b * 2 ^ (plan b).k =
      2 ^ (2 * N * b) * 2 ^ (2 * N) * (2 ^ raised plan b * 2 ^ (plan b).a) := by
    simp only [← pow_add, hd]
  convert ((k2.mul_left (2 ^ divided plan b * 2 ^ (plan b).k * x)).add (k1.mul_left (2 ^ divided plan b * x))).add
    (((t1.mul_left (-f * T.conj.u)).add (t2.mul_left (-f * T.conj.v))).mul_left (2 ^ (plan b).a)) using 1
  simp only [Mat.conj, pow_add]
  linear_combination (-1) * k3 + (2 ^ (2 * N * b) * 2 ^ (2 * N) * (2 ^ raised plan b * 2 ^ (plan b).a)) * hf -
    (f * 2 ^ (2 * N * b) * (2 ^ raised plan b * 2 ^ (plan b).a)) * m1

end NistP.Inversion
