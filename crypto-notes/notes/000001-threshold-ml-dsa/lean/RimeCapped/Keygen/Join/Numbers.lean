import RimeCapped.Statement.Keygen.Claim
/-! # The terms of key generation at counted calls, in closed form -/
noncomputable section
namespace RimeCapped.Keygen
open Classical Finset Function Common Hops

theorem pairs_nonneg (a : ℕ) : (0 : ℝ) ≤ a * (a - 1) := by
  rcases a with _ | a
  · simp
  · push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
theorem pos_counted (q : ℕ) : Hops.Pos (Gains.counted q) := fun k n => by
  have h := pairs_nonneg (k * q + n)
  push_cast at h
  refine ⟨fun μ m => ⟨le_rfl, ?_, ?_⟩, fun M => ?_⟩ <;> simp only [Gains.counted] <;> positivity
theorem root_le {a b : ℝ} (h : a ≤ b) (hb : 0 ≤ b) : (√a + 0) ^ 2 ≤ b := by rw [add_zero, Real.sq_sqrt']; exact max_le h hb

theorem pieceSets_nodup (G : Setting) : (pieceSets G).Nodup := by
  refine List.pairwise_filterMap.2 (List.nodup_range.imp_of_mem fun {a b} ha hb ne x hx y hy e => ne ?_)
  subst e
  simp only [Option.dite_none_right_eq_some, Option.some.injEq] at hx hy
  obtain ⟨_, hx⟩ := hx; obtain ⟨_, hy⟩ := hy
  have k := congrArg Subtype.val (hx.trans hy.symm)
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases l : j < G.n
  · have := congrArg ((⟨j, l⟩ : Party G) ∈ ·) k
    simpa using this
  · have p : 2 ^ G.n ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((List.mem_range.1 ha).trans_le p), Nat.testBit_lt_two_pow ((List.mem_range.1 hb).trans_le p)]
variable {ρ : Row} {S : Samplers ρ} {W : World ρ.T} {D : Draws ρ} {i : Fin ρ.T}
theorem width_le_two (i : Fin ρ.T) : (setting S W).width ≤ 2 * ρ.T := by
  have h := (pieceSets_nodup (setting S W)).length_le_card
  rw [Fintype.card_finset_len, Fintype.card_fin] at h
  have p := i.pos
  have e : ρ.T.choose (ρ.T - 1) = ρ.T := by rw [Nat.choose_symm p, Nat.choose_one_right]
  have h' : (pieceSets (setting S W)).length ≤ ρ.T := h.trans e.le
  show ρ.T + _ ≤ _
  omega
theorem work_le (i : Fin ρ.T) : work (setting S W) (stepCalls ρ) ≤ layerCalls ρ :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (width_le_two i)) 2)) _
theorem corrupt_lt (hi : i ∉ W.C) : #W.C + 1 ≤ ρ.T := by
  have := card_lt_card (s := W.C) (t := univ) ⟨subset_univ _, fun h => hi (h (mem_univ i))⟩
  simpa using this

section
variable {T c Q M R U : ℝ} (hT : 1 ≤ T) (hQ : 0 ≤ Q) (hM : 0 ≤ M) (hR : 0 ≤ R) (hS : R ≤ R ^ 2) (hU : Q + R * (M + R) + (T + 1) ^ 4 ≤ U)
include hT hQ hM hR hU
theorem run_first : R ^ 2 / 2 + (R * M + 1) + Q * T + (T ^ 2 + T + 1) ^ 2 / 2 + (Q + 1) + (Q + 1) ≤ (T + 2) * U := by
  have p : (T ^ 2 + T + 1) ^ 2 ≤ (T + 1) ^ 4 := by
    rw [show (T + 1) ^ 4 = ((T + 1) ^ 2) ^ 2 by ring]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have p' : (2 : ℝ) ^ 4 ≤ (T + 1) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have y : 0 ≤ R * (M + R) := by positivity
  have b : (T + 1) * Q ≤ (T + 1) * U := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith [sq_nonneg R]
theorem once_first : R * M + R ^ 2 / 2 + Q * T + T ^ 2 / 2 ≤ T * U := by
  have p : T ≤ (T + 1) ^ 4 := (by linarith : T ≤ (T + 1) ^ 1).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have y : 0 ≤ R * (M + R) := by positivity
  have b : T * (Q + R * (M + R) + T) ≤ T * U := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have d : 1 * (R * (M + R)) ≤ T * (R * (M + R)) := mul_le_mul_of_nonneg_right hT y
  nlinarith [sq_nonneg R, sq_nonneg T]
include hS
theorem small_le : Q + R + T ^ 2 ≤ U := by
  have p : T ^ 2 ≤ (T + 1) ^ 4 := (pow_le_pow_left₀ (by linarith) (by linarith) 2).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  nlinarith [mul_nonneg hR hM]
theorem run_second (hc : c + 1 ≤ T) :
    (c + 1) * (((T + 1) * Q) ^ 2 / 2) + 2 * (Q * R + R ^ 2 / 2) + 2 * (Q * T ^ 2 + (T ^ 2) ^ 2 / 2) ≤ (T + 1) ^ 3 * U ^ 2 := by
  have s := small_le hT hQ hM hR hS hU
  have a : (Q + R + T ^ 2) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by positivity) s 2
  have b : Q ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hQ (by nlinarith [sq_nonneg T]) 2
  have b' : ((T + 1) * Q) ^ 2 / 2 ≤ (T + 1) ^ 2 * U ^ 2 := by
    have := mul_le_mul_of_nonneg_left b (sq_nonneg (T + 1)); nlinarith [sq_nonneg ((T + 1) * Q)]
  have d : (c + 1) * (((T + 1) * Q) ^ 2 / 2) ≤ T * ((T + 1) ^ 2 * U ^ 2) := mul_le_mul hc b' (by positivity) (by linarith)
  have e : 1 * U ^ 2 ≤ (T + 1) ^ 2 * U ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg U)
  nlinarith [mul_nonneg hR (sq_nonneg T), sq_nonneg Q]
theorem once_second : Q ^ 2 / 2 + Q * R + R ^ 2 / 2 ≤ U ^ 2 := by
  have a : (Q + R) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith [small_le hT hQ hM hR hS hU, sq_nonneg T]) 2
  nlinarith [sq_nonneg U]
end
theorem cast_le_sq (n : ℕ) : (n : ℝ) ≤ n ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide) n
theorem pairs_le {a Q : ℝ} (ha : 0 ≤ a) (h : a ≤ Q) : a * (a - 1) / 2 ≤ Q ^ 2 / 2 := by nlinarith
theorem two_257 : (2 : ℝ) ^ 257 = 2 * 2 ^ 256 := pow_succ' ..
theorem two_512 : (2 : ℝ) ^ 512 = (2 ^ 256) ^ 2 := (pow_mul 2 256 2)

theorem run_real {T c Q M R U a a' : ℝ} (hT : 1 ≤ T) (q0 : 0 ≤ Q) (r0 : 0 ≤ R) (c0 : 0 ≤ c)
    (f : R ^ 2 / 2 + (R * M + 1) + Q * T + (T ^ 2 + T + 1) ^ 2 / 2 + (Q + 1) + (Q + 1) ≤ (T + 2) * U)
    (g : (c + 1) * (((T + 1) * Q) ^ 2 / 2) + 2 * (Q * R + R ^ 2 / 2) + 2 * (Q * T ^ 2 + (T ^ 2) ^ 2 / 2) ≤ (T + 1) ^ 3 * U ^ 2) (a1 : a ≤ Q)
    (p : a' * (a' - 1) / 2 ≤ ((T + 1) * Q) ^ 2 / 2) :
    (c + 1) * (a' * (a' - 1) / 2 / 2 ^ 512) + R ^ 2 / 2 ^ 257 + (R * M + 1) / 2 ^ 256 + 2 * (a * (R / 2 ^ 512) + R ^ 2 / (2 * 2 ^ 512)) +
      (a * (T / 2 ^ 256) + (T ^ 2 + T + 1) ^ 2 / (2 * 2 ^ 256)) + 2 * (a * (T ^ 2 / 2 ^ 512) + (T ^ 2) ^ 2 / (2 * 2 ^ 512)) +
      (a * (1 / 2 ^ 256) + 1 ^ 2 / (2 * 2 ^ 256)) + (a * (1 / 2 ^ 384) + 1 ^ 2 / (2 * 2 ^ 384)) ≤
      (T + 2) * (U / 2 ^ 256) + (T + 1) ^ 3 * (U / 2 ^ 256) ^ 2 := by
  have e : (1 : ℝ) / 2 ^ 384 ≤ 1 / 2 ^ 256 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have e0 : (0 : ℝ) ≤ 1 / 2 ^ 384 := by positivity
  have e1 : (1 : ℝ) ^ 2 / (2 * 2 ^ 384) = 1 / 2 ^ 384 / 2 := by rw [one_pow, div_div, mul_comm]
  rw [two_257, two_512, e1]
  generalize (1 : ℝ) / 2 ^ 384 = d at e e0
  have b0 : (0 : ℝ) < 2 ^ 256 := by positivity
  generalize (2 : ℝ) ^ 256 = B at e b0
  obtain ⟨b, b1, rfl⟩ : ∃ b, 0 < b ∧ B = b⁻¹ := ⟨B⁻¹, inv_pos.2 b0, (inv_inv B).symm⟩
  simp only [← div_div, inv_pow, div_inv_eq_mul, one_mul, mul_pow] at e ⊢
  have t1 := mul_le_mul_of_nonneg_right f b1.le
  have t2 := mul_le_mul_of_nonneg_right g (sq_nonneg b)
  have t3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ c + 1)) (sq_nonneg b)
  have t4 := mul_le_mul_of_nonneg_right a1 (by positivity : 0 ≤ R * b ^ 2)
  have t5 := mul_le_mul_of_nonneg_right a1 (by positivity : 0 ≤ T * b)
  have t6 := mul_le_mul_of_nonneg_right a1 (by positivity : 0 ≤ T ^ 2 * b ^ 2)
  have t7 := mul_le_mul_of_nonneg_right a1 b1.le
  have t8 := (mul_le_mul_of_nonneg_right a1 e0).trans (mul_le_mul_of_nonneg_left e q0)
  linarith
theorem once_real {T Q M R U a a' : ℝ} (hT : 1 ≤ T) (r0 : 0 ≤ R) (f : R * M + R ^ 2 / 2 + Q * T + T ^ 2 / 2 ≤ T * U)
    (g : Q ^ 2 / 2 + Q * R + R ^ 2 / 2 ≤ U ^ 2) (a1 : a ≤ Q) (a2 : a' ≤ Q) (p : a' * (a' - 1) / 2 ≤ Q ^ 2 / 2) :
    a' * (a' - 1) / 2 * (1 / 2 ^ 512) + (R * M / 2 ^ 256 + R ^ 2 / 2 ^ 257 + a * (R / 2 ^ 512) + R ^ 2 / (2 * 2 ^ 512)) +
      (a' * (T / 2 ^ 256) + T ^ 2 / (2 * 2 ^ 256)) ≤ T * (U / 2 ^ 256) + (U / 2 ^ 256) ^ 2 := by
  rw [two_257, two_512]
  have b0 : (0 : ℝ) < 2 ^ 256 := by positivity
  generalize (2 : ℝ) ^ 256 = B at b0
  obtain ⟨b, b1, rfl⟩ : ∃ b, 0 < b ∧ B = b⁻¹ := ⟨B⁻¹, inv_pos.2 b0, (inv_inv B).symm⟩
  simp only [← div_div, inv_pow, div_inv_eq_mul, one_mul, mul_pow]
  have t1 := mul_le_mul_of_nonneg_right f b1.le
  have t2 := mul_le_mul_of_nonneg_right g (sq_nonneg b)
  have t3 := mul_le_mul_of_nonneg_right p (sq_nonneg b)
  have t4 := mul_le_mul_of_nonneg_right a1 (by positivity : 0 ≤ R * b ^ 2)
  have t5 := mul_le_mul_of_nonneg_right a2 (by positivity : 0 ≤ T * b)
  linarith

variable {G : Setting} {T : Signer G} (Z : Solvers) (c : Win T) (C' : PieceSet G) (ld : Party G) (A : Attacker T)
/-- One run, where U bounds the calls and the small counts. -/
theorem run_le {q M n r : ℕ} {x U : ℝ} (hx : 0 ≤ x) (hc : #G.W.C + 1 ≤ G.n)
    (hU : (q + (n + M) : ℝ) + G.W.qRun * (M + G.W.qRun) + (G.n + 1) ^ 4 ≤ U) :
    Z.run T c C' ld A ((Gains.counted q).under id M) M n r x ≤ (G.n + 2) * (U / 2 ^ 256) + (G.n + 1) ^ 3 * (U / 2 ^ 256) ^ 2 +
      (∑ j ∈ range (G.n ^ 2), ∑ i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((Z.toKem T c C' ld).run ((upper C' ld T r).run A)))) +
      (∑ i, prf G.W.prf ((toKey G.W.prf i).run ((Z.toPrf T c C' ld).run ((upper C' ld T r).run A)) ())) + x := by
  have k1 : 0 ≤ ∑ j ∈ range (G.n ^ 2), ∑ i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((Z.toKem T c C' ld).run ((upper C' ld T r).run A))) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have k2 : 0 ≤ ∑ i, prf G.W.prf ((toKey G.W.prf i).run ((Z.toPrf T c C' ld).run ((upper C' ld T r).run A)) ()) :=
    sum_nonneg fun _ _ => abs_nonneg _
  have hT : (1 : ℝ) ≤ G.n := by exact_mod_cast (by omega : 1 ≤ G.n)
  have hc' : (#G.W.C : ℝ) + 1 ≤ G.n := by exact_mod_cast hc
  have hw : (width G : ℝ) ≤ G.n + 1 := by exact_mod_cast (by unfold width; omega : width G ≤ G.n + 1)
  set Q : ℝ := q + (n + M) with hQ
  have q0 : 0 ≤ Q := by positivity
  have u0 : 0 ≤ U := le_trans (by positivity) hU
  have s0 : (0 : ℝ) ≤ q + M := by positivity
  have a1 : (q : ℝ) + (n + M) ≤ Q := le_rfl
  have a2 : (width G : ℝ) * q + (n + width G * M) ≤ (G.n + 1) * Q := by
    nlinarith [mul_le_mul_of_nonneg_right hw s0, mul_nonneg (Nat.cast_nonneg (α := ℝ) G.n) (Nat.cast_nonneg (α := ℝ) n)]
  have f := run_first hT q0 (Nat.cast_nonneg M) (Nat.cast_nonneg G.W.qRun) hU
  have g := run_second hT q0 (Nat.cast_nonneg M) (Nat.cast_nonneg G.W.qRun) (cast_le_sq _) hU hc'
  have p := pairs_le (by positivity) a2
  have z : ((hops G).map fun y => ((Gains.counted q).under id M).hideX 1 n (y.1 / 2 ^ y.2.2)).sum = 0 :=
    List.sum_eq_zero fun y hy => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy; rfl
  have w := run_real (c := #G.W.C) (M := M) (R := G.W.qRun) hT q0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) f g a1 p
  unfold Solvers.run
  dsimp only
  rw [z]
  generalize ∑ j ∈ range (G.n ^ 2), ∑ i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((Z.toKem T c C' ld).run ((upper C' ld T r).run A))) = y₁ at k1 ⊢
  generalize ∑ i, prf G.W.prf ((toKey G.W.prf i).run ((Z.toPrf T c C' ld).run ((upper C' ld T r).run A)) ()) = y₂ at k2 ⊢
  refine root_le ?_ (by positivity)
  simp only [hops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Gains.under, Gains.counted, id, Nat.cast_add, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, one_mul]
  linarith
/-- All terms. -/
theorem all_le {q N w : ℕ} {x : ℕ → ℝ} {U : ℝ} (hx : ∀ r, 0 ≤ x r) (hc : #G.W.C + 1 ≤ G.n)
    (hU : (q + (calls G w (calls G w N) + calls G w N) : ℝ) + G.W.qRun * (calls G w N + G.W.qRun) + (G.n + 1) ^ 4 ≤ U) :
    Z.terms T c C' ld w A (Gains.counted q) N x ≤ G.n * (U / 2 ^ 256) + (U / 2 ^ 256) ^ 2 +
      (∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Z.toEuf T).run A))) + ∑ r ∈ range G.W.qG,
      ((G.n + 2) * (U / 2 ^ 256) + (G.n + 1) ^ 3 * (U / 2 ^ 256) ^ 2 +
      (∑ j ∈ range (G.n ^ 2), ∑ i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((Z.toKem T c C' ld).run ((upper C' ld T r).run A)))) +
      (∑ i, prf G.W.prf ((toKey G.W.prf i).run ((Z.toPrf T c C' ld).run ((upper C' ld T r).run A)) ())) + x r) := by
  have s := sum_le_sum (s := range G.W.qG) fun r _ => run_le Z c C' ld A (r := r) (hx r) hc hU
  have s0 : 0 ≤ ∑ r ∈ range G.W.qG, Z.run T c C' ld A ((Gains.counted q).under id (calls G w N)) (calls G w N) (calls G w (calls G w N)) r (x r) :=
    sum_nonneg fun _ _ => sq_nonneg _
  have k : 0 ≤ ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Z.toEuf T).run A)) := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  unfold Solvers.terms
  dsimp only
  generalize calls G w (calls G w N) = n at *
  generalize calls G w N = M at *
  generalize ∑ r ∈ range G.W.qG, Z.run T c C' ld A ((Gains.counted q).under id M) M n r (x r) = y₁ at s s0 ⊢
  generalize ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Z.toEuf T).run A)) = y₂ at k ⊢
  generalize Finset.sum (M := ℝ) (range G.W.qG) _ = y₃ at s ⊢
  have hT : (1 : ℝ) ≤ G.n := by exact_mod_cast (by omega : 1 ≤ G.n)
  set Q : ℝ := q + (n + M) with hQ
  have q0 : 0 ≤ Q := by positivity
  have u0 : 0 ≤ U := le_trans (by positivity) hU
  have m0 : (0 : ℝ) ≤ q + M := by positivity
  have a1 : (q : ℝ) + (n + M) ≤ Q := le_rfl
  have a2 : (q : ℝ) + M ≤ Q := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have w := once_real (M := M) (R := G.W.qRun) hT (Nat.cast_nonneg _) (once_first hT q0 (Nat.cast_nonneg M) (Nat.cast_nonneg _) hU)
    (once_second hT q0 (Nat.cast_nonneg M) (Nat.cast_nonneg _) (cast_le_sq _) hU) a1 a2 (pairs_le m0 a2)
  simp only [Gains.under, Gains.counted, id, Nat.cast_add, Nat.cast_mul, Nat.cast_one, one_mul]
  refine root_le ?_ (by have := s0.trans s; positivity)
  rw [add_zero, Real.sq_sqrt (by positivity)]
  linarith
theorem terms_le {w} {A : Attacker (signer S W D)} {q N : ℕ} (hi : i ∉ W.C) (x : ℕ → ℝ) (hx : ∀ r, 0 ≤ x r) :
    Hops.solvers.terms (signer S W D) (winAt S W D w i) (rest S W i) i (stepCalls ρ) A (Gains.counted q) N x ≤ total w i A q N x := by
  have m : calls (setting S W) (stepCalls ρ) N ≤ layerCalls ρ * (N + 2) := Nat.mul_le_mul_right _ (work_le i)
  have n : calls (setting S W) (stepCalls ρ) (calls (setting S W) (stepCalls ρ) N) ≤ layerCalls ρ * (layerCalls ρ * (N + 2) + 2) :=
    Nat.mul_le_mul (work_le i) (by omega)
  refine all_le solvers (winAt S W D w i) (rest S W i) i A (q := q) (N := N) (w := stepCalls ρ) hx (corrupt_lt hi) (U := ((q + layerCalls ρ * (layerCalls ρ * (N + 2) + 2) + layerCalls ρ * (N + 2) +
    W.qRun * (layerCalls ρ * (N + 2) + W.qRun) + (ρ.T + 1) ^ 4 : ℕ) : ℝ)) ?_
  have := Nat.mul_le_mul_left W.qRun (Nat.add_le_add_right m W.qRun)
  exact_mod_cast (by omega : q + (calls (setting S W) (stepCalls ρ) (calls (setting S W) (stepCalls ρ) N) + calls (setting S W) (stepCalls ρ) N) +
    W.qRun * (calls (setting S W) (stepCalls ρ) N + W.qRun) + (ρ.T + 1) ^ 4 ≤ _)
end RimeCapped.Keygen
