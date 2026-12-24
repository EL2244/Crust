import Graupel.Witness.Strong.Release.FigureSpec
/-! # Graupel: the figures and the code -/
set_option exponentiation.threshold 500
noncomputable section
namespace Graupel.Control.Code
open Classical Finset Function Common Common.Threshold Graupel.Proof.Two
open Graupel.Proof.Solver (oracles)
theorem strong_term (M : ℕ) : (1 : ℝ) / 2 ^ 129 ≤ calls (2 ^ 128 + 7) M ^ 2 / 2 ^ 387 := by
  have h : (2 : ℝ) ^ 129 ≤ calls (2 ^ 128 + 7) M := by
    unfold calls; push_cast
    have : (0 : ℝ) ≤ 2 ^ 21 * (M : ℝ) := by positivity
    linarith
  have h2 : ((2 : ℝ) ^ 129) ^ 2 ≤ calls (2 ^ 128 + 7) M ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  calc (1 : ℝ) / 2 ^ 129 = ((2 : ℝ) ^ 129) ^ 2 / 2 ^ 387 := by norm_num
    _ ≤ _ := by gcongr
theorem strong_above (M : ℕ) (hM : M ≤ 2 ^ 64) (ε : ℝ) (he : 0 ≤ ε) : let n := calls (2 ^ 128 + 7) M
    (2 : ℝ) ^ (-125.8 : ℝ) < n ^ 2 / 2 ^ 387 + bound n ε 0 0 (2 ^ (1.21 : ℝ) * 0) := by
  intro n
  have t : (1 : ℝ) / 2 ^ 129 ≤ n ^ 2 / 2 ^ 387 := strong_term M
  have hM' : (M : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hM
  have lo : (2 : ℝ) ^ 129 ≤ n := by
    unfold n calls; push_cast
    have : (0 : ℝ) ≤ 2 ^ 21 * (M : ℝ) := by positivity
    linarith
  have hi : n ≤ (2 : ℝ) ^ 130 := by
    unfold n calls; push_cast
    nlinarith
  have r : rejection (2 ^ (1.21 : ℝ) * 0) = 2 ^ (-136.6 : ℝ) := by
    unfold rejection; rw [mul_zero, mul_zero, Real.zero_rpow (by norm_num), mul_zero, zero_add]
  have r1 : (2 : ℝ) ^ (-136.6 : ℝ) ≤ 1 / 2 := (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (-136.6 : ℝ) ≤ -1)).trans_eq
    (by rw [Real.rpow_neg_one]; norm_num)
  have r0 : (0 : ℝ) < 2 ^ (-136.6 : ℝ) := by positivity
  set x : ℝ := 1.048 * (0 + n / 2 ^ 255 + 2 ^ (-136.6 : ℝ)) with hx
  have a : n / 2 ^ 255 ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith [show (2 : ℝ) ^ 130 ≤ 1 / 4 * 2 ^ 255 by norm_num]
  have b : (1 : ℝ) / 2 ^ 126 ≤ n / 2 ^ 255 := by rw [le_div_iff₀ (by positivity)]; linarith [show (1 : ℝ) / 2 ^ 126 * 2 ^ 255 = 2 ^ 129 by norm_num]
  have x0 : 0 < x := by have : (0 : ℝ) < 1 / 2 ^ 126 := by positivity
                        rw [hx]; nlinarith
  have x1 : x ≤ 1 := by rw [hx]; nlinarith
  have p : x ≤ x ^ (4095 / 4096 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_ge x0 x1 (by norm_num)
  have s : (2 : ℝ) ^ (-125.8 : ℝ) < 1.17 / 2 ^ 126 := by
    have e : (2 : ℝ) ^ (-125.8 : ℝ) = 2 ^ (0.2 : ℝ) / 2 ^ 126 := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub two_pos]; norm_num
    have f : (2 : ℝ) ^ (0.2 : ℝ) < 1.17 := by
      refine lt_of_pow_lt_pow_left₀ 5 (by norm_num) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
    rw [e]; gcongr
  unfold bound
  rw [r, ← hx]
  have : 1.048 * (1 / 2 ^ 126) ≤ x := by rw [hx]; nlinarith
  have u : (1.17 : ℝ) / 2 ^ 126 ≤ 1 / 2 ^ 129 + 1.048 * (1 / 2 ^ 126) := by norm_num
  calc _ < (1.17 : ℝ) / 2 ^ 126 := s
    _ ≤ _ := u
    _ ≤ n ^ 2 / 2 ^ 387 + x ^ (4095 / 4096 : ℝ) := add_le_add t (this.trans p)
    _ ≤ _ := by gcongr; linarith
theorem quantum_term (M : ℕ) (h : M ≤ 2 ^ 64) :
    let n := calls (2 ^ 64 + 7) M; (2 ^ 64 * 2 ^ 64 + n) * n / 2 ^ 379 < 1 / 2 ^ 165 := by
  intro n
  have hM : (M : ℝ) ≤ 2 ^ 64 := by exact_mod_cast h
  have n0 : 0 ≤ n := by unfold n calls; positivity
  have n1 : n ≤ 2 ^ 85 + 2 ^ 67 := by unfold n calls; push_cast; nlinarith
  have : (2 ^ 64 * 2 ^ 64 + n) * n ≤ (2 ^ 64 * 2 ^ 64 + (2 ^ 85 + 2 ^ 67)) * (2 ^ 85 + 2 ^ 67) := by gcongr
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith
theorem wider {Y : Type} {a b : ℕ} (h : Nonempty (Y ↪ Fin a)) (e : a ≤ b) : Nonempty (Y ↪ Fin b) :=
  ⟨h.some.trans (Fin.castLEEmb e)⟩
theorem one (Y : Type) [Finite Y] : Nonempty (Y ↪ Fin (Nat.card Y)) := ⟨(Finite.equivFin Y).toEmbedding⟩
theorem const {Z : Type} (Y : Type) [Finite Y] : Finitely (fun _ : Z => Y) := ⟨_, fun _ => one Y⟩
theorem two {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (a : Finitely V) (b : Finitely V') : Finitely (Two V V') := by
  obtain ⟨m, a⟩ := a; obtain ⟨n, b⟩ := b
  exact ⟨m + n, fun | .inl z => wider (a z) (by omega) | .inr z => wider (b z) (by omega)⟩
theorem listed {Z : Type} {V : Z → Type} (l : List ℕ) (f : ∀ z, Finite (V z)) (h : ∀ z, Nat.card (V z) ∈ l) : Finitely V :=
  ⟨l.sum, fun z => wider (@one _ (f z)) (List.le_sum_of_mem (h z))⟩
theorem emptyF : Finitely Nothing := ⟨0, fun z => z.elim⟩
theorem oracleF : Finitely Oracle.Ans := listed [Nat.card Out, Nat.card Mat, Nat.card rowsSk.R, Nat.card rowsOk.R, Nat.card (Digest × Digest),
    Nat.card Digest, Nat.card Seed, Nat.card Streams, Nat.card (Digest × Rounded), Nat.card Opener, Nat.card LockMatrix, Nat.card ResponseShare]
  (fun z => by cases z <;> infer_instance) fun z => by cases z <;> simp only [List.mem_cons, true_or, or_true]
theorem prfF : Finitely PrfCall.Ans := listed [Nat.card (Vec 6 Fq), Nat.card ValueShare, Nat.card LockShare, Nat.card ResponseShare, Nat.card Key,
    Nat.card Opener, Nat.card (Fin (5 * 256) → NoiseBytes), Nat.card (Fin (6 * 256) → NoiseBytes), Nat.card (Fin 1 → NoiseBytes),
    Nat.card (LockPlace → NoiseBytes)]
  (fun c => by
    rcases c with ⟨_, x⟩; cases x with
    | pad _ _ m _ => cases m <;> infer_instance
    | gate => infer_instance
    | coins _ _ u _ => cases u <;> infer_instance)
  fun c => by
    rcases c with ⟨_, x⟩; cases x with
    | pad _ _ m _ => cases m <;> simp only [List.mem_cons, true_or, or_true]
    | gate => simp only [List.mem_cons, true_or, or_true]
    | coins _ _ u _ => cases u <;> simp only [List.mem_cons, true_or, or_true]
theorem baseF : Finitely Proof.Sign.Base.Ans := listed [Nat.card Out, Nat.card Proof.Sign.Fine] (fun z => by cases z <;> infer_instance)
  fun z => by cases z <;> simp only [List.mem_cons, true_or, or_true]
theorem labelF : Finitely Proof.Sign.Label.Ans := listed [Nat.card Dig, Nat.card Seed, Nat.card Streams] (fun z => by cases z <;> infer_instance)
  fun z => by cases z <;> simp only [List.mem_cons, true_or, or_true]
theorem innerF : Finitely Proof.Sign.Inner.Ans := two baseF (const _)
theorem fixedF : Finitely (Proof.Sign.Fixed.Ans engine.toEngine) := by
  refine ⟨Nat.card Mat + Nat.card rowsSk.R + Nat.card rowsOk.R, fun z => ?_⟩
  cases z
  · exact wider (one Mat) (by omega)
  · exact wider (one rowsSk.R) (by omega)
  · exact wider (one rowsOk.R) (by omega)
open Graupel.Release.Marks.Solver
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {α : Type}
  (P : Common.Layer (Given E) (Moves F T N) α (Given E) (Moves F T N) (Forgery types)) (hP : Finitely P.V)
include hP
theorem centralF : Finitely (Release.Marks.Solver.central F T N C P).V := by
  refine two (two (two (two (two hP (two oracleF prfF)) emptyF) ?_) ?_) emptyF
  · refine ⟨Nat.card Dig + Nat.card (Dig × Rounded), ?_⟩
    rintro (z | z)
    · exact wider (one Dig) (by omega)
    · exact wider (one (Dig × Rounded)) (by omega)
  · exact const (RQ × (Fin 40 → ZQ))
theorem rows : Finitely (Release.Marks.Solver.keyed F T N C P).V ∧ Finitely (Release.Marks.Solver.collision F T N C P).V ∧ Finitely (Release.Marks.Solver.opening F T N C P).V ∧
    Finitely (Release.Marks.Solver.circular F T N C P).V ∧ Finitely (Release.Marks.Solver.generator F T N C P).V ∧ Finitely (Release.Marks.Solver.forger F T N C P).V :=
  have c := centralF F T N C P hP
  ⟨two hP oracleF, two hP (two oracleF prfF), two c (two (two innerF labelF) fixedF), two c (two (two innerF labelF) fixedF),
    two (two c fixedF) (two innerF labelF), two (two (two c fixedF) labelF) innerF⟩
theorem lockRow (m) : Finitely (Release.Marks.Solver.lock F T N C P m).V :=
  two (two (two (two (centralF F T N C P hP) fixedF) labelF) emptyF) (two baseF (const LockMatrix))
omit hP
theorem firsts (n) : Finitely (OneMore.packing F T N n).V ∧ Finitely (Release.Marks.Solver.alone F T N).V := ⟨emptyF, two emptyF emptyF⟩
theorem coded {Q Z : Type} {R : Q → Type} {V : Z → Type} (o : Q → Bool) (a : ∃ M, ∀ x, o x → Nonempty (R x ↪ Fin M)) (b : Finitely V) :
    ∃ (G : Type) (_ : Fintype G) (_ : AddCommGroup G) (enc : (x : Q ⊕ Z) → Two R V x → G), ∀ x, oracles o x → Injective (enc x) := by
  obtain ⟨m, a⟩ := a; obtain ⟨n, b⟩ := b
  refine ⟨Fin (m + n + 1), inferInstance, inferInstance, fun
    | .inl x => fun r => if h : o x then (wider (a x h) (by omega)).some r else 0
    | .inr z => (wider (b z) (by omega : n ≤ m + n + 1)).some, ?_⟩
  rintro (x | z) h
  · have h' : o x := h
    simp only [h', dite_true]
    exact (wider (a x h') (by omega : m ≤ m + n + 1)).some.injective
  · exact (wider (b z) (by omega : n ≤ m + n + 1)).some.injective
end Graupel.Control.Code
namespace Graupel.Control
theorem collisionTerm : CollisionTerm :=
  ⟨fun M m ε e => ⟨Code.strong_term M, Code.strong_above M m ε e⟩, by simp only [calls]; norm_num, Code.quantum_term,
    by simp only [calls]; norm_num⟩
theorem coded : Coded := by
  have all (E) (F : Primitives E) (T N C α P) (h : Finitely (Common.Layer.V P)) : FinitelyBelow F T N C (α := α) P :=
    let ⟨a, b, c, d, e, f⟩ := Code.rows F T N C P h; ⟨a, b, c, d, e, Code.lockRow F T N C P h, f⟩
  exact ⟨fun E F T N C => ⟨fun n => all E F T N C _ _ (Code.firsts F T N n).1, all E F T N C _ _ (Code.firsts F T N 0).2,
    fun _ => ⟨all E F T N C _ _ (Code.two Code.emptyF Code.emptyF), Code.two Code.emptyF Code.oracleF⟩⟩, Code.const _,
    fun _ _ _ _ => Code.coded⟩
end Graupel.Control
