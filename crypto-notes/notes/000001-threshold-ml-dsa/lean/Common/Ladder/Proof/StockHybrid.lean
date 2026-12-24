import Common.Ladder.Proof.StockTable
import Common.Ladder.Proof.StockLaw
/-! # From the real signer to the simulator, one attempt at a time -/
noncomputable section
namespace Common.Ladder.Sim
open Classical Finset Function
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}

/-- The largest mass of a value of `w₁` under a regular matrix. -/
@[irreducible] def tiny : ℝ≥0∞ := (2 ^ 6142)⁻¹
/-- The signature that a response gives. -/
def sigOf (A : Mat) (t : Vec 6 Fq) (o o' : Out) (z : Vec 5 Fq) : Sig :=
  ⟨take 48 o, z, makeHint (-scale (sampleInBall o') (modq (low t)))
    (A.app z - scale (sampleInBall o') t + scale (sampleInBall o') (modq (low t)))⟩
/-- The simulator's tests. -/
def Passes (A : Mat) (t : Vec 6 Fq) (o' : Out) (z : Vec 5 Fq) : Prop :=
  Accepted z (A.app z - scale (sampleInBall o') t) (scale (sampleInBall o') (modq (low t)))
/-- The point that the simulator writes. -/
def point (A : Mat) (t : Vec 6 Fq) (mu : Bytes) (o' : Out) (z : Vec 5 Fq) : Bytes :=
  mu ++ w1Encode (highBits (A.app z - scale (sampleInBall o') t))
theorem simAttempts_succ (A : Mat) (t : Vec 6 Fq) (mu : Bytes) (T : Written) (L : ℕ) : simAttempts ν A t mu T (L + 1) =
    sample (unif Out) >>= fun o => overlay ν T (take 48 o) >>= fun o' => sample nonce >>= fun z =>
      if Passes A t o' z then pure (some (sigOf A t o o' z), (point A t mu o' z, o, sigOf A t o o' z) :: T)
      else simAttempts ν A t mu T L := rfl
/-- The value of `ψ` after `L` simulated attempts. -/
def sim (A : Mat) (t : Vec 6 Fq) (mu : Bytes) (L : ℕ) (ψ : Option Sig → Written → Tab ν → ℝ≥0∞) (T : Written) (G : Tab ν) : ℝ≥0∞ :=
  run ν (simAttempts ν A t mu T L) G fun r G' => ψ r.1 r.2 G'
variable {A : Mat} {t : Vec 6 Fq} {s : Pair} {mu : Bytes} {L n : ℕ} {ψ : Option Sig → Written → Tab ν → ℝ≥0∞}
theorem sim_zero : sim A t mu 0 ψ = ψ none := funext fun _ => funext fun _ => run_pure _
theorem sim_succ : sim A t mu (L + 1) ψ = fun T G => mean (unif Out) fun o => run ν (overlay ν T (take 48 o)) G fun o' G' =>
    mean nonce fun z => if Passes A t o' z then ψ (some (sigOf A t o o' z)) ((point A t mu o' z, o, sigOf A t o o' z) :: T) G'
      else sim A t mu L ψ T G' := by
  funext T G
  simp only [sim, simAttempts_succ, run_bind, run_sample]
  congr! 7 with o o' G' z
  split_ifs
  · exact run_pure _
  · rfl
theorem smooth_sim (h : ∀ σ, Smooth n (ψ σ)) : Smooth (n + L) (sim A t mu L ψ) := by
  induction L with
  | zero => rw [sim_zero]; exact h none
  | succ L ih =>
    rw [sim_succ]
    refine Smooth.avg _ fun o => Smooth.read (fun o' => Smooth.avg _ fun z => ?_) _
    split_ifs
    · exact ((h _).write _ _).mono (Nat.le_add_right n L)
    · exact ih
theorem run_attempt {G : Tab ν} {φ : Option Sig → Tab ν → ℝ≥0∞} :
    run ν (Stock.attempt (World.romWith ν).hash 55 A s mu) G φ = mean nonce fun y =>
      run ν ((World.romWith ν).hash (mu ++ w1Encode (highBits (A.app y)))) G fun o G₁ =>
        run ν ((World.romWith ν).hash (take 48 o)) G₁ fun o' G₂ =>
          φ (if Passes A (image A s) o' (y + scale (sampleInBall o') (modq s.1)) then
            some (sigOf A (image A s) o o' (y + scale (sampleInBall o') (modq s.1))) else none) G₂ := by
  simp only [Stock.attempt, challengeOf_eq, bind_assoc, pure_bind, run_bind, run_sample, run_pure, nonce, mean_map',
    Passes, sigOf, rest_eq, Accepted]
theorem run_firstSome {p : (World.romWith ν).Prog (Option α)} {G : Tab ν} {φ : Option α → Tab ν → ℝ≥0∞} :
    run ν (firstSome p (L + 1)) G φ = run ν p G fun r G' => r.elim (run ν (firstSome p L) G' φ) fun a => φ (some a) G' := by
  rw [firstSome, run_bind]
  congr! 3 with r G'
  cases r
  · rfl
  · exact run_pure _
theorem run_hash_put {G : Tab ν} {x y : Bytes} (e : y ≠ x) (o : Out) (φ : Out → Tab ν → ℝ≥0∞) :
    run ν ((World.romWith ν).hash y) (put G x o) φ = run ν ((World.romWith ν).hash y) G fun o' G' => φ o' (put G' x o) := by
  rw [run_hash, run_hash, cell_put, update_of_ne e]
  simp only [put_comm G e.symm]
theorem point_mass (hA : Regularity.fine A ≤ 1) (x : Bytes) :
    mean nonce (fun y => ind (mu ++ w1Encode (highBits (A.app y)) = x)) ≤ tiny := by
  by_cases c : ∃ w, mu ++ w1Encode w = x
  · obtain ⟨w, rfl⟩ := c
    unfold tiny
    exact (mean_mono _ fun y _ => ind_mono fun e => w1Encode_injective (List.append_cancel_left e)).trans (w1_mass hA w)
  · exact (mean_le _ fun y _ => (ind_neg fun e => c ⟨_, e⟩).le).trans zero_le
theorem calls_hash (x : Bytes) : ((World.romWith ν).hash x).Calls Sum.isLeft 1 := ⟨le_rfl, fun _ => trivial⟩
/-- The point of an attempt is new, but for a small probability. -/
theorem fresh_point (hA : Regularity.fine A ≤ 1) {h : ℕ} {G : Tab ν} (hG : Small h G) (Φ : Vec 5 Fq → Out → Tab ν → ℝ≥0∞)
    (hΦ : ∀ y o G, Φ y o G ≤ 1) :
    mean nonce (fun y => run ν ((World.romWith ν).hash (mu ++ w1Encode (highBits (A.app y)))) G (Φ y)) ≤
      mean nonce (fun y => mean (unif Out) fun o => Φ y o (put G (mu ++ w1Encode (highBits (A.app y))) o)) + h * tiny := by
  refine (mean_le_add_bad _ (B := fun y => cell G (mu ++ w1Encode (highBits (A.app y))) ≠ none)
    (fun y => run_le _ (hΦ y)) fun y _ e => by rw [run_hash, not_not.1 e]; rfl).trans (add_le_add_right ?_ _)
  have := mean_ind_mem_le (nonce.map fun y => mu ++ w1Encode (highBits (A.app y))) (ε := tiny)
    (fun x => by rw [← mean_ind_eq, mean_map]; exact point_mass hA x) _ _ hG
  rwa [mean_map] at this
theorem ite_eq (p : Prop) (a b : ℝ≥0∞) : (if p then a else b) = ind p * a + ind (¬ p) * b := by
  by_cases h : p <;> simp [ind, h]
/-- With the hash values fixed, the nonce may be drawn last, and then the response in its place. -/
theorem swap_nonce (hA : Regularity.fine A ≤ 1) (hs : size s.1 ≤ 4 ∧ size s.2 ≤ 4) (h : ∀ σ, Smooth n (ψ σ))
    {χ : Written → Tab ν → ℝ≥0∞} {m : ℕ} (hχ : Smooth m χ) (o o' : Out) (G : Tab ν) :
    mean nonce (fun y => if Passes A (image A s) o' (y + scale (sampleInBall o') (modq s.1)) then
        ψ (some (sigOf A (image A s) o o' (y + scale (sampleInBall o') (modq s.1)))) []
          (put G (mu ++ w1Encode (highBits (A.app y))) o)
      else χ [] (put G (mu ++ w1Encode (highBits (A.app y))) o)) ≤
    mean nonce (fun z => if Passes A (image A s) o' z then ψ (some (sigOf A (image A s) o o' z))
      [(point A (image A s) mu o' z, o, sigOf A (image A s) o o' z)] G else χ [] G) + m * tiny := by
  have law (g) := accepted_law A hs o' (scale (sampleInBall o') (modq (low (image A s)))) g
  simp only [← rest_eq] at law
  simp only [ite_eq, mean_add]
  rw [add_assoc]
  refine add_le_add ?_ ?_
  · refine (law fun z w => ψ (some (sigOf A (image A s) o o' z)) [] (put G (mu ++ w1Encode w) o)).le.trans
      (mean_mono _ fun z _ => ?_)
    exact mul_le_mul_right ((h _).into G _ (o, sigOf A (image A s) o o' z)) _
  · refine (hχ.rare G nonce _ (point_mass hA) _ (fun _ => ind_le_one _) o).trans (add_le_add_left (le_of_eq ?_) _)
    rw [mean_mul_const, mean_mul_const]
    refine congrArg (· * χ [] G) ?_
    have e := law fun _ _ => 1
    simp only [mul_one] at e
    refine (ENNReal.add_right_inj (mean_ind_ne_top nonce (Passes A (image A s) o'))).1 ?_
    rw [mean_ind_add_not]
    exact (congrArg (· + _) e.symm).trans (mean_ind_add_not _ _)
theorem sum_le (x e : ℝ≥0∞) {a b N L : ℕ} (ha : a ≤ N) (hb : b ≤ N) :
    x + a * e + b * e + L * (2 * N * e) ≤ x + (L + 1 : ℕ) * (2 * N * e) := by
  have : (a : ℝ≥0∞) * e + b * e ≤ 2 * N * e := by
    rw [← add_mul, two_mul]; gcongr
  calc _ = x + ((a * e + b * e) + L * (2 * N * e)) := by ring
    _ ≤ x + (2 * N * e + L * (2 * N * e)) := by gcongr
    _ = _ := by push_cast; ring
/-- The signer's loop beside the simulator's. -/
theorem attempts_le (hA : Regularity.fine A ≤ 1) (hs : size s.1 ≤ 4 ∧ size s.2 ≤ 4) (hmu : mu.length = 64)
    (hψ : ∀ σ, Smooth n (ψ σ)) {N h : ℕ} {G : Tab ν} (hG : Small h G) (h1 : h + 2 * L ≤ N) (h2 : n + L ≤ N) :
    run ν (firstSome (Stock.attempt (World.romWith ν).hash 55 A s mu) L) G (fun σ G' => ψ σ [] G') ≤
      sim A (image A s) mu L ψ [] G + L * (2 * N * tiny) := by
  induction L generalizing h G with
  | zero => rw [sim_zero]; exact (run_pure _).le.trans le_self_add
  | succ L ih =>
    have hχ := smooth_sim (A := A) (t := image A s) (mu := mu) (L := L) hψ
    let F (y : Vec 5 Fq) (o o' : Out) (G₂ : Tab ν) : ℝ≥0∞ :=
      if Passes A (image A s) o' (y + scale (sampleInBall o') (modq s.1)) then
        ψ (some (sigOf A (image A s) o o' (y + scale (sampleInBall o') (modq s.1)))) [] G₂ else sim A (image A s) mu L ψ [] G₂
    have hF y o o' G₂ : F y o o' G₂ ≤ 1 := by
      simp only [F]; split_ifs
      · exact (hψ _).1 _ _
      · exact hχ.1 _ _
    calc _ ≤ mean nonce fun y => run ν ((World.romWith ν).hash (mu ++ w1Encode (highBits (A.app y)))) G fun o G₁ =>
            run ν ((World.romWith ν).hash (take 48 o)) G₁ fun o' G₂ => F y o o' G₂ + L * (2 * N * tiny) := by
          rw [run_firstSome, run_attempt]
          refine mean_mono _ fun y _ => run_mono _ fun r hr => run_mono _ fun r' hr' => ?_
          simp only [F]; split_ifs
          · exact le_self_add
          · exact ih ((hG.run (calls_hash _) hr).run (calls_hash _) hr') (by omega) (by omega)
      _ = mean nonce (fun y => run ν ((World.romWith ν).hash (mu ++ w1Encode (highBits (A.app y)))) G fun o G₁ =>
            run ν ((World.romWith ν).hash (take 48 o)) G₁ (F y o)) + L * (2 * N * tiny) := by
          simp only [run_add_const, mean_add_const]
      _ ≤ mean nonce (fun y => mean (unif Out) fun o => run ν ((World.romWith ν).hash (take 48 o))
            (put G (mu ++ w1Encode (highBits (A.app y))) o) (F y o)) + h * tiny + L * (2 * N * tiny) :=
          add_le_add_left (fresh_point hA hG _ fun y o _ => run_le _ (hF y o)) _
      _ = mean (unif Out) (fun o => run ν ((World.romWith ν).hash (take 48 o)) G fun o' G₂ => mean nonce fun y =>
            F y o o' (put G₂ (mu ++ w1Encode (highBits (A.app y))) o)) + h * tiny + L * (2 * N * tiny) := by
          rw [mean_comm]
          refine congrArg (· + h * tiny + L * (2 * N * tiny)) <| mean_congr _ fun o _ => Eq.trans (mean_congr _ fun y _ => run_hash_put (fun e => ?_) _ _) (mean_comm _ _ _)
          have := congrArg List.length e
          rw [take_length _ (by omega), List.length_append, w1Encode_length] at this; omega
      _ ≤ sim A (image A s) mu (L + 1) ψ [] G + (n + L : ℕ) * tiny + h * tiny + L * (2 * N * tiny) := by
          refine add_le_add_left (add_le_add_left ?_ _) _
          rw [sim_succ, ← mean_add_const]
          refine mean_mono _ fun o _ => ?_
          rw [← run_add_const]
          exact run_mono _ fun r _ => swap_nonce hA hs hψ hχ o r.1 r.2
      _ ≤ _ := by
          exact sum_le _ _ (by omega) (by omega)

/-! ## The whole run of the forger -/
/-- The forger's calls. -/
abbrev Ask (Z : Type) := (Bytes ⊕ Z) ⊕ Bytes
abbrev Reply (V : Z → Type) : Ask Z → Type := Two (Two (fun _ => Out) V) fun _ => Option Sig
abbrev Log := List (Bytes × Option Sig)
/-- The log of the signing oracle after a call. -/
def note : (x : Ask Z) → Reply V x → Log → Log
  | .inl _, _, l => l
  | .inr m, s, l => (m, s) :: l
/-- The value of `φ` after a run under the simulator, beside which the log is kept. -/
def val (L : ℕ) (k : (Rho × Mat) × Vec 6 Fq) (φ : α → Log → Written → Tab ν → ℝ≥0∞) :
    Prog (Ask Z) (Reply V) α → Log → Written → Tab ν → ℝ≥0∞
  | .ret a, l, T, G => φ a l T G
  | .draw p f, l, T, G => mean p fun b => val L k φ (f b) l T G
  | .ask x f, l, T, G => run ν (simHost ν L k x T) G fun r G' => val L k φ (f r.1) (note x r.1 l) r.2 G'
variable {k : (Rho × Mat) × Vec 6 Fq} {φ : α → Log → Written → Tab ν → ℝ≥0∞}
theorem val_hash (y : Bytes) (f l) : val L k φ (.ask (.inl (.inl y)) f) l = fun T G =>
    run ν (overlay ν T y) G fun o G' => val L k φ (f o) l T G' := by
  funext T G; exact run_map _ _
theorem val_side (z : Z) (f l) : val L k φ (.ask (.inl (.inr z)) f) l = fun T G =>
    run ν (callSide ν z) G fun v G' => val L k φ (f v) l T G' := by
  funext T G; exact run_map _ _
theorem val_sign (m : Bytes) (f l) : val L k φ (.ask (.inr m) f) l = fun T G =>
    run ν (digest (overlay ν T) (.of k.1 k.2) m) G fun mu G' =>
      sim k.1.2 k.2 mu L (fun σ => val L k φ (f σ) ((m, σ) :: l)) T G' := by
  funext T G; exact run_bind _ _
/-- Without a reading of the log, it is the run under the simulator. -/
theorem val_eq {φ : α → Written → Tab ν → ℝ≥0∞} (p : Prog (Ask Z) (Reply V) α) (l T G) :
    val L k (fun a _ => φ a) p l T G = run ν (p.serve (simHost ν L k) T) G fun r G' => φ r.1 r.2 G' := by
  induction p generalizing l T G with
  | ret a => exact (run_pure (φ := fun r G' => φ r.1 r.2 G') (a, T)).symm
  | draw p f ih => simp only [val, ih]; exact (mean_lawWith_sample_seq _ _ p _ G).symm
  | ask x f ih => simp only [val, ih]; exact (run_bind _ _).symm
theorem smooth_val {m qh qs : ℕ} (h : ∀ a l, Smooth m (φ a l)) {p : Prog (Ask Z) (Reply V) α}
    (h1 : p.Calls (· matches .inl (.inl _)) qh) (h2 : p.Calls Sum.isRight qs) (l : Log) :
    Smooth (m + qh + (L + 2) * qs) (val L k φ p l) := by
  induction p generalizing qh qs l with
  | ret a => exact (h a l).mono (by omega)
  | draw p f ih => exact Smooth.avg p fun b => ih b (h1 b) (h2 b) l
  | ask x f ih =>
    obtain (y | z) | msg := x
    · obtain ⟨qh, rfl⟩ : ∃ j, qh = j + 1 := ⟨qh - 1, by have : 1 ≤ qh := h1.1; omega⟩
      rw [val_hash]
      exact (Smooth.read (fun o => ih o (qh := qh) (qs := qs) (h1.2 o) (h2.2 o) l) y).mono (by omega)
    · rw [val_side]; exact Smooth.readSide fun v => ih v (qh := qh) (qs := qs) (h1.2 v) (h2.2 v) l
    · obtain ⟨qs, rfl⟩ : ∃ j, qs = j + 1 := ⟨qs - 1, by have : 1 ≤ qs := h2.1; omega⟩
      rw [val_sign]
      exact (Smooth.digest (fun mu => smooth_sim fun σ => ih σ (qh := qh) (qs := qs) (h1.2 σ) (h2.2 σ) _) _ _).mono
        (by rw [Nat.mul_succ]; omega)
/-- The real signing oracle beside the simulator. -/
theorem hybrid {a : Rho × Mat} (χ : PMF Pair) (hA : Regularity.fine a.2 ≤ 1) (hs : size s.1 ≤ 4 ∧ size s.2 ≤ 4) {m qh qs N h : ℕ}
    (hφ : ∀ b l, Smooth m (φ b l)) {p : Prog (Ask Z) (Reply V) α} (h1 : p.Calls (· matches .inl (.inl _)) qh)
    (h2 : p.Calls Sum.isRight qs) (l : Log) {G : Tab ν} (hG : Small h G) (hN : h + qh + (2 * L + 2) * qs + m ≤ N) :
    run ν (p.serve (((World.romWith ν).mldsa true χ L 55).oracle (a, s)) l) G (fun r G' => φ r.1 r.2 [] G') ≤
      val L (a, image a.2 s) φ p l [] G + qs * (L * (2 * N * tiny)) := by
  induction p generalizing qh qs h l G with
  | ret b => exact (run_pure (b, l)).le.trans le_self_add
  | draw p f ih =>
    refine (mean_lawWith_sample_seq _ _ p _ G).le.trans ((mean_mono _ fun b _ => ih b (h1 b) (h2 b) l hG hN).trans ?_)
    exact (mean_add_const _ _ _).le
  | ask x f ih =>
    refine (run_bind _ _).le.trans ?_
    obtain (y | z) | msg := x
    · obtain ⟨qh, rfl⟩ : ∃ j, qh = j + 1 := ⟨qh - 1, by have : 1 ≤ qh := h1.1; omega⟩
      rw [val_hash]
      refine (run_map (fun o => (o, l)) ((World.romWith ν).hash y)).le.trans (le_trans ?_ (run_add_const _ _).le)
      exact run_mono _ fun r hr =>
        ih r.1 (qh := qh) (qs := qs) (h1.2 r.1) (h2.2 r.1) l (hG.run (calls_hash y) hr) (by omega)
    · rw [val_side]
      refine (run_map (fun v => (v, l)) (callSide ν z)).le.trans (le_trans ?_ (run_add_const _ _).le)
      exact run_mono _ fun r hr => ih r.1 (qh := qh) (qs := qs) (h1.2 r.1) (h2.2 r.1) l
        (hG.run (p := callSide ν z) (n := 0) ⟨le_rfl, fun _ => trivial⟩ hr) hN
    · obtain ⟨qs, rfl⟩ : ∃ j, qs = j + 1 := ⟨qs - 1, by have : 1 ≤ qs := h2.1; omega⟩
      rw [val_sign]
      rw [Nat.mul_succ] at hN
      have hsm σ := smooth_val (L := L) (k := (a, image a.2 s)) hφ (qh := qh) (qs := qs) (h1.2 σ) (h2.2 σ) ((msg, σ) :: l)
      refine (run_map (fun σ => (σ, (msg, σ) :: l)) (Stock.sign (World.romWith ν).hash 55 L a s msg)).le.trans ?_
      refine (run_mono (φ' := fun σ G' => val L (a, image a.2 s) φ (f σ) ((msg, σ) :: l) [] G' + qs * (L * (2 * N * tiny))) _
        fun r hr => ih r.1 (qh := qh) (qs := qs) (h1.2 r.1) (h2.2 r.1) _
        (hG.run (Prog.Calls.sign calls_hash 55 L a s msg) hr) (by omega)).trans ((run_add_const _ _).le.trans ?_)
      rw [Nat.cast_succ, add_mul, one_mul, add_comm (qs * _ : ℝ≥0∞), ← add_assoc, ← run_add_const]
      refine add_le_add_left ((run_bind _ _).le.trans (run_mono _ fun r hr => ?_)) _
      exact attempts_le hA hs (digest_length hr) hsm (hG.run (calls_digest _ _ calls_hash) hr) (by omega)
        (by have : (L + 2) * qs ≤ (2 * L + 2) * qs := Nat.mul_le_mul_right _ (by omega); omega)
end Common.Ladder.Sim
