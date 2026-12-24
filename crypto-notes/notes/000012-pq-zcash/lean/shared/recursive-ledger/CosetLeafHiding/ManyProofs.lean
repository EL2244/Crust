import CosetLeafHiding.CompilationTheorem
/-! Compilation theorem for m adaptively requested proofs: they cost sqrt(m * |ι| * |J| * ε / 2), sqrt(m) times the bound for one.
KL is carried in Donsker-Varadhan (test function) form, which composes adaptively. -/
set_option linter.unusedSectionVars false
namespace HashProofs.CompileCore
open Finset HashProofs.AdaptiveIndist

theorem jensen_exp {X : Type*} [Fintype X] (a ψ : X → ℝ) (ha : ∀ x, 0 ≤ a x) (s : ∑ x, a x = 1) :
    Real.exp (∑ x, a x * ψ x) ≤ ∑ x, a x * Real.exp (ψ x) := by
  set c := ∑ x, a x * ψ x with hc
  have : ∀ x, a x * (Real.exp c * (ψ x - c + 1)) ≤ a x * Real.exp (ψ x) := fun x => by
    apply mul_le_mul_of_nonneg_left _ (ha x)
    have e : Real.exp (ψ x) = Real.exp c * Real.exp (ψ x - c) := by rw [← Real.exp_add]; congr 1; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
  refine le_trans (le_of_eq ?_) (sum_le_sum fun x _ => this x)
  have e : ∀ x, a x * (Real.exp c * (ψ x - c + 1))
      = Real.exp c * (a x * ψ x) + (Real.exp c * (1 - c)) * a x := fun x => by ring
  simp only [e, sum_add_distrib, ← mul_sum, s, ← hc]; ring

theorem gibbs {X : Type*} [Fintype X] (P Q ψ : X → ℝ) (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x)
    (sP : ∑ x, P x = 1) (sQ : ∑ x, Q x = 1) (hac : ∀ x, Q x = 0 → P x = 0)
    (χ : X → ℝ) (hχ : ∀ x, Real.exp (ψ x) ≤ χ x) :
    ∑ x, P x * ψ x ≤ ∑ x, P x * Real.log (P x / Q x) + Real.log (∑ x, Q x * χ x) := by
  have j := jensen_exp P (fun x => ψ x - Real.log (P x / Q x)) hP sP
  have b : ∑ x, P x * Real.exp (ψ x - Real.log (P x / Q x)) ≤ ∑ x, Q x * χ x := by
    refine sum_le_sum fun x _ => ?_
    have hx : 0 ≤ χ x := le_trans (Real.exp_pos _).le (hχ x)
    rcases (hP x).eq_or_lt with e | p
    · rw [← e, zero_mul]; exact mul_nonneg (hQ x) hx
    have q : 0 < Q x := lt_of_le_of_ne (hQ x) (fun e => p.ne' (hac x e.symm))
    rw [Real.exp_sub, Real.exp_log (div_pos p q)]
    have : P x * (Real.exp (ψ x) / (P x / Q x)) = Q x * Real.exp (ψ x) := by field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left (hχ x) q.le
  have c := Real.log_le_log (Real.exp_pos _) (le_trans j b)
  rw [Real.log_exp] at c
  simp only [mul_sub, sum_sub_distrib] at c
  linarith

theorem hoeffding {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1) (t : ℝ) :
    Real.log (1 + (Real.exp t - 1) * b) ≤ t * b + t ^ 2 / 8 := by
  have e := Real.exp_pos t
  set z := 1 + (Real.exp t - 1) * b with hz
  have zp : 0 < z := by
    rcases h0.eq_or_lt with r | r
    · rw [hz, ← r]; simp
    · nlinarith [mul_pos e r]
  have hb : 0 ≤ 1 - b := by linarith
  have pk := pinsker (X := Bool) (fun x => if x then b * Real.exp t / z else (1 - b) / z)
    (fun x => if x then b else 1 - b) (fun x => if x then 1 else 0)
    (by rintro (_ | _) <;> simp <;> positivity) (by rintro (_ | _) <;> simp [h0, h1])
    (by simp; field_simp; rw [hz]; ring) (by simp)
    (by rintro (_ | _) <;> simp <;> intro h <;> simp [h])
    (by rintro (_ | _) <;> simp) (by rintro (_ | _) <;> simp)
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_zero,
    add_zero] at pk
  have a1 : b * Real.exp t / z * Real.log (b * Real.exp t / z / b)
      = b * Real.exp t / z * (t - Real.log z) := by
    by_cases r : b = 0
    · simp [r]
    · have : b * Real.exp t / z / b = Real.exp t / z := by field_simp
      rw [this, Real.log_div e.ne' zp.ne', Real.log_exp]
  have a2 : (1 - b) / z * Real.log ((1 - b) / z / (1 - b)) = (1 - b) / z * (- Real.log z) := by
    by_cases r : 1 - b = 0
    · simp [r]
    · have : (1 - b) / z / (1 - b) = z⁻¹ := by field_simp
      rw [this, Real.log_inv]
  have a3 : (1 - b) / z = 1 - b * Real.exp t / z := by field_simp; rw [hz]; ring
  rw [a1, a2, a3] at pk
  nlinarith [sq_nonneg (b * Real.exp t / z - b - t / 4)]

/-- an expectation functional (what a finitely supported law on O gives) -/
structure IsEx {O : Type*} (E : (O → ℝ) → ℝ) : Prop where
  mono : ∀ a b, (∀ o, a o ≤ b o) → E a ≤ E b
  aff : ∀ (c t : ℝ) a, E (fun o => c + t * a o) = c + t * E a
  pos : ∀ a, (∀ o, 0 < a o) → 0 < E a

/-- KL(P || Q) ≤ δ in variational form -/
def DV {O : Type*} (δ : ℝ) (P Q : (O → ℝ) → ℝ) : Prop :=
  ∀ ψ, P ψ ≤ δ + Real.log (Q (fun o => Real.exp (ψ o)))

theorem DV.pinsker {O : Type*} {δ : ℝ} {P Q : (O → ℝ) → ℝ} (hP : IsEx P) (hQ : IsEx Q)
    (H : DV δ P Q) (φ : O → ℝ) (h0 : ∀ o, 0 ≤ φ o) (h1 : ∀ o, φ o ≤ 1) :
    |P φ - Q φ| ≤ Real.sqrt (δ / 2) := by
  apply Real.abs_le_sqrt
  set t := 4 * (P φ - Q φ) with ht
  have b0 : 0 ≤ Q φ := by
    have := hQ.mono (fun o => 0 + 0 * φ o) φ (by simpa using h0); rw [hQ.aff] at this; simpa using this
  have b1 : Q φ ≤ 1 := by
    have := hQ.mono φ (fun o => 1 + 0 * φ o) (by simpa using h1); rw [hQ.aff] at this; simpa using this
  have a := H (fun o => 0 + t * φ o)
  rw [hP.aff] at a
  have b := hQ.mono (fun o => Real.exp (0 + t * φ o)) (fun o => 1 + (Real.exp t - 1) * φ o)
    (fun o => by
      have := jensen_exp (X := Bool) (fun x => if x then φ o else 1 - φ o)
        (fun x => if x then t else 0) (by rintro (_ | _) <;> simp [h0, h1]) (by simp)
      simp at this
      rw [zero_add, mul_comm]; linarith)
  rw [hQ.aff] at b
  have c := Real.log_le_log (hQ.pos _ fun o => Real.exp_pos _) b
  have d := hoeffding b0 b1 t
  nlinarith

/-- m further requests; the law of each answer may depend on all earlier answers -/
def seq {O : Type*} (P : List O → (O → ℝ) → ℝ) : ℕ → List O → (List O → ℝ) → ℝ
  | 0, hist, ψ => ψ hist
  | m + 1, hist, ψ => P hist (fun o => seq P m (o :: hist) ψ)

theorem seq_isEx {O : Type*} (P : List O → (O → ℝ) → ℝ) (hP : ∀ l, IsEx (P l)) (m : ℕ) :
    ∀ l, IsEx (seq P m l) := by
  induction m with
  | zero => exact fun l => ⟨fun a b h => h l, fun _ _ _ => rfl, fun a h => h l⟩
  | succ m ih =>
    refine fun l => ⟨fun a b h => (hP l).mono _ _ fun o => (ih _).mono _ _ h, fun c t a => ?_,
      fun a h => (hP l).pos _ fun o => (ih _).pos _ h⟩
    simp only [seq, (ih _).aff, (hP l).aff]

theorem seq_DV {O : Type*} (P Q : List O → (O → ℝ) → ℝ) (hP : ∀ l, IsEx (P l))
    (hQ : ∀ l, IsEx (Q l)) (δ : ℝ) (H : ∀ l, DV δ (P l) (Q l)) (m : ℕ) :
    ∀ l, DV (m * δ) (seq P m l) (seq Q m l) := by
  induction m with
  | zero => intro l ψ; simp [seq]
  | succ m ih =>
    intro l ψ
    have a := (hP l).mono (fun o => seq P m (o :: l) ψ)
      (fun o => m * δ + 1 * Real.log (seq Q m (o :: l) (fun x => Real.exp (ψ x))))
      (fun o => by simpa using ih (o :: l) ψ)
    rw [(hP l).aff] at a
    have b := H l (fun o => Real.log (seq Q m (o :: l) (fun x => Real.exp (ψ x))))
    simp only [fun o => Real.exp_log ((seq_isEx Q hQ m (o :: l)).pos
      (fun x => Real.exp (ψ x)) fun x => Real.exp_pos _)] at b
    simp only [seq]; push_cast; linarith

theorem isEx_sum {X O : Type*} [Fintype X] (a : X → ℝ) (ha : ∀ x, 0 ≤ a x) (s : ∑ x, a x = 1)
    (E : X → (O → ℝ) → ℝ) (hE : ∀ x, IsEx (E x)) : IsEx (fun ψ => ∑ x, a x * E x ψ) := by
  refine ⟨fun u v h => sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ((hE x).mono _ _ h) (ha x),
    fun c t u => ?_, fun u h => ?_⟩
  · have : ∀ x, a x * (c + t * E x u) = c * a x + t * (a x * E x u) := fun x => by ring
    simp only [(hE _).aff, this, sum_add_distrib, ← mul_sum, s, mul_one]
  · obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero (s.symm ▸ one_ne_zero : ∑ x, a x ≠ 0)
    exact sum_pos' (fun x _ => mul_nonneg (ha x) ((hE x).pos _ h).le)
      ⟨x, mem_univ _, mul_pos (lt_of_le_of_ne (ha x) hx.symm) ((hE x).pos _ h)⟩

theorem isEx_avg {X O : Type*} [Fintype X] [Nonempty X]
    (E : X → (O → ℝ) → ℝ) (hE : ∀ x, IsEx (E x)) :
    IsEx (fun ψ => (∑ x, E x ψ) / Fintype.card X) := by
  have c := cardV_pos (V := X)
  have := isEx_sum (fun _ : X => (Fintype.card X : ℝ)⁻¹) (fun _ => by positivity)
    (by simp [c.ne']) E hE
  simpa only [← div_eq_inv_mul, sum_div] using this

theorem isEx_pt {O : Type*} (o : O) : IsEx (fun ψ : O → ℝ => ψ o) :=
  ⟨fun _ _ h => h o, fun _ _ _ => rfl, fun _ h => h o⟩

section Main
variable {J M V K K0 Z W Ω : Type*} [Fintype K0] [Fintype J] [DecidableEq J] [AddCommGroup M]
  [Fintype M] [Fintype V] [Fintype K] [Fintype Z] [DecidableEq Z] [DecidableEq V] [Nonempty V]
  [Nonempty K] [Fintype Ω] [Nonempty Ω]
  {T : K0 → V → M} {key : J → K → K0} {h : J → M × V → Z} {opened : W → J → Bool}
  {ans : W → J → M}

theorem Prover.real_ideal_dv (P : Prover T key h opened ans Ω)
    (φ : K → (J → Z) → W → (J → Option V) → ℝ) :
    P.real φ ≤ (∑ j, avgChi2 T (h j))
      + Real.log (P.ideal (fun k d v t => Real.exp (φ k d v t))) := by
  have cK := cardV_pos (V := K)
  have cO := cardV_pos (V := Ω)
  have cS := cardV_pos (V := J → V)
  have hc : (0 : ℝ) < Fintype.card K * Fintype.card Ω := mul_pos cK cO
  have hcond : ∀ k (m : J → M) (d : J → Z) (s : J → V),
      0 ≤ ∏ j, cond T (h j) (key j k) (m j) (d j) (s j) :=
    fun k m d s => prod_nonneg fun j _ => cond_nonneg _ _ _ _ _ _
  have pk := gibbs (X := K × Ω × (J → Z))
    (fun x => (∏ j, Pk T (h j) (key j x.1) (P.f x.1 x.2.1 x.2.2 j) (x.2.2 j))
        / (Fintype.card K * Fintype.card Ω))
    (fun x => (∏ j, P0 (h j) (x.2.2 j)) / (Fintype.card K * Fintype.card Ω))
    (fun x => psi T key h opened φ x.1 x.2.2 (P.view x.1 x.2.1 x.2.2) (P.f x.1 x.2.1 x.2.2))
    (fun x => div_nonneg (prod_nonneg fun j _ => Pk_nonneg _ _ _ _ _) hc.le)
    (fun x => div_nonneg (prod_nonneg fun j _ => P0_nonneg _ _) hc.le)
    (by
      have : ∀ k r, ∑ d : J → Z, (∏ j, Pk T (h j) (key j k) (P.f k r d j) (d j)) = 1 := by
        intro k r
        have := P.change' k r (fun _ => 1)
        simp only [mul_one, sum_const, card_univ, nsmul_eq_mul, div_self cS.ne'] at this
        exact this.symm
      simp only [Fintype.sum_prod_type, ← sum_div, this]
      simp [hc.ne'])
    (by
      have : ∑ d : J → Z, (∏ j, P0 (h j) (d j)) = 1 := by
        rw [← Fintype.prod_sum]; simp [sum_P0]
      simp only [Fintype.sum_prod_type, ← sum_div, this]
      simp [hc.ne'])
    (fun x hx => by
      rcases div_eq_zero_iff.mp hx with e | e
      · obtain ⟨j, _, hj⟩ := prod_eq_zero_iff.mp e
        have := prod_eq_zero
          (f := fun j => Pk T (h j) (key j x.1) (P.f x.1 x.2.1 x.2.2 j) (x.2.2 j)) (mem_univ j)
          (Pk_eq_zero_of_P0 T (h j) _ _ _ hj)
        exact div_eq_zero_iff.mpr (Or.inl this)
      · exact absurd e hc.ne')
    (fun x => psi T key h opened (fun k d v t => Real.exp (φ k d v t)) x.1 x.2.2
      (P.view x.1 x.2.1 x.2.2) (P.f x.1 x.2.1 x.2.2))
    (fun x => jensen_exp _ _ (hcond _ _ _)
      (sum_prod_one (fun j v => cond T (h j) (key j x.1) (P.f x.1 x.2.1 x.2.2 j) (x.2.2 j) v)
        (fun j => sum_cond _ _ _ _ _)))
  simp only [Fintype.sum_prod_type] at pk
  have er : P.real φ = ∑ k, ∑ r, ∑ d : J → Z, (∏ j, Pk T (h j) (key j k) (P.f k r d j) (d j))
        / (Fintype.card K * Fintype.card Ω) * psi T key h opened φ k d (P.view k r d) (P.f k r d) := by
    unfold Prover.real psi
    simp only [sum_div (s := (univ : Finset K)), sum_div (s := (univ : Finset Ω))]
    refine sum_congr rfl fun k _ => sum_congr rfl fun r _ => ?_
    rw [mul_comm, ← div_div,
      P.change k r (fun d s => φ k d (P.view k r d) (mask (opened (P.view k r d)) s)), sum_div]
    exact sum_congr rfl fun d _ => by ring
  have ei : ∀ φ, P.ideal φ = ∑ k, ∑ r, ∑ d : J → Z, (∏ j, P0 (h j) (d j))
        / (Fintype.card K * Fintype.card Ω) * psi T key h opened φ k d (P.view k r d) (P.f k r d) := by
    intro φ
    unfold Prover.ideal
    rw [sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun d _ => ?_
    have : ∀ r, psi T key h opened φ k d (P.view k r d) (ans (P.view k r d))
        = psi T key h opened φ k d (P.view k r d) (P.f k r d) := fun r =>
      mask_congr _ (fun j v => cond T (h j) (key j k) (ans (P.view k r d) j) (d j) v)
        (fun j v => cond T (h j) (key j k) (P.f k r d j) (d j) v)
        (fun j => sum_cond _ _ _ _ _) (fun j => sum_cond _ _ _ _ _)
        (fun j hj => by rw [P.hans k r d j hj]) _
    simp only [this, ← mul_sum]; ring
  rw [er, ei]
  refine le_trans pk (add_le_add_left ?_ _)
  simp only [← P.leaf_avg]
  rw [sum_comm (s := (univ : Finset J))]
  refine sum_le_sum fun k _ => ?_
  rw [sum_comm (s := (univ : Finset J))]
  refine sum_le_sum fun r _ => ?_
  rw [sum_comm (s := (univ : Finset J))]
  refine sum_le_sum fun d _ => ?_
  rw [← mul_sum]
  exact prod_log_le (fun j => Pk T (h j) (key j k) (P.f k r d j) (d j)) (fun j => P0 (h j) (d j)) _ hc
    (fun j => Pk_nonneg _ _ _ _ _) (fun j => P0_nonneg _ _) (fun j => Pk_eq_zero_of_P0 _ _ _ _ _)

/-- laws of the output tuple -/
noncomputable def Prover.realE (P : Prover T key h opened ans Ω)
    (ψ : K × (J → Z) × W × (J → Option V) → ℝ) : ℝ := P.real (fun k d v t => ψ (k, d, v, t))
noncomputable def Prover.idealE (P : Prover T key h opened ans Ω)
    (ψ : K × (J → Z) × W × (J → Option V) → ℝ) : ℝ := P.ideal (fun k d v t => ψ (k, d, v, t))

theorem Prover.realE_isEx (P : Prover T key h opened ans Ω) : IsEx P.realE := by
  have := isEx_avg _ fun k => isEx_avg _ fun r => isEx_avg _ fun s : J → V =>
    isEx_pt (k, P.D k r s, P.view k r (P.D k r s), mask (opened (P.view k r (P.D k r s))) s)
  convert this using 2
  simp only [Prover.realE, Prover.real, ← sum_div]; ring

/-- in particular D(x) is a probability law -/
theorem Prover.idealE_isEx (P : Prover T key h opened ans Ω) : IsEx P.idealE :=
  isEx_avg _ fun k => isEx_sum (fun d : J → Z => ∏ j, P0 (h j) (d j))
    (fun _ => prod_nonneg fun _ _ => P0_nonneg _ _) (by rw [← Fintype.prod_sum]; simp [sum_P0]) _
    fun d => isEx_avg _ fun r =>
      isEx_sum (fun s : J → V => ∏ j, cond T (h j) (key j k) (ans (P.view k r d) j) (d j) (s j))
        (fun _ => prod_nonneg fun _ _ => cond_nonneg _ _ _ _ _ _)
        (sum_prod_one (fun j v => cond T (h j) (key j k) (ans (P.view k r d) j) (d j) v)
          (fun _ => sum_cond _ _ _ _ _)) _
        fun s => isEx_pt (k, d, P.view k r d, mask (opened (P.view k r d)) s)
end Main

variable {Msg C ι J M V K K0 Z Ω Ω' : Type*} [Fintype ι] [DecidableEq ι] [Fintype K0] [Fintype J]
  [DecidableEq J] [AddCommGroup M] [Fintype M] [DecidableEq Msg] [DecidableEq C]
  [Fintype V] [Fintype K] [Fintype Z] [DecidableEq Z] [DecidableEq V] [Nonempty V] [Nonempty K]
  [Fintype Ω] [Nonempty Ω] [Fintype Ω'] [Nonempty Ω']
  {n : ℕ} {lvl : J → ℕ} {opened : View Msg C → J → Bool} {ans : View Msg C → J → M}

/-- output of one call to Prove (all attempts) -/
abbrev Out (Msg C ι J V K Z : Type*) :=
  (ι → K) × (ι × J → Z) × (ι → Option (View Msg C)) × (ι × J → Option V)

/-- **Compilation theorem, m adaptive requests.**  Statement, witness (I), reference witness (I0), leaf
hashes, challenge function and Good of each request depend on all earlier outputs. -/
theorem compilation_adaptive (T : K0 → V → M) (key : J → K → K0)
    (h : List (Out Msg C ι J V K Z) → ι → J → M × V → Z)
    {S : List (Out Msg C ι J V K Z) → ι → K → (J → Z) → List Msg → C}
    (I : List (Out Msg C ι J V K Z) → IOP n lvl opened ans Ω)
    (I0 : List (Out Msg C ι J V K Z) → IOP n lvl opened ans Ω') (hS : ∀ l i, Causal lvl (S l i))
    (hl) (Good : List (Out Msg C ι J V K Z) → View Msg C → Prop) [∀ l, DecidablePred (Good l)]
    (hkey) (pwi : ∀ l, PWI (Good l) n (fun _ => 1 / (Fintype.card Ω : ℝ)) (I l).msg
      (fun _ => 1 / (Fintype.card Ω' : ℝ)) (I0 l).msg)
    (ε : ℝ) (hε : ∀ l i j, avgChi2 T (h l i j) ≤ ε) (m : ℕ)
    (φ : List (Out Msg C ι J V K Z) → ℝ) (h0 : ∀ l, 0 ≤ φ l) (h1 : ∀ l, φ l ≤ 1) :
    |seq (fun l => ((I l).attempts T key (h l) (hS l) hl (Good l) hkey).realE) m [] φ
      - seq (fun l => ((I0 l).attempts T key (h l) (hS l) hl (Good l) hkey).idealE) m [] φ|
      ≤ Real.sqrt (m * (Fintype.card ι * Fintype.card J * ε) / 2) := by
  refine DV.pinsker (seq_isEx _ (fun l => Prover.realE_isEx _) m [])
    (seq_isEx _ (fun l => Prover.idealE_isEx _) m [])
    (seq_DV _ _ (fun l => Prover.realE_isEx _) (fun l => Prover.idealE_isEx _) _ ?_ m []) φ h0 h1
  intro l ψ
  have law := Prover.pi_law (fun i => (I l).compile T key (h l i) (hS l i) hl (Good l) hkey)
    (fun i => (I0 l).compile T key (h l i) (hS l i) hl (Good l) hkey)
    (fun i => (I l).compile_law T key (h l i) (I0 l) (hS l i) hl (Good l) hkey (pwi l))
  have a := ((I l).attempts T key (h l) (hS l) hl (Good l) hkey).real_ideal_dv
    (fun k d v t => ψ (k, d, v, t))
  rw [Prover.ideal_eq ((I l).attempts T key (h l) (hS l) hl (Good l) hkey)
    ((I0 l).attempts T key (h l) (hS l) hl (Good l) hkey) law] at a
  refine le_trans a (add_le_add_left ?_ _)
  refine le_trans (sum_le_sum fun j _ => hε l j.1 j.2) (by simp)
end HashProofs.CompileCore
#print axioms HashProofs.CompileCore.Prover.idealE_isEx
#print axioms HashProofs.CompileCore.compilation_adaptive
