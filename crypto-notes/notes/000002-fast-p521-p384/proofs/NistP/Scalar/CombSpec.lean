import NistP.Scalar.CombWf
import NistP.Scalar.ScheduleFailThm

/-!
# The statement about a schedule, in full

What is proved: with the group law for every step the schedule gives `[k]G`, and for every scalar
outside an explicit list no step meets a pair of points that `Step.Ok` excludes.
What is left to the proofs about formulas and methods: that the method follows the schedule, that each
step is done by a formula that is right under `Step.Ok` (lemmas `ok_add`, `ok_col`, ..), that the
stored tables are right (`Curve.isTables_sound`), and that the listed scalars are handled apart.
-/
namespace NistP.Sched

theorem Recoding.mem_scalars {r : Recoding} {n k : ℕ} (h : r.ok n = true) (hk : k < n) :
    k ∈ r.scalars n (r.x n k) := by
  have hv := Recoding.value h hk
  have key : ∀ v : ℤ, (n : ℤ) ∣ v - k → (v % n).toNat = k := fun v hv => by
    rw [(Int.modEq_iff_dvd.2 hv).symm, Int.emod_eq_of_lt (by omega) (by omega)]; simp
  simp only [Recoding.scalars, List.mem_filter, List.mem_cons, beq_self_eq_true, and_true]
  cases hs : r.neg n k
  · exact .inl (key _ (by simpa [hs, sgn] using hv)).symm
  · exact .inr (.inl (key _ (by simpa [hs, sgn] using hv)).symm)

/-- The signs as code computes them: shift the odd representative, and set the top bit. -/
theorem Recoding.x_odd {n k L : ℕ} (h : (Recoding.odd L).fits n = true) (hk : k < n) :
    (Recoding.odd L).x n k = (makeOdd n k).1 >>> 1 ||| 2 ^ (L - 1) := by
  simp only [Recoding.fits, decide_eq_true_eq] at h
  refine signBits_eq_or ?_ (by unfold makeOdd; split <;> simp only <;> omega)
  rcases L with _ | L <;> omega

theorem Recoding.x_high {n k L : ℕ} (h : (Recoding.high L).fits n = true) (hk : k < n) :
    (Recoding.high L).x n k = (makeOddHigh n k).1 >>> 1 ||| 2 ^ (L - 1) := by
  simp only [Recoding.fits, decide_eq_true_eq] at h
  refine signBits_eq_or ?_ (by unfold makeOddHigh; split <;> simp only <;> omega)
  rcases L with _ | L <;> omega

section
variable {A : Type*} [AddCommGroup A] {T : ℕ → ℕ → A} {x : ℕ}

theorem Schedule.result_relax (S : Schedule) : S.relax.result T x = S.result T x := by
  have : ∀ (ss : List Step) (env : List A), run T x env (ss.map Step.relax) = run T x env ss := by
    intro ss
    induction ss with
    | nil => intro _; rfl
    | cons s ss ih => intro env; rw [List.map_cons, run, run, ih]; cases s <;> rfl
  simp only [Schedule.result, Schedule.relax, this]

variable {env : List A}

theorem eval_quadAdd (r t) :
    (Step.quadAdd r t).eval T x env = (4 : ℤ) • env.getD r 0 + env.getD t 0 := by
  simp [Step.quadAdd, Step.eval, Step.out, Lin.eval]

theorem ok_quadAdd (r t) : (Step.quadAdd r t).Ok T x env ↔
    (2 : ℤ) • env.getD r 0 ≠ 0 ∧ env.getD t 0 ≠ 0 ∧ (2 : ℤ) • env.getD r 0 ≠ env.getD t 0 ∧
      (4 : ℤ) • env.getD r 0 ≠ -env.getD t 0 := by
  simp [Step.quadAdd, Step.Ok, Step.forbid, Step.mayVanish, Lin.eval, ← sub_eq_add_neg, sub_eq_zero,
    add_eq_zero_iff_eq_neg]

/-! Last steps, whose result may be the point at infinity: the formula has to return it then. -/

theorem ok_sub_last (a b) : (Step.sub a b true).Ok T x env ↔
    env.getD a 0 ≠ 0 ∧ env.getD b 0 ≠ 0 ∧ env.getD a 0 + env.getD b 0 ≠ 0 := by
  simp [Step.Ok, Step.forbid, Step.mayVanish, Lin.eval]

theorem ok_dblAdd_last (r t) :
    (Step.dblAdd r t false true).Ok T x env ↔ AddOk (env.getD r 0) (env.getD t 0) := by
  simp [Step.Ok, Step.forbid, Step.mayVanish, Lin.eval, addOk_iff, sub_eq_add_neg]

theorem ok_dblAdd_opp_last (r t) : (Step.dblAdd r t true true).Ok T x env ↔
    env.getD r 0 ≠ 0 ∧ env.getD t 0 ≠ 0 ∧ env.getD r 0 ≠ env.getD t 0 := by
  simp [Step.Ok, Step.forbid, Step.mayVanish, Lin.eval, ← sub_eq_add_neg, sub_eq_zero]

theorem ok_col_last (r a b) : (Step.col r a b true).Ok T x env ↔
    AddOk (env.getD r 0) (env.getD a 0) ∧ AddOk (env.getD r 0) (env.getD b 0) ∧
      env.getD a 0 ≠ env.getD b 0 := by
  simp only [Step.Ok, Step.forbid, Step.mayVanish, Lin.eval, addOk_iff, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, one_smul, add_zero, neg_smul,
    ← sub_eq_add_neg, Bool.true_eq_false, false_imp_iff, and_true, ne_eq, sub_eq_zero]
  tauto

end

theorem exists_tables (C : Curve) (S : Schedule) {D : ℤ} (hD : D % C.n ≠ 0) :
    ∃ (H : C.Point) (T : ℕ → ℕ → C.Point), D • H = C.G ∧ S.TablesOk H T := by
  have hp : Prime (C.n : ℤ) := Nat.prime_iff_prime_int.1 C.n_prime
  obtain ⟨u, v, h⟩ : IsCoprime (C.n : ℤ) D :=
    hp.irreducible.coprime_iff_not_dvd.2 fun h => hD (Int.emod_eq_zero_of_dvd h)
  refine ⟨v • C.G, fun t i => (S.tables.getD t default).entry i • v • C.G, ?_, fun _ _ _ _ => rfl⟩
  have h0 : (u * C.n) • C.G = 0 := (C.zsmul_eq_zero_iff C.G_ne_zero _).2 (Dvd.intro_left _ rfl)
  rw [← mul_smul, show D * v = 1 - u * C.n by linear_combination h, sub_smul, h0, one_smul, sub_zero]

/-- The full statement for `[k]G` with tables of multiples of `G / D`, scalars `k₀ ≤ k < n`, and the
exceptional scalars `K`. -/
structure FixedSpec (C : Curve) (S : Schedule) (r : Recoding) (D : ℤ) (k₀ : ℕ) (K : List ℕ) :
    Prop where
  wf : S.wf = true
  fits : r.fits C.n = true
  tables : ∃ (H : C.Point) (T : ℕ → ℕ → C.Point), D • H = C.G ∧ S.TablesOk H T
  sound : ∀ (H : C.Point) (T : ℕ → ℕ → C.Point), D • H = C.G → S.TablesOk H T →
    ∀ k, k₀ ≤ k → k < C.n → sgn (r.neg C.n k) • S.result T (r.x C.n k) = k • C.G ∧
      (k ∉ K → S.Safe T (r.x C.n k))
  exact : ∀ k ∈ K, FailsFor C S r k

/-- The same for `[k]P` with tables of multiples of any finite point `P`; how the tables are made
is not part of the schedule. -/
structure VariableSpec (C : Curve) (S : Schedule) (r : Recoding) (k₀ : ℕ) (K : List ℕ) : Prop where
  wf : S.wf = true
  fits : r.fits C.n = true
  sound : ∀ (P : C.Point) (T : ℕ → ℕ → C.Point), P ≠ 0 → S.TablesOk P T →
    ∀ k, k₀ ≤ k → k < C.n → sgn (r.neg C.n k) • S.result T (r.x C.n k) = k • P ∧
      (k ∉ K → S.Safe T (r.x C.n k))
  exact : ∀ k ∈ K, FailsFor C S r k

/-- A near miss: with the group law the schedule gives `[k]G`, but the scalar `k₁` meets an
exceptional step. -/
structure NearMiss (C : Curve) (S : Schedule) (r : Recoding) (D : ℤ) (k₁ : ℕ) : Prop where
  wf : S.wf = true
  tables : ∃ (H : C.Point) (T : ℕ → ℕ → C.Point), D • H = C.G ∧ S.TablesOk H T
  value : ∀ (H : C.Point) (T : ℕ → ℕ → C.Point), D • H = C.G → S.TablesOk H T →
    ∀ k, 1 ≤ k → k < C.n → sgn (r.neg C.n k) • S.result T (r.x C.n k) = k • C.G
  fails : FailsFor C S r k₁

variable {C : Curve} {S : Schedule} {r : Recoding} {D : ℤ} {k₀ : ℕ} {E K : List ℕ}

theorem sideOk_spec (h : sideOk S C.n r D E K = true) :
    S.wf = true ∧ r.fits C.n = true ∧ D % C.n ≠ 0 ∧
      (r.ok C.n = true → ∀ k < C.n, k ∉ K → r.x C.n k ∉ E) ∧ ∀ k ∈ K, FailsFor C S r k := by
  simp only [sideOk, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, fun ho k hk hK hE => hK (h4 _ hE _ (Recoding.mem_scalars ho hk)),
    fun k hk => failsFor_of C (by simpa only [Bool.and_eq_true] using h5 k hk)⟩

theorem Certified.fixedSpec (C : Curve) (h : Certified S C.n r D k₀ E)
    (hs : sideOk S C.n r D E K = true) : FixedSpec C S r D k₀ K := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := sideOk_spec hs
  refine ⟨h1, h2, exists_tables C S h3, fun H T hG hT k hk₀ hk => ?_, h5⟩
  obtain ⟨h6, h7⟩ := h.fixedBase C H T hG hT k hk₀ hk
  exact ⟨h6, fun hK => h7 (h4 h.ok k hk hK)⟩

/-- STATUS: Exceptional scalars replaced by selection: if the method gives the schedule's result whenever
no step is exceptional (and anything otherwise), and the answers for the listed scalars are stored,
then selecting the stored answer for a listed scalar gives `[k]G` for every `k₀ ≤ k < n`. -/
theorem FixedSpec.select (h : FixedSpec C S r D k₀ K) {H : C.Point} {T : ℕ → ℕ → C.Point}
    (hG : D • H = C.G) (hT : S.TablesOk H T) {code stored : ℕ → C.Point}
    (hc : ∀ x, S.Safe T x → code x = S.result T x) (hs : ∀ k ∈ K, stored k = k • C.G)
    {k : ℕ} (hk₀ : k₀ ≤ k) (hk : k < C.n) :
    (if k ∈ K then stored k else sgn (r.neg C.n k) • code (r.x C.n k)) = k • C.G := by
  obtain ⟨h1, h2⟩ := h.sound H T hG hT k hk₀ hk
  split
  · exact hs k ‹_›
  · rw [hc _ (h2 ‹_›), h1]

theorem Certified.variableSpec (C : Curve) (h : Certified S C.n r 1 k₀ E)
    (hs : sideOk S C.n r 1 E K = true) : VariableSpec C S r k₀ K := by
  obtain ⟨h1, h2, -, h4, h5⟩ := sideOk_spec hs
  refine ⟨h1, h2, fun P T hP hT k hk₀ hk => ?_, h5⟩
  obtain ⟨h6, h7⟩ := h.variableBase C P T hP hT k hk₀ hk
  exact ⟨h6, fun hK => h7 (h4 h.ok k hk hK)⟩

theorem Certified.nearMiss (C : Curve) {k₁ : ℕ} (h : Certified S.relax C.n r D 1 [])
    (hs : sideOk S C.n r D [] [k₁] = true) : NearMiss C S r D k₁ := by
  obtain ⟨h1, -, h3, -, h5⟩ := sideOk_spec hs
  refine ⟨h1, exists_tables C S h3, fun H T hG hT k hk₀ hk => ?_, h5 _ List.mem_cons_self⟩
  rw [← Schedule.result_relax]
  exact (h.fixedBase C H T hG hT k hk₀ hk).1

end NistP.Sched
