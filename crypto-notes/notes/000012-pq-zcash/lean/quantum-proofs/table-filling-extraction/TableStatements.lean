import TableFilling.Kept
/-! Theorems 1 and 2, Corollary 3 and Lemmas 2 and 5.  The definitions are in TableFilling/Model.lean, the experiment
Exp in Keyed.lean, the parameters in Numbers.lean, the passes in Passes.lean, the restarts in Restart.lean, and
the tail and the clock step in Frame.lean and Steps.lean. -/
open LinearMap hiding range
open Finset QuantumRewinding Real
noncomputable section
namespace TableFilling
open Classical Fmt

variable {F : Fmt} {A K : Type} [Fintype A] [Fintype K] {e : Fin F.r → ℝ} (hF : F.Hyp) (X : Exp F A K e) {P : Par}
include hF

/-- Theorem 2, keyed form.  Cd, Cl and Cr bound the signed differences of the games and the chance of a collision,
averaged over the setup value. -/
theorem free_parameters (hP : P.Ok F) (hq : X.queries P ≤ P.q) {b Cd Cr : ℝ} {Cl : ℕ → ℕ → ℝ} (b0 : 0 < b)
    (hb : b ≤ X.accept P) (d0 : 0 ≤ Cd) (l0 : ∀ j i, 0 ≤ Cl j i) (hd : ∀ j, X.digest P j ≤ Cd)
    (hl : ∀ j < F.r, ∀ i < P.J j, ∀ l < F.k, X.tree P j i l ≤ Cl j i) (hc : X.collision P ≤ Cr) :
    1 - (1 + P.χ) * (F.r / cosh P.A ^ 2 + tailc P.A * P.Φ F b / (4 * P.L ^ 2) + F.r * Cd / b) - ∑ j ∈ range F.r, P.ζ j
      - 0.461 * F.k / b * ∑ j ∈ range F.r, ∑ i ∈ range (P.J j), Cl j i
      - (1 + 1 / P.χ) * (4 * P.κ F * slope P.L P.A) * ∑ j, e j - Cr / b ≤ X.witness P / X.accept P :=
  X.free hF hP hq b0 hb d0 l0 hd hl hc

/-- Theorem 2, fixed form.  The extractor and the games make up to ⌈35/b⌉ fresh tries, and 1 − 2⁻⁵⁰ replaces b under the
advantages. -/
theorem fixed_hash (hP : P.Ok F) (hq : X.queries P ≤ P.q) {b s Cd Cr : ℝ} {Cl : ℕ → ℕ → ℝ} {n : ℕ} (b0 : 0 < b)
    (hb : b ≤ X.accept P) (hn : n = ⌈35 / b⌉₊) (hs : s = 1 - 1 / 2 ^ 50) (d0 : 0 ≤ Cd) (l0 : ∀ j i, 0 ≤ Cl j i)
    (hd : ∀ j, (X.digestF P n j).diff 1 ≤ Cd) (hl : ∀ j < F.r, ∀ i < P.J j, ∀ l < F.k, (X.treeF P n j i l).diff 1 ≤ Cl j i)
    (hc : X.collisionF P n ≤ Cr) : s ≤ X.started P n ∧
    1 - (1 + P.χ) * (F.r / cosh P.A ^ 2 + tailc P.A * P.Φ F b / (4 * P.L ^ 2) + F.r * Cd / s) - ∑ j ∈ range F.r, P.ζ j
      - 0.461 * F.k / s * ∑ j ∈ range F.r, ∑ i ∈ range (P.J j), Cl j i
      - (1 + 1 / P.χ) * (4 * P.κ F * slope P.L P.A) * ∑ j, e j - Cr / s ≤ X.witnessF P n / X.started P n := by
  have := X.started_ge P b0 hb
  rw [← hn, ← hs] at this
  exact ⟨this, X.fixed hF hP hq b0 hb (by rw [hs]; norm_num) this d0 l0 hd hl hc⟩

/-- The games are collapsing games, for the hashes of each setup value, and for the one hash of the fixed form. -/
theorem games_valid (hP : P.Ok F) (hq : X.queries P ≤ P.q) (j : Fin F.r) {i : ℕ} (hi : i < P.J j) (l n : ℕ) :
    (∀ κ, ((X.u κ).treeGame X.out P (X.hV κ) j i l).Valid (X.u κ).h) ∧
      (∀ h, (∀ κ, (X.u κ).h = h) → (X.treeF P n j i l).Valid h) := by
  have q0 := (X.q0 P).trans hq
  have v := fun κ => (X.u κ).tree_valid hF X.out (X.hV κ) hP q0 j.2 hi l
  refine ⟨v, fun h e => X.valid_again P n (fun κ => e κ ▸ v κ) fun κ x => le_trans ?_
    ((X.u κ).pre_wt hF X.out (X.hV κ) hP q0 j j.2.le x)⟩
  rw [Run.treeGame, Prog.wt, Prog.ex_bind]
  exact Prog.ex_mono _ _ fun a => (((X.u κ).ggame_eq X.out P (X.hV κ) ((X.u κ).fin_ok hF X.out (X.hV κ) hP q0 j.2
    ((hP.fill j j.2).resolve_left fun a => by omega) _) i l).1).wt _
theorem digest_games_valid (hP : P.Ok F) (hq : X.queries P ≤ P.q) (j : Fin F.r) (n : ℕ) :
    (∀ κ, ((X.u κ).digestGame X.out P (X.V κ) j).Valid (X.u κ).hd) ∧
      (∀ h, (∀ κ, (X.u κ).hd = h) → (X.digestF P n j).Valid h) := by
  have v := fun κ => (X.u κ).digest_valid hF (X.V κ) X.out hP ((X.q0 P).trans hq) j
  exact ⟨v, fun h e => X.valid_again P n (fun κ => e κ ▸ v κ) fun κ x =>
    (pj_orth (p := fun (v : F.Pt × F.Dd) b => name j (tr X.out b).1 = v.1 ∧ (tr X.out b).1.2.2.2.1 j = v.2)
      fun _ _ _ x y => Prod.ext (x.1.symm.trans y.1) (x.2.symm.trans y.2)).sum_le _ _⟩

/-- For every prover, an injective hash gives its games the difference 0, and an injective h leaves no collision. -/
theorem injective_hashes (hP : P.Ok F) (hq : X.queries P ≤ P.q) (j : Fin F.r) :
    ((∀ κ, Function.Injective (X.u κ).h) → (∀ i < P.J j, ∀ l, X.tree P j i l = 0) ∧ X.collision P = 0) ∧
      ((∀ κ, Function.Injective (X.u κ).hd) → X.digest P j = 0) :=
  ⟨fun h => ⟨fun i hi l => sum_eq_zero fun κ _ => mul_eq_zero_of_right _
      (abs_eq_zero.1 (((games_valid hF X hP hq j hi l 0).1 κ).adv_inj (h κ) _)),
    sum_eq_zero fun κ _ => mul_eq_zero_of_right _ (sum_eq_zero fun _ _ => if_neg fun ⟨_, _, _, _, _, _, _, a, b⟩ => a (h κ b))⟩,
  fun h => sum_eq_zero fun κ _ => mul_eq_zero_of_right _
    (abs_eq_zero.1 (((digest_games_valid hF X hP hq j 0).1 κ).adv_inj (h κ) _))⟩

/-- The extractor keeps what it has measured.  Its final proof has the values before challenge i in S no more often than
its measurement in round i gave them, and has the statement and μ₀ in S no more often than the prover's accepted proof. -/
theorem values_kept (hP : P.Ok F) (hq : X.queries P ≤ P.q) (κ : K) (S : F.View → Prop) (φ : Sp F A) :
    (∀ i ≤ F.r, ((X.u κ).extractor X.out P (X.hV κ)).pr (fun o => S (view i (it o.2))) φ
      ≤ ((X.u κ).pre X.out P (X.hV κ) i).pr (fun s => S s.2) φ) ∧
    ((X.u κ).extractor X.out P (X.hV κ)).pr (fun o => S (view 0 (it o.2))) φ
      ≤ ‖on X.out (fun τ => S (view 0 (it τ))) ((X.u κ).begin X.out P (X.V κ) φ)‖ ^ 2 :=
  have k := fun i => (X.u κ).kept hF X.out (X.hV κ) hP ((X.q0 P).trans hq) S φ (i := i)
  ⟨k, (k 0 (Nat.zero_le _)).trans_eq ((X.u κ).pre_zero X.out (X.hV κ) S φ)⟩

omit X in
/-- The counts of Theorem 2.  As functions of the hashes and the prover, the extractor and the games are circuits with
these numbers of passes, and such passes exist. -/
theorem passes (hP : P.Ok F) (q0 : 0 ≤ P.q) {V : Iop F} (hV : V.Hyp e) (out : A → F.Prf) :
    Nonempty (Passes V out P Bool) ∧ ∀ (Z : Type) [Fintype Z] (U : Passes V out P Z),
      PRuns U.gates (1 + ∑ j ∈ range F.r, P.J j * (2 * P.n j + 2 * P.C j)) (fun u => u.extractor out P hV) ∧
      (∀ j < F.r, ∀ i < P.J j, ∀ l, Stages U.gates
        (2 + ∑ a ∈ range j, P.J a * (2 * P.n a + 2 * P.C a) + (i + 1) * (2 * P.n j + 2 * P.C j))
        ⌊4 + 252 * (P.ν F j + 3 / 2) * P.J j * #(F.pl j) / P.ζ j⌋₊ fun u => u.treeGame out P hV j i l) ∧
      ∀ j, Stages U.gates 1 1 fun u => u.digestGame out P V j :=
  ⟨passes_ex V out hF hP q0, fun _ _ U => ⟨U.extractor_runs hV hP, fun _ hj _ hi => U.tree_runs hV hP hj hi, U.digest_runs⟩⟩
omit hF in
/-- The counts of the fixed form.  The n tries use only the start, and take the place of the first pass. -/
theorem passes_fixed (hP : P.Ok F) {Z : Type} [Fintype Z] (U : ∀ κ, Passes (X.V κ) X.out P Z) (n : ℕ) :
    PRuns (X.gates U (· = .start)) n (fun u => (X.set u).again P n fun κ => Prog.one () ((u κ).begin X.out P (X.V κ))) ∧
    PRuns (X.gates U fun _ => True) (n + ∑ j ∈ range F.r, P.J j * (2 * P.n j + 2 * P.C j))
      (fun u => (X.set u).again P n fun κ => (u κ).extractor X.out P (X.hV κ)) ∧
    (∀ j < F.r, ∀ i < P.J j, ∀ l, Stages (X.gates U fun _ => True)
      (n + 1 + ∑ a ∈ range j, P.J a * (2 * P.n a + 2 * P.C a) + (i + 1) * (2 * P.n j + 2 * P.C j))
      ⌊4 + 252 * (P.ν F j + 3 / 2) * P.J j * #(F.pl j) / P.ζ j⌋₊ fun u => (X.set u).treeF P n j i l) ∧
    ∀ j, Stages (X.gates U fun _ => True) n 1 fun u => (X.set u).digestF P n j :=
  ⟨X.start_runs U n, X.extractorF_runs U hP n, fun _ hj _ hi => X.treeF_runs U hP n hj hi, X.digestF_runs U n⟩
/-- The times of Theorem 2.  For every tail (tails exist when T0 < T), the start takes 2T clock steps and a pass 2T + L. -/
theorem clock_steps (hP : P.Ok F) (q0 : 0 ≤ P.q) : (P.T0 < P.T → ∀ κ, Nonempty (Tails (X.V κ) X.out P Bool)) ∧
    ∀ (N : Type) [Fintype N] (Y : ∀ κ, Tails (X.V κ) X.out P N), (∀ κ o u, Uni ((clockStep (Y κ)).W o u)) ∧
    (∀ κ, PRuns (clockStep (Y κ)) ((1 + ∑ i ∈ range F.r, P.J i * (2 * P.n i + 2 * P.C i)) * (2 * P.T + P.L))
        (fun u => u.extractor X.out P (X.hV κ)) ∧
      (∀ j < F.r, ∀ i < P.J j, ∀ l, Stages (clockStep (Y κ))
        ((2 + ∑ a ∈ range j, P.J a * (2 * P.n a + 2 * P.C a) + (i + 1) * (2 * P.n j + 2 * P.C j)) * (2 * P.T + P.L))
        (⌊4 + 252 * (P.ν F j + 3 / 2) * P.J j * #(F.pl j) / P.ζ j⌋₊ * (2 * P.T + P.L))
        fun u => u.treeGame X.out P (X.hV κ) j i l) ∧
      ∀ j, Stages (clockStep (Y κ)) (2 * P.T) (2 * P.T + P.L) fun u => u.digestGame X.out P (X.V κ) j) ∧
    ∀ n, PRuns (X.steps Y) (n * (2 * P.T) + (∑ i ∈ range F.r, P.J i * (2 * P.n i + 2 * P.C i)) * (2 * P.T + P.L))
        (fun u => (X.set u).again P n fun κ => (u κ).extractor X.out P (X.hV κ)) ∧
      (∀ j < F.r, ∀ i < P.J j, ∀ l, Stages (X.steps Y) (n * (2 * P.T)
          + (1 + ∑ a ∈ range j, P.J a * (2 * P.n a + 2 * P.C a) + (i + 1) * (2 * P.n j + 2 * P.C j)) * (2 * P.T + P.L))
        (⌊4 + 252 * (P.ν F j + 3 / 2) * P.J j * #(F.pl j) / P.ζ j⌋₊ * (2 * P.T + P.L)) fun u => (X.set u).treeF P n j i l) ∧
      ∀ j, Stages (X.steps Y) (n * (2 * P.T)) (2 * P.T + P.L) fun u => (X.set u).digestF P n j :=
  ⟨fun h _ => tails_ex h, fun _ _ Y => ⟨fun κ => clockStep_uni (Y κ),
    fun κ => step_counts hF hP q0 (X.out X.ne.some).1 (Y κ) (X.hV κ), X.step_counts hF hP q0 Y⟩⟩
omit hF X in
/-- The counts bind.  Without a pass a program depends neither on the prover nor on the hashes, and if the passes for two
of them differ by at most ε, then n passes tell them apart by at most 2nε. -/
theorem passes_bind {V : Iop F} {out : A → F.Prf} {Z : Type} [Fintype Z] (U : Passes V out P Z) (u v : Run F A) {G α S D : Type}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G] [Fintype S] :
    (∀ p : Run F A → Prog (Sp F A) G α, PRuns U.gates 0 p → (p u).Same (p v)) ∧
    ∀ ε, 0 ≤ ε → (∀ o x, ‖U.W o u x - U.W o v x‖ ≤ ε * ‖x‖) → ∀ (n : ℕ) ψ, ‖ψ‖ = 1 →
      (∀ p : Run F A → Prog (Sp F A) G α, PRuns U.gates n p → ∀ Q, |(p u).pr Q ψ - (p v).pr Q ψ| ≤ 2 * n * ε) ∧
      ∀ (g : Run F A → Game (Sp F A) G S D) (a b : ℕ), a + b = n → Stages U.gates a b g →
        ∀ M : D → (S → G →ₗ[ℂ] G) → S → G →ₗ[ℂ] G, (∀ d B x, ∑ m, ‖M d B m x‖ ^ 2 ≤ ‖x‖ ^ 2) →
          |(g u).ex (fun o x => ∑ m, ev o.T (M o.dig o.B m x)) ψ - (g v).ex (fun o x => ∑ m, ev o.T (M o.dig o.B m x)) ψ|
            ≤ 2 * n * ε :=
  ⟨fun p k => U.zero p k u v, fun _ ε0 hε n ψ hψ => U.bind u v ε0 hε n ψ hψ⟩
omit hF X in
/-- A clock step is one step of the prover or of the tail, or its inverse, or nothing.  If the clock steps for two provers
differ by at most ε, then n clock steps tell them apart by at most 2nε. -/
theorem steps_bind {V : Iop F} {out : A → F.Prf} {N : Type} [Fintype N] (Y : Tails V out P N) (u v : Run F A) {E G α : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G] :
    (∀ o x, (clockStep Y).W o u x none = x none ∧ ∀ b (t : Fin P.T),
      (clockStep Y).W o u x (some ((b, t), true)) = (if t < P.T0 then amp (u.step t) else Y.R u b t) (x (some ((b, t), true))) ∧
      (clockStep Y).W o u x (some ((b, t), false)) = (if t < P.T0 then amp (u.step t) else Y.R u b t)† (x (some ((b, t), false)))) ∧
    ∀ ε, 0 ≤ ε → (∀ o x, ‖(clockStep Y).W o u x - (clockStep Y).W o v x‖ ≤ ε * ‖x‖) → ∀ (n : ℕ) ψ, ‖ψ‖ = 1 →
      ∀ p : Run F A → Prog E G α, PRuns (clockStep Y) n p → ∀ Q, |(p u).pr Q ψ - (p v).pr Q ψ| ≤ 2 * n * ε := by
  refine ⟨fun _ _ => ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩, fun ε ε0 hε n ψ hψ p k Q => ?_⟩
  have := k.near (clockStep_uni Y) ε0 hε (fun a => if Q a then 1 else 0) (fun a => ⟨(Proj.one.ite _).pos, fun x => by
    split_ifs <;> simp⟩) ψ
  rwa [show (fun a => ev (if Q a then (1 : G →ₗ[ℂ] G) else 0)) = fun a x => if Q a then ‖x‖ ^ 2 else 0 from
    funext₂ fun a x => by split_ifs <;> simp, hψ, one_pow, mul_one] at this

omit hF X in
/-- The page's choice of epochs, window and turns meets the conditions, with the stated number of calls. -/
theorem least_parameters {T0 T L : ℕ} {q a χ : ℝ} {ζ : ℕ → ℝ} (h0 : T0 ≤ T) (hT : 4000 ≤ T) (hq : q ≤ T) (ha : 2 ≤ a)
    (hL : a ≤ L) (hχ : 0 < χ) (h : ∀ j < F.r, F.pl j ≠ ∅ → 0 < ζ j ∧ ζ j ≤ 1 ∧ 1 ≤ F.t j ∧ F.t j ≤ #(F.pl j))
    (hP : P = .least F T0 T L q a χ ζ) : P.Ok F ∧ ∀ j < F.r,
      (P.J j * (P.n j + 2 * P.C j) : ℝ) ≤ (160 + 132 * P.ν F j) * P.J j ^ 2 * #(F.pl j) / P.ζ j :=
  least_ok h0 hT hq ha hL hχ h hP

/-- Theorem 1.  The extractor and each game on h make at most 1550 r(r + 1)J²Λ passes. -/
theorem fixed_parameters {T0 T t Λ J : ℕ} {q b : ℝ} (h0 : T0 ≤ T) (hT : 4000 ≤ T) (hq : q ≤ T) (t1 : 1 ≤ t) (Λ1 : 1 ≤ Λ)
    (ht : ∀ j < F.r, F.pl j ≠ ∅ → 1 ≤ F.t j ∧ F.t j ≤ #(F.pl j) ∧ F.t j ≤ t) (hΛ : ∑ j ∈ range F.r, #(F.pl j) ≤ Λ)
    (hJ : J = ⌈logb (5 / 4) (8 * F.r * t)⌉₊) (hP : P = .one F T0 T q b) (hX : X.queries P ≤ q) (b0 : 0 < b)
    (hb : b ≤ X.accept P) : P.Ok F ∧
    (∀ κ (Z : Type) [Fintype Z] (U : Passes (X.V κ) X.out P Z),
      PRuns U.gates (1550 * F.r * (F.r + 1) * J ^ 2 * Λ) (fun u => u.extractor X.out P (X.hV κ)) ∧
      ∀ j < F.r, ∀ i < P.J j, ∀ l, GRuns U.gates (1550 * F.r * (F.r + 1) * J ^ 2 * Λ)
        fun u => u.treeGame X.out P (X.hV κ) j i l) ∧
    ∀ Cd Cl Cr : ℝ, 0 ≤ Cd → 0 ≤ Cl → (∀ j, X.digest P j ≤ Cd) →
      (∀ j < F.r, ∀ i < P.J j, ∀ l < F.k, X.tree P j i l ≤ Cl) → X.collision P ≤ Cr →
      1 / 2 - 17 * P.κ F * P.Φ F b * ∑ j, e j - J * F.r * F.k * Cl / (2 * b) - Cr / b - 4 * F.r * Cd / (3 * b)
        ≤ X.witness P / X.accept P := by
  have ok := (one_ok hF h0 hT hq ht hP).1.1
  have c := fun j hj => one_passes hF h0 hT hq ht t1 hJ hP Λ1 hΛ (j := j) hj
  refine ⟨ok, fun κ _ _ U => ⟨(U.extractor_runs (X.hV κ) ok).more ?_, fun j hj i hi l => ?_⟩,
    fun _ _ _ d0 l0 => Exp.one hF h0 hT hq ht hJ hP X hX b0 hb d0 l0⟩
  · have := c 0 hF.r1; omega
  · obtain ⟨β, p, d, B, T, x, y, k, z⟩ := (U.tree_runs (X.hV κ) ok hj hi l).gruns
    have a := sum_le_sum_of_subset (f := fun a => P.J a * (2 * P.n a + 2 * P.C a)) (range_mono (Nat.succ_le_of_lt hj))
    have := Nat.mul_le_mul_right (2 * P.n j + 2 * P.C j) (show i + 1 ≤ P.J j from hi)
    rw [sum_range_succ] at a
    exact ⟨β, p, d, B, T, x, y, k.trans (le_trans (Nat.add_le_add_right (by omega) _) (c j hj)), z⟩
/-- Theorem 1 for a fixed hash. -/
theorem fixed_parameters_hash {T0 T t J n : ℕ} {q b s : ℝ} (h0 : T0 ≤ T) (hT : 4000 ≤ T) (hq : q ≤ T)
    (ht : ∀ j < F.r, F.pl j ≠ ∅ → 1 ≤ F.t j ∧ F.t j ≤ #(F.pl j) ∧ F.t j ≤ t) (hJ : J = ⌈logb (5 / 4) (8 * F.r * t)⌉₊)
    (hP : P = .one F T0 T q b) (hX : X.queries P ≤ q) (b0 : 0 < b) (hb : b ≤ X.accept P) (hn : n = ⌈35 / b⌉₊)
    (hs : s = 1 - 1 / 2 ^ 50) {Cd Cl Cr : ℝ} (d0 : 0 ≤ Cd) (l0 : 0 ≤ Cl) (hd : ∀ j, (X.digestF P n j).diff 1 ≤ Cd)
    (hl : ∀ j < F.r, ∀ i < P.J j, ∀ l < F.k, (X.treeF P n j i l).diff 1 ≤ Cl) (hc : X.collisionF P n ≤ Cr) :
    1 / 2 - 17 * P.κ F * P.Φ F b * ∑ j, e j - J * F.r * F.k * Cl / (2 * s) - Cr / s - 4 * F.r * Cd / (3 * s)
      ≤ X.witnessF P n / X.started P n :=
  (Exp.one_le hF h0 hT hq ht hJ hP X hX (by rw [hs]; norm_num) l0).trans (fixed_hash hF X (one_ok hF h0 hT hq ht hP).1.1
    (hX.trans_eq (by rw [hP]; rfl)) b0 hb hn hs d0 (fun _ _ => l0) hd hl hc).2

omit hF in
/-- Corollary 3.  If the extra predicate implies that the statement has no witness, the extractor never finds one, so the
bounds above are at most 0 whenever the prover is accepted with probability b. -/
theorem soundness (h : ∀ κ τ, (X.V κ).extra τ → ∀ z, ¬ (X.V κ).rel τ.1.1 z) (n : ℕ) :
    X.witness P = 0 ∧ X.witnessF P n = 0 := by
  have := X.no_witness (P := P) h
  exact ⟨this, by rw [Exp.witnessF, X.pr_again P n _ fun κ => (X.u κ).witness (X.V κ), ← Exp.witness, this, mul_zero]⟩

/-- Corollary 3 as on the page: if the bound of Theorem 2 is positive at b, the prover is accepted less often than b. -/
theorem soundness_bound (h : ∀ κ τ, (X.V κ).extra τ → ∀ z, ¬ (X.V κ).rel τ.1.1 z) (hP : P.Ok F) (hq : X.queries P ≤ P.q)
    {b Cd Cr : ℝ} {Cl : ℕ → ℕ → ℝ} (b0 : 0 < b) (d0 : 0 ≤ Cd) (l0 : ∀ j i, 0 ≤ Cl j i) (hd : ∀ j, X.digest P j ≤ Cd)
    (hl : ∀ j < F.r, ∀ i < P.J j, ∀ l < F.k, X.tree P j i l ≤ Cl j i) (hc : X.collision P ≤ Cr)
    (pos : 0 < 1 - (1 + P.χ) * (F.r / cosh P.A ^ 2 + tailc P.A * P.Φ F b / (4 * P.L ^ 2) + F.r * Cd / b)
      - ∑ j ∈ range F.r, P.ζ j - 0.461 * F.k / b * ∑ j ∈ range F.r, ∑ i ∈ range (P.J j), Cl j i
      - (1 + 1 / P.χ) * (4 * P.κ F * slope P.L P.A) * ∑ j, e j - Cr / b) : X.accept P < b :=
  not_le.1 fun hb => (pos.trans_le (X.free hF hP hq b0 hb d0 l0 hd hl hc)).ne (by rw [X.no_witness h, zero_div])

omit hF X in
/-- At r = 2, g = 12, b = 0.45, at least 2⁶⁰ queries and e = 2^(g − 11.5)/(qT), the term in e of Theorem 1 is below 0.132.
If the two terms in h sum to 0.2 and r·Cd/b is 0.02, the bound is above 0.14. -/
theorem page_numbers (hr : F.r = 2) (hg : F.g = 12) (q1 : 2 ^ 60 ≤ P.q) (qT : P.q ≤ P.T) {e : ℝ} (e0 : 0 ≤ e)
    (he : P.q * P.T * e ≤ 1.415) : 17 * P.κ F * P.Φ F 0.45 * e ≤ 0.132 ∧ (0.14 : ℝ) ≤ 1 / 2 - 0.132 - 0.2 - 4 / 3 * 0.02 :=
  ⟨page_term hr hg q1 qT e0 he, by norm_num⟩

omit hF X in
/-- The worked example of Theorem 2, for a string of length 2¹⁶.  Its parameters meet the conditions, the extractor makes
fewer than 2^35.8 passes, and the terms without h sum to at most 0.378 + 0.368 + 0.089. -/
theorem worked_example (hr : F.r = 2) (hg : F.g = 12) (l0 : #(F.pl 0) = 2 ^ 16) (l1 : F.pl 1 = ∅) (ht : F.t 0 = 70)
    (h0 : P.T0 ≤ P.T) (q1 : 2 ^ 60 ≤ P.q) (qT : P.q ≤ P.T) {e : ℝ} (e0 : 0 ≤ e) (he : P.q * P.T * e ≤ 1.415)
    (hχ : P.χ = 0.12) (hA : P.A = 2.45) (hL : P.L = ⌈√(3 / 4 * P.Φ F 0.45)⌉₊) (z0 : P.ζ 0 = 0.368) (z1 : P.ζ 1 = 0)
    (J0 : P.J 0 = 27) (J1 : P.J 1 = 0) (n0 : P.n 0 = 2 ^ 30) (C0 : P.C 0 = 23) : P.Ok F ∧
    (1 + ∑ j ∈ range F.r, P.J j * (2 * P.n j + 2 * P.C j)) ^ 5 < 2 ^ 179 ∧
    (1 + P.χ) * (F.r / cosh P.A ^ 2 + tailc P.A * P.Φ F 0.45 / (4 * P.L ^ 2) + 0.02) ≤ 0.378 ∧
    ∑ j ∈ range F.r, P.ζ j = 0.368 ∧ (1 + 1 / P.χ) * (4 * P.κ F * slope P.L P.A) * e ≤ 0.089 := by
  obtain ⟨a, b, c⟩ := example_terms hr hg q1 qT e0 he hχ hA hL
  refine ⟨⟨h0, by exact_mod_cast (show (4000 : ℝ) ≤ P.T by linarith), qT, by rw [hA]; norm_num, a, by rw [hχ]; norm_num,
    fun j hj => ?_⟩, by simp [hr, sum_range_succ, J0, J1, n0, C0], b, by simp [hr, sum_range_succ, z0, z1], c⟩
  rw [hr] at hj
  interval_cases j
  · rw [Par.ν, hχ, hr, l0, ht, z0, J0, n0, C0]
    exact Or.inr (by constructor <;> norm_num)
  · exact Or.inl ⟨l1, J1, z1⟩

omit hF X in
/-- Lemma 2, with 1 − ξ = y² and ρ = 1 − Y_L(ξ). -/
theorem smooth_step {a y ρ : ℝ} {L : ℕ} (a2 : 2 ≤ a) (aL : a ≤ L) (y1 : y ^ 2 ≤ 1)
    (hρ : ρ = ((cosh a)⁻¹ * (Polynomial.Chebyshev.T ℝ L).eval (cosh (a / L) * y)) ^ 2) :
    1 - ρ ≤ slope L a * (1 - y ^ 2) ∧ (1 - y ^ 2) * (ρ - 1 / cosh a ^ 2) ≤ tailc a / L ^ 2 ∧ tailc a ≤ a / 2.718 :=
  ⟨(step_bounds a2 aL y1 hρ).2.1, (step_bounds a2 aL y1 hρ).2.2, (tailc_le a2).2⟩
omit X in
/-- The test is L rotations, n forward and L − n backward, with n in the state Σ √(weight n)|n⟩.  The amplitude with
which that register returns to this state is Run.rej. -/
theorem test_is_walk (hP : P.Ok F) (q0 : 0 ≤ P.q) (u : Run F A) (V : Iop F) (out : A → F.Prf) (j : Fin F.r) (z : F.Pt) :
    Uni (u.turn V out P j z) ∧ (∀ n, 0 ≤ weight P.L P.A n) ∧ ∑ n ∈ range (P.L + 1), weight P.L P.A n = 1 ∧
      (∑ n ∈ range (P.L + 1), (weight P.L P.A n : ℂ) • (u.turn V out P j z ^ n * (u.turn V out P j z)† ^ (P.L - n)))
        ∘ₗ P.prep F A ∘ₗ hist P.T ∘ₗ u.won V out j z = P.prep F A ∘ₗ u.rej V out P j z :=
  u.rej_walk hF V out hP q0 j z
/-- Lemma 5. -/
theorem energy_facts (hP : P.Ok F) (hq : X.queries P ≤ P.q) {b : ℝ} (b0 : 0 < b) (hb : b ≤ X.accept P) :
    (∀ κ (j : Fin F.r), ∀ i ≤ j.1, ∀ v, Commute (on X.out fun τ => view i (it τ) = v) ((X.u κ).energy (X.V κ) X.out P j)) ∧
    ∑ κ, X.w κ * ∑ j, ev ((X.u κ).energy (X.V κ) X.out P j) ((X.u κ).begin X.out P (X.V κ) (start F X.ψ))
      ≤ X.accept P * (F.r / cosh P.A ^ 2 + tailc P.A * P.Φ F b / (4 * P.L ^ 2)) + ∑ j, X.digest P j ∧
    ∀ κ (j : Fin F.r) v (D : Finset F.Ch) (d : ℝ), (#D : ℝ) ≤ d * Fintype.card F.Ch → ∀ x,
      on X.out (fun τ => (X.u κ).acc (X.V κ) τ ∧ view j (it τ) = v) x = x →
      ‖on X.out (fun τ => (τ.2 j).2 ∈ D) x‖ ^ 2 ≤ (1 + P.χ) * ev ((X.u κ).energy (X.V κ) X.out P j) x
        + (1 + 1 / P.χ) * (4 * P.κ F * slope P.L P.A) * d * ‖x‖ ^ 2 :=
  ⟨fun κ _ _ h => (X.u κ).energy_view hF _ _ h, energy_start hF X.out hP X.w X.w0 X.w1 X.u X.V X.ψ X.unit hq b0 hb,
    fun κ j v D _ => (X.u κ).energy_bad hF _ _ hP ((X.q0 P).trans hq) j v D⟩

end TableFilling
#print axioms TableFilling.free_parameters
#print axioms TableFilling.fixed_hash
#print axioms TableFilling.games_valid
#print axioms TableFilling.digest_games_valid
#print axioms TableFilling.injective_hashes
#print axioms TableFilling.values_kept
#print axioms TableFilling.passes
#print axioms TableFilling.passes_fixed
#print axioms TableFilling.clock_steps
#print axioms TableFilling.passes_bind
#print axioms TableFilling.steps_bind
#print axioms TableFilling.least_parameters
#print axioms TableFilling.fixed_parameters
#print axioms TableFilling.fixed_parameters_hash
#print axioms TableFilling.soundness
#print axioms TableFilling.soundness_bound
#print axioms TableFilling.page_numbers
#print axioms TableFilling.worked_example
#print axioms TableFilling.smooth_step
#print axioms TableFilling.test_is_walk
#print axioms TableFilling.energy_facts
