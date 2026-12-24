import ClassicalCalls.Extraction14
import ExtractionStatements
/-! Theorem 14.  Definitions used: those of ExtractionStatements.lean, and Mem and CallRun (CallRuns.lean). -/
open Finset Classical Matrix Module MvPolynomial LowDegreeOracle QueryPcd
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcdResults
section models
variable {K σ A Ty Sym Blk Ix St Wit Cl Co W Dig N Non M : Type} [Field K] [Fintype K] [Fintype σ] [Fintype A] [Fintype (A → K)]
  [PartialOrder Ty] [Fintype Blk] [DecidableEq Blk] [Fintype W] [Fintype Non] [Nonempty Non] [Fintype M]
  {κ j N' k0 n n0 t n' T' p : ℕ} {tq η : ℝ}
/-- Theorem 14, individual degree d ≥ 5. The last call has p points, so T = T' + p. -/
theorem calls_individual {d : ℕ} (hd : 5 ≤ d) [Fintype (Dual K (restrictDegree σ K d) →ₗ[K] A → K)]
    (S : Sys K _ (A → K) Ty Sym Blk Ix St Wit Cl Co (σ → K) W Dig N (σ → Bool) (Lab (picInd K σ A (d := d) (by omega) n0)))
    (oracle : S.π = picInd K σ A (by omega) n0) (nonce : Non → Dig) {μ : Mem M (Finset W) _ _} {v}
    (run : CallRun S.π S.cl S.out ∅ (S.ok (κ := κ) nonce) M μ j tq N' t n' T' v) (J T claims)
    (last : ∀ m, S.π.weight S.cl (S.out (μ.log m)) (J m) (T m) ≤ k0 ∧ #(J m) + #(T m) ≤ p) (hn : j + k0 ≤ n)
    (room : n + max S.Z.O.u k0 ≤ n0) (probes : S.Z.O.u' ≤ S.Z.Lc.B') (digests : S.Z.Eta η) (rows : 0 ≤ S.Z.O.δ ∧ S.Z.O.δ ≤ η)
    (fresh : ∀ d, P (nonce · = d) ≤ η) (small : (n + (S.Z.O.u + 1) : ℕ) * η ≤ 1 / 1000) :
    S.risk μ.log J T claims n v ≤
      bound 1 S.Z.O.u S.Z.O.u' n N' k0 (tq + √(t * n') / 2 + √(T' + p : ℕ) / 2 + √n) S.Z.O.ε η := by
  have i : S.π.iota = 1 := by rw [oracle]; rfl
  have z : S.π.n0 = n0 := by rw [oracle]; rfl
  obtain ⟨Λ, h⟩ : ∃ Λ : Second S.π, Λ.T0 = T' + p := by rw [oracle]; exact ⟨secondInd K σ A hd n0 _, rfl⟩
  have := S.extraction_calls Λ nonce run J T claims (fun m => (last m).1) (fun m => (last m).2) hn (by omega) (by omega) h.ge probes
    digests rows.1 rows.2 fresh (by rwa [i, one_mul])
  rwa [i] at this
/-- Theorem 14, total degree D ≥ m + 2δ + δ' + δ'' and T ≤ 2^(δ''+1) - 2, which δ'' = ⌈log₂(T+1)⌉ meets. -/
theorem calls_total {D δ δ' δ'' : ℕ} (hD : Fintype.card σ + 2 * δ + δ' + δ'' ≤ D) (h0 : 2 * n0 < 2 ^ δ)
    [Fintype (Dual K (restrictTotalDegree σ K D) →ₗ[K] A → K)]
    (S : Sys K _ (A → K) Ty Sym Blk Ix St Wit Cl Co (σ → K) W Dig N (σ → Bool) (Lab (picTot K σ A (D := D) (δ' := δ') (by omega) h0)))
    (oracle : S.π = picTot K σ A (by omega) h0) (nonce : Non → Dig) {μ : Mem M (Finset W) _ _} {v}
    (run : CallRun S.π S.cl S.out ∅ (S.ok (κ := κ) nonce) M μ j tq N' t n' T' v) (J T claims)
    (last : ∀ m, S.π.weight S.cl (S.out (μ.log m)) (J m) (T m) ≤ k0 ∧ #(J m) + #(T m) ≤ p) (hn : j + k0 ≤ n)
    (called : T' + p ≤ 2 ^ (δ'' + 1) - 2)
    (room : n + max S.Z.O.u k0 ≤ n0) (probes : S.Z.O.u' ≤ S.Z.Lc.B') (digests : S.Z.Eta η) (rows : 0 ≤ S.Z.O.δ ∧ S.Z.O.δ ≤ η)
    (fresh : ∀ d, P (nonce · = d) ≤ η) (small : (n + (2 * S.Z.O.u + 1) : ℕ) * η ≤ 1 / 1000) :
    S.risk μ.log J T claims n v ≤
      bound 2 S.Z.O.u S.Z.O.u' n N' k0 (tq + √(t * n') / 2 + √(T' + p : ℕ) / 2 + √n) S.Z.O.ε η := by
  have i : S.π.iota = 2 := by rw [oracle]; rfl
  have z : S.π.n0 = n0 := by rw [oracle]; rfl
  obtain ⟨Λ, h⟩ : ∃ Λ : Second S.π, Λ.T0 = 2 ^ (δ'' + 1) - 2 := by rw [oracle]; exact ⟨secondTot K σ A hD h0, rfl⟩
  have := S.extraction_calls Λ nonce run J T claims (fun m => (last m).1) (fun m => (last m).2) hn (by omega) (by omega) (h ▸ called)
    probes digests rows.1 rows.2 fresh (by rwa [i])
  rwa [i] at this
end models
section runs
variable {F Cu Y C Pt ι L Ω M : Type} [AddCommGroup F] [Fintype F] [AddCommGroup Y] [Fintype Y] [Fintype C] [Fintype Cu] [Fintype ι]
  [Fintype Ω] [Fintype M] {π : Pic F Cu Y C Pt} {cl : Cu → ι} {out : L → Finset ι} {l0 ok}
/-- A run with calls is a run of Theorem 13, and its record holds at most T points. -/
theorem call_runs {μ : Mem M L Pt Cu} {j tq N t n' T v} (run : CallRun π cl out l0 ok (Ω := Ω) M μ j tq N t n' T v) :
    (∃ s, tq ≤ s ∧ Run π cl out l0 ok M μ.log j s N v) ∧ ∀ x, v x ≠ 0 → #(μ.Q x.2.2) + #(μ.S x.2.2) ≤ T := by
  induction run with
  | start m0 => exact ⟨⟨0, le_rfl, .start m0⟩, by simp⟩
  | query O k _ _ rd iso keep w _ ih =>
    obtain ⟨⟨s, a, r⟩, c⟩ := ih
    refine ⟨⟨_, by linarith, r.step O k rd iso (fun f m' m z => (keep f m' m z).1) w⟩, fun x z => ?_⟩
    obtain ⟨y, p, q⟩ := mulVec_ne z
    obtain ⟨-, -, f, g⟩ := π.hat_ne rd p
    rw [(keep f _ _ g).2.1, (keep f _ _ g).2.2]; exact c y q
  | @call _ _ _ _ μ _ _ _ _ _ _ _ _ O J S _ _ k _ _ rd iso keep w hp ih =>
    obtain ⟨⟨s, a, r⟩, c⟩ := ih
    refine ⟨⟨_, a.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)), r.step O k rd iso (fun f m' m z => (keep f m' m z).1) w⟩,
      fun x z => ?_⟩
    obtain ⟨y, p, q⟩ := mulVec_ne z
    obtain ⟨-, -, f, g⟩ := π.hat_ne rd p
    have := c y q; have := hp y.2.2; have := card_union_le (μ.Q y.2.2) (J y.2.2); have := card_union_le (μ.S y.2.2) (S y.2.2)
    rw [(keep f _ _ g).2.1, (keep f _ _ g).2.2]; omega
  | sim q k _ o ih =>
    obtain ⟨⟨s, a, r⟩, c⟩ := ih
    refine ⟨⟨s, a, r.sim q k o⟩, fun ⟨_, _, _, _, _⟩ z => ?_⟩
    simp only [prog] at z
    split_ifs at z
    exacts [c _ (mul_ne_zero_iff.1 z).2, absurd rfl z]
/-- Every run of Theorem 13 is a run with no calls. -/
theorem runs_call {log : M → L} {j s N v} (run : Run π cl out l0 ok (Ω := Ω) M log j s N v) :
    ∃ t n', n' ≤ j ∧ CallRun π cl out l0 ok M ⟨log, fun _ => ∅, fun _ => ∅⟩ j s N t n' 0 v := by
  induction run with
  | start m0 => exact ⟨0, 0, le_rfl, .start m0⟩
  | step O k _ rd iso keep w ih =>
    obtain ⟨t, n', a, r⟩ := ih
    exact ⟨_, _, Nat.add_le_add_right a k, r.query O k k rd iso (fun f m' m z => ⟨keep f m' m z, rfl, rfl⟩) w
      fun m => (Nat.le_add_right _ _).trans (w m)⟩
  | sim q k _ o ih =>
    obtain ⟨t, n', a, r⟩ := ih
    exact ⟨_, _, a.trans (Nat.le_add_right _ k), r.sim q k o⟩
end runs
/-- The call that copies the values of f at points named by the memory is such a call. -/
theorem copying_call {F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C M Ω : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y]
    [Module F Y] [Fintype Y] [PartialOrder Ty] [Fintype Blk] [DecidableEq Blk] [Fintype C] [Fintype W] [Fintype Cu] [Fintype Pt]
    [Fintype (Φ →ₗ[F] Y)] [Fintype M] [Fintype Ω] (S : Sys F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C) {ok μ j tq N' t n' T' v k p}
    (run : CallRun S.π S.cl S.out ∅ ok (Ω := Ω) M μ j tq N' t n' T' v) (J T)
    (h : ∀ m, S.π.weight S.cl (S.out (μ.log m)) (J m) (T m) ≤ k ∧ #(J m) + #(T m) ≤ p) :
    CallRun S.π S.cl S.out ∅ ok _ ⟨fun m => μ.log m.1, fun m => μ.Q m.1 ∪ J m.1, fun m => μ.S m.1 ∪ T m.1⟩ (j + k) tq N' t n' (T' + p)
      (S.π.hat (S.call J T) *ᵥ v) :=
  run.call _ k p (S.call_reads J T) (S.call_iso J T) (fun f m' m z => by rw [S.call_ne z]; exact ⟨rfl, rfl, rfl⟩) (fun m => (h m).1)
    fun m => (h m).2
/-- The one-curve protocol meets the hypotheses. With 2^60 called points beside 2^40 queries and 2^30 simulations, extraction fails
with probability at most 2^-20. -/
theorem curve_calls {K : Type} [Field K] [Fintype K] (A : CurveInstance.Par K) (hK : Fintype.card K = 2 ^ 128) {M : Type} [Fintype M]
    {κ j N k0 t n' T' p : ℕ} {tq μ v}
    (run : CallRun (proto K) (curveSys A).cl (curveSys A).out ∅ ((curveSys A).ok (κ := κ) id) M μ j tq N t n' T' v) (J T claims)
    (last : ∀ m, (proto K).weight (curveSys A).cl ((curveSys A).out (μ.log m)) (J m) (T m) ≤ k0 ∧ #(J m) + #(T m) ≤ p)
    (hn : j + k0 ≤ 2 ^ 60) (hT : T' + p ≤ 2 ^ 60) (ht : tq + √(t * n') / 2 ≤ 2 ^ 40) (hN : N ≤ 2 ^ 30) :
    (curveSys A).risk μ.log J T claims (2 ^ 60) v ≤ 1 / 2 ^ 20 := QueryPcd.curve_calls A hK run J T claims last hn hT ht hN
/-- Profile P1 with 2^62 queries on the cube beside 2^77 called points. The bound is below 1/2, and that of Theorem 13 for 2^70
calls made one at a time is not below 1. The prototype's degree has room for these numbers. They cover 2^46 mergeable and 2^46 final
proofs, each made and verified, with 198 times the mean of its tries and its points off the cube counted twice. -/
theorem calls_P1 {u u' N k0 : ℕ} (hu : u ≤ 2 ^ 23) (hu' : u' ≤ 2 ^ 23) (hN : N ≤ 2 ^ 46) (hk : k0 ≤ 2 ^ 71) :
    bound 2 u u' (2 ^ 77) N k0 (2 ^ 62 + √(2 ^ 62 * 0) / 2 + √(2 ^ 77) / 2 + √(2 ^ 77)) (1 / 2 ^ 128) (1 / 2 ^ 256) < 1 / 2 ∧
    1 ≤ bound 2 u u' (2 ^ 77) N k0 (2 ^ 70) (1 / 2 ^ 128) (1 / 2 ^ 256) ∧
    1312 + 2 * 87 + 23 + 85 ≤ 2048 ∧ 2 * (2 ^ 77 + 2 ^ 71) < 2 ^ 87 ∧ 2 ^ 77 ≤ 2 ^ (85 + 1) - 2 ∧
    2 ^ 62 + 2 ^ 46 * ((11703395 + 197 * 1898025 + 5738522 + 1326) + (31570541 + 197 * 6160713 + 5738522 + 2092)) ≤ 2 ^ 77 := by
  have a : √((2 : ℝ) ^ 77) ≤ 2 ^ 39 := rt (by positivity) (by norm_num)
  refine ⟨((bound_mono (t' := 2 ^ 62 + 2 ^ 40) (by positivity) (by positivity) hu hu' hN hk (by
    rw [mul_zero, Real.sqrt_zero]
    refine le_trans (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right a zero_le_two)) a) (by norm_num)) le_rfl).trans (bound_le (a := 1 / 2 ^ 89) (b := 1 / 2 ^ 64)
    (c := 1 / 2 ^ 12) (d := 1 / 2 ^ 50) (e := 1 / 2 ^ 76) (s := 0.51) (by positivity) (by norm_num) (rt (by positivity) (by norm_num))
    (rt (by positivity) (by norm_num)) (rt (by positivity) (by norm_num)) (rt (by positivity) (by norm_num))
    (rt (by positivity) (by norm_num)) (by norm_num))).trans_lt (by norm_num), ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have e : (1 : ℝ) ≤ 2 ^ 70 * √(1 / 2 ^ 128) := by
    have : (1 : ℝ) / 2 ^ 64 ≤ √(1 / 2 ^ 128) := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  refine one_le_pow₀ (le_add_of_nonneg_of_le (by positivity) (Real.le_sqrt_of_sq_le ?_))
  unfold kappa
  refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ (by positivity)) (by positivity)
  refine le_trans (by norm_num) (mul_le_mul_of_nonneg_left (one_le_pow₀ ?_) (by norm_num : (0 : ℝ) ≤ 4))
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg e (by positivity)) (by positivity)) (by positivity)
end QueryPcdResults
#print axioms QueryPcdResults.calls_individual
#print axioms QueryPcdResults.calls_total
#print axioms QueryPcdResults.call_runs
#print axioms QueryPcdResults.runs_call
#print axioms QueryPcdResults.copying_call
#print axioms QueryPcdResults.curve_calls
#print axioms QueryPcdResults.calls_P1
