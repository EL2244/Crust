import Fips204.Witness.Positive
import Fips204.Proof.LatticesQuantum
import Fips204.Proof.Sizes
/-! # The premises of the claims on quantum forgers can be met, and some lower limit on SampleInBall is needed -/
noncomputable section
namespace Fips204.Witness
open Common Derived Keccak Classical Common.Threshold.Witness Quantum

/-- One slot over two inputs, with a register for an answer of H. -/
abbrev slot : Regs := { X := Fin 2, V := Long, W := Unit, K := 1 }
/-- A forger that starts in a superposition of its two inputs with amplitudes 3/5 and 4/5. It asks for a signature on the empty
message, calls H at two strings in one layer, calls H once classically, and hands in the signature s on a published message. -/
def asking (s : Bytes) : RealAttacker :=
  ⟨slot, fun z => if z = (0, 0, ()) then 3 / 5 else if z = (1, 0, ()) then 4 / 5 else 0, fun _ => .ask (.inr []) fun _ =>
    .layer {0} (fun x => .ask (.inl [x.castLE (by decide)]) .ret) (.ask (.inl []) fun _ => .ret (0 :: 0 :: sign65.msg, s))⟩
/-- At the bounds (256, 481, 336, 1,000) this forger meets the premises of FromLatticesQuantum with each count at 1, and with
no count at 0. With G = SHAKE128 and a published signature for s, its chance is positive in all four games. It reads neither
its layer nor the signature that it gets. -/
def QuantumMet : Prop := ∃ s, let 𝒜 := asking s; let b : Bound := ⟨256, 481, 336, 1000⟩
  b.Admitted ∧ Counts 𝒜 1 1 1 1 1 ∧
  (¬ Counts 𝒜 1 0 1 1 1 ∧ ¬ Counts 𝒜 1 1 0 1 1 ∧ ¬ Counts 𝒜 1 1 1 0 1 ∧ ¬ Counts 𝒜 1 1 1 1 0) ∧
  ∀ strong full, 0 < realChance strong full shake128 b 𝒜.shadow
/-- With 120 bytes for SampleInBall, which the premises of Derived admit and Appendix C does not, both losses pass 1 at 2^128
classical calls. -/
def LowerLimit : Prop := ∀ G N, let b : Bound := ⟨120, 481, 298, 814⟩
  matrixFails G b + 1 ≤ loss G b (2 ^ 128) N b.tries ∧ matrixFails G b + 1 ≤ inner G b 0 0 (2 ^ 128) N

theorem asking_counts (s : Bytes) : Counts (asking s) 1 1 1 1 1 := by
  refine ⟨⟨?_, fun _ => ⟨Nat.zero_le _, fun _ => ⟨fun x => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, le_rfl,
    fun _ => trivial⟩⟩⟩, fun _ => ⟨le_rfl, fun _ => calls_bind_add (a := 0) (b := 0)
      (Law.calls_mono (calls_every (j := 0) fun _ => ⟨le_rfl, fun _ => trivial⟩) (by simp)) fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
  have ne : ((0, 0, ()) : slot.Basis) ≠ (1, 0, ()) := fun e => absurd (congrFun (congrArg Prod.fst e) 0) (by decide)
  show ∑ z : slot.Basis, ‖if z = (0, 0, ()) then (3 / 5 : ℂ) else if z = (1, 0, ()) then 4 / 5 else 0‖ ^ 2 = 1
  rw [Finset.sum_eq_add (0, 0, ()) (1, 0, ()) ne (fun z _ h => by simp [h.1, h.2]) (by simp) (by simp), if_pos rfl,
    if_neg ne.symm, if_pos rfl]
  norm_num
/-- A program that asks for signatures on the empty message alone and always returns a. -/
theorem reach {α : Type} (Γ : SigScheme Bytes fun _ => Long) (sk : Γ.SK) (T : Bytes → Long) (a : α)
    (p : Prog (Bytes ⊕ Bytes) (Two (fun _ => Long) fun _ => Option Γ.Sig) α) (hp : Leaves (· = a) p)
    (hq : Law.Calls (· matches .inr (_ :: _)) p 0) (log) (hl : ∀ e ∈ log, e.1 = []) :
    ∀ r ∈ (fixed T (p.serve (Γ.oracle sk) log)).support, r.1 = a ∧ ∀ e ∈ r.2, e.1 = [] := by
  induction p generalizing log with
  | ret b =>
    intro r hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨hp, hl⟩
  | draw l k ih =>
    intro r hr
    obtain ⟨c, hc, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih c (hp c) (hq c hc) log hl r hr
  | ask x k ih =>
    intro r hr
    rcases x with y | _ | ⟨c, m⟩
    · exact ih (T y) (hp _) (hq.2 _) log hl r hr
    · rw [Prog.serve, Common.fixed_bind'] at hr
      obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      rw [SigScheme.oracle, fixed_map] at hu
      obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
      exact ih v (hp _) (hq.2 _) _ (fun e he => (List.mem_cons.1 he).elim (fun h => by rw [h]) (hl e)) r hr
    · exact absurd hq.1 (by simp)
theorem quantumMet : QuantumMet := by
  obtain ⟨pk, sk, s, hk, -, -, hv⟩ := SignCase.holds (.inr (.inl rfl)) sign65_check
  have c := asking_counts s
  refine ⟨s, Sizes.admits.2.1, c, ⟨fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩, fun strong full => ?_⟩
  · exact absurd ((u.1.2 default).2 none).2.1 (Nat.not_succ_le_zero 0)
  · exact absurd ((u.1.2 default).2 none).2.2.1 (by simp)
  · exact absurd ((u.1.2 default).2 none).2.2.2.1 (by simp)
  · exact absurd (u.2 default).1 (by simp)
  have le : Bound.least.Le ⟨256, 481, 336, 1000⟩ := Sizes.admits.2.1.1
  rw [realChance_eq, game0, forge_eq strong (scheme0 full shake128 _) env0 (asking s).shadow, Env.Pr]
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  rw [← PMF.mem_support_iff, env0, Ladder.law_random]
  refine support_lazy _ realTable (fun _ => PMF.mem_support_uniformOfFintype _) _ _ (fun _ _ h => by cases h) ?_
  rw [← fixed_standard]
  have hx : List.ofFn (fun i : Fin 32 => sign65.seed.getD i 0) = sign65.seed := by decide
  have hkg : keyGenInternal ml65 (xofOf realTable shake128) ⟨256, 481, 336, 1000⟩
      (List.ofFn fun i : Fin 32 => sign65.seed.getD i 0) = some (pk, sk) := by
    rw [hx, near_keyGen near_real (by decide)]; exact keyGenInternal_keeps _ _ _ le _ hk
  have hvi : verifyInternal ml65 (xofOf realTable shake128) ⟨256, 481, 336, 1000⟩ pk (0 :: 0 :: sign65.msg) s = some true := by
    rw [near_verify near_real (by decide) (by decide)]
    refine verifyInternal_keeps _ _ _ _ _ le _ ?_
    simp only [verify, List.length_nil] at hv
    show verifyInternal ml65 real Bound.least pk (integerToBytes 0 1 ++ (integerToBytes 0 1 ++ sign65.msg)) s = some true
    simpa using hv
  let Γ := standard full shake128 ⟨256, 481, 336, 1000⟩ realTable
  let k : Γ.PK × Γ.SK := ((pk, if full then (skDecode ml65 sk).t0 else Vector.replicate 6 (Vector.replicate 256 0)), sk)
  have key : k ∈ (fixed realTable Γ.keygen).support := (PMF.mem_support_bind_iff _ _ _).2
    ⟨fun i : Fin 32 => sign65.seed.getD i 0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff _ _).2 (by
      simp only [k, hkg, Option.getD_some]; rfl)⟩
  obtain ⟨⟨a, log⟩, hr⟩ := (fixed realTable (((asking s).shadow k.1).serve (Γ.oracle sk) [])).support_nonempty
  obtain ⟨rfl, hl⟩ := reach Γ sk realTable (0 :: 0 :: sign65.msg, s) ((asking s).shadow k.1)
    (fun _ => Live.bind_iff.2 (Live.all _ fun _ (_ : Long) => rfl)) ⟨le_rfl, fun _ => calls_bind_add (a := 0) (b := 0)
      (Law.calls_mono (calls_every (j := 0) fun _ => ⟨le_rfl, fun _ => trivial⟩) (by simp)) fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    [] (fun _ h => nomatch h) _ hr
  unfold forgeProg
  rw [fixed_bind]
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨k, key, ?_⟩
  rw [fixed_bind]
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨_, hr, (PMF.mem_support_pure_iff _ _).2 (eq_true ⟨hvi, ?_⟩).symm⟩
  cases strong
  · exact fun h => by obtain ⟨e, he, h⟩ := List.mem_map.1 h; exact absurd ((hl e he).symm.trans h) (by simp)
  · exact fun h => absurd (hl _ h) (by simp)

theorem ball_120 : 256 ^ 112 ≤ misses 256 (255 - ·) 112 207 49 * 2 ^ 128 := by rw [Count.misses_fast]; decide +kernel
theorem passes {G b} {h N : ℕ} (f : 1 ≤ h * ballFails b) :
    matrixFails G b + 1 ≤ loss G b h N b.tries ∧ matrixFails G b + 1 ≤ inner G b 0 0 h N := by
  have b0 : 0 ≤ ballFails b := ENNReal.toReal_nonneg
  have k0 : 0 ≤ keyFails b := ENNReal.toReal_nonneg
  have a : (0 : ℝ) ≤ N ^ 2 / 2 ^ 256 := by positivity
  constructor
  · have u : (0 : ℝ) ≤ (N * b.tries + 1) * ballFails b := by positivity
    have v : (0 : ℝ) ≤ (h + N + 1) * (2 / 2 ^ 256 + (11 + N) / 2 ^ 512) := by positivity
    have e : ((N : ℝ) * b.tries + h + 1) * ballFails b = (N * b.tries + 1) * ballFails b + h * ballFails b := by ring
    rw [loss, e]
    generalize ((h : ℝ) + N + 1) * (2 / 2 ^ 256 + (11 + N) / 2 ^ 512) = x at v
    generalize (N : ℝ) ^ 2 / 2 ^ 256 = y at a
    linarith
  · have u : (0 : ℝ) ≤ (N * (2 * b.tries + 1) + 5) * ballFails b := by positivity
    have v : (0 : ℝ) ≤ (N + 2 + h) * (1 / 2 ^ 256 + (N + 1) / 2 ^ 512) := by positivity
    have w : (0 : ℝ) ≤ (N + 1) * N / 2 ^ 512 := by positivity
    rw [inner, Nat.cast_zero, zero_mul, zero_mul, Real.sqrt_zero, mul_zero, add_zero, Real.sq_sqrt (by positivity),
      add_mul _ (h : ℝ) (ballFails b)]
    generalize ((N : ℝ) + 2 + h) * (1 / 2 ^ 256 + (N + 1) / 2 ^ 512) = x at v
    generalize (N : ℝ) ^ 2 / 2 ^ 256 = y at a
    generalize ((N : ℝ) + 1) * N / 2 ^ 512 = z at w
    linarith
theorem lowerLimit : LowerLimit := by
  intro G N b
  have e : ballFails b = (misses 256 (255 - ·) 112 207 49 : ℝ) / (256 : ℕ) ^ 112 := by
    rw [ballFails_eq, (Count.ballExact ml65 (.inr (.inl rfl)) b 1024 [] (by decide) (by decide)).1, missRate, ENNReal.toReal_div,
      ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_natCast, show b.ball - 8 = 112 from rfl,
      show 256 - ml65.tau = 207 from rfl, show ml65.tau = 49 from rfl]
  refine passes ?_
  rw [e, ← mul_div_assoc, one_le_div (by positivity), mul_comm, ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le]
  exact ball_120
end Fips204.Witness
