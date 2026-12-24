import Fips204.Witness.Run.Sign65
import Fips204.Proof.Derived.Lazy
import Common.Ladder.Proof.Law
/-! # The standard's game can be won

A forger that asks nothing and hands in a published signature wins the game of Fips204.Derived whenever the game's seed is
the published one and H agrees with SHAKE256 at the points that KeyGen and Verify read. That has positive chance, so the
chance in Derived is not zero for every forger. -/
noncomputable section
namespace Fips204.Witness
open Common Derived Keccak Classical Common.Threshold.Witness

/-- H's table at SHAKE256: the first 1,024 bytes of each answer. -/
def realTable (y : Bytes) : Long := fun i => shake256 y i

/-! ## Functions that agree on the first 1,024 bytes of each answer -/

section Near
variable {p : Params} {X X' : Xof} {b : Bound}
/-- X and X' agree on G and on the first 1,024 bytes of each answer of H. -/
def Near1024 (X X' : Xof) : Prop := X.G = X'.G ∧ ∀ y (i : ℕ), i < 1024 → X.H y i = X'.H y i

theorem near_h (h : Near1024 X X') {n : ℕ} (hn : n ≤ 1024) (y : Bytes) : X.h y n = X'.h y n := by
  simp only [Xof.h]; exact congrArg _ (funext fun i => h.2 y i (by omega))
theorem near_ball (h : Near1024 X X') (hb : b.ball ≤ 1024) (rho : Bytes) :
    sampleInBall p X b rho = sampleInBall p X' b rho := by
  rw [sampleInBall_fold, sampleInBall_fold, near_h h hb, near_h h (by norm_num : 8 ≤ 1024)]
theorem near_bounded (h : Near1024 X X') (hb : b.bounded ≤ 1024) (rho : Bytes) :
    rejBoundedPoly p X b rho = rejBoundedPoly p X' b rho := by
  simp only [rejBoundedPoly, near_h h hb]
theorem near_expandS (h : Near1024 X X') (hb : b.bounded ≤ 1024) (rho : Bytes) :
    expandS p X b rho = expandS p X' b rho := by
  have e1 : (every fun r : Fin p.l => rejBoundedPoly p X b (rho ++ integerToBytes r 2)) =
      every fun r : Fin p.l => rejBoundedPoly p X' b (rho ++ integerToBytes r 2) :=
    congrArg every (funext fun _ => near_bounded h hb _)
  have e2 : (every fun r : Fin p.k => rejBoundedPoly p X b (rho ++ integerToBytes (r + p.l) 2)) =
      every fun r : Fin p.k => rejBoundedPoly p X' b (rho ++ integerToBytes (r + p.l) 2) :=
    congrArg every (funext fun _ => near_bounded h hb _)
  simp only [expandS, e1, e2]
theorem near_keyGen (h : Near1024 X X') (hb : b.bounded ≤ 1024) (xi : Bytes) :
    keyGenInternal p X b xi = keyGenInternal p X' b xi := by
  simp only [keyGenInternal, near_h h (by norm_num : 128 ≤ 1024), near_h h (by norm_num : 64 ≤ 1024),
    expandA_congr h.1, near_expandS h hb]
theorem near_verify (h : Near1024 X X') (hb : b.ball ≤ 1024) (hl : p.lambda / 4 ≤ 1024) (pk M sig : Bytes) :
    verifyInternal p X b pk M sig = verifyInternal p X' b pk M sig := by
  simp only [verifyInternal, verifyMu, near_h h (by norm_num : 64 ≤ 1024), near_h h hl, expandA_congr h.1, near_ball h hb]
end Near

theorem near_real : Near1024 (xofOf realTable shake128) real :=
  ⟨rfl, fun y i hi => by simp only [xofOf, realTable, dif_pos hi]; rfl⟩

/-! ## Lazy sampling reaches each run at fixed answers -/

theorem support_lazy {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (g : (z : Z) → V z)
    (hg : ∀ z, g z ∈ (ν z).support) (p : Prog Z V α) :
    ∀ T : (z : Z) → Option (V z), (∀ z v, T z = some v → v = g z) → (fixed g p).support ⊆ (lazy ν p T).support := by
  induction p with
  | ret a => intro T _; exact le_rfl
  | draw q k ih =>
    intro T hT a ha
    simp only [fixed, lazy, PMF.mem_support_bind_iff] at ha ⊢
    obtain ⟨c, hc, ha⟩ := ha
    exact ⟨c, hc, ih c T hT ha⟩
  | ask z k ih =>
    intro T hT a ha
    simp only [fixed] at ha
    simp only [lazy]
    cases h : T z with
    | some v =>
      simp only
      rw [hT z v h]
      exact ih _ T hT ha
    | none =>
      simp only [PMF.mem_support_bind_iff]
      refine ⟨g z, hg z, ih _ _ (fun z' v e => ?_) ha⟩
      by_cases hz : z' = z
      · subst hz; simp only [Function.update_self, Option.some.injEq] at e; exact e.symm
      · rw [Function.update_of_ne hz] at e; exact hT z' v e

/-- The forger that hands in the signature s on sign65's message with an empty context, and asks nothing. -/
def published (s : Bytes) : RealForger := fun _ => pure (integerToBytes 0 1 ++ integerToBytes 0 1 ++ [] ++ sign65.msg, s)

theorem wins_at (strong : Bool) {T G b pk sk M s} {xi : Fin 32 → Fin 256}
    (hk : keyGenInternal ml65 (xofOf T G) b (List.ofFn xi) = some (pk, sk))
    (hv : verifyInternal ml65 (xofOf T G) b pk M s = some true) :
    True ∈ (fixed T (forgeProg strong (standard false G b T) fun _ => .ret (M, s))).support := by
  simp [forgeProg, standard, sample, Prog.serve, fixed, -List.ofFn_succ]
  exact ⟨⟨xi, by rw [hk]; exact hv⟩, fun _ => List.not_mem_nil⟩

theorem positive : PositiveChance := by
  intro strong
  obtain ⟨pk, sk, s, hk, -, -, hv⟩ := SignCase.holds (.inr (.inl rfl)) sign65_check
  refine ⟨published s, ?_⟩
  rw [realChance_eq, game0]
  have e := forge_eq strong (scheme0 false shake128 Bound.least) env0 (published s)
  rw [e, Env.Pr]
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  rw [← PMF.mem_support_iff, env0, Ladder.law_random]
  refine support_lazy _ realTable (fun _ => PMF.mem_support_uniformOfFintype _) _ _ (fun _ _ h => by cases h) ?_
  rw [← fixed_standard]
  have hx : List.ofFn (fun i : Fin 32 => sign65.seed.getD i 0) = sign65.seed := by decide
  have hkg : keyGenInternal ml65 (xofOf realTable shake128) Bound.least
      (List.ofFn fun i : Fin 32 => sign65.seed.getD i 0) = some (pk, sk) := by
    rw [hx, near_keyGen near_real (by decide)]; exact hk
  have hvi : verifyInternal ml65 (xofOf realTable shake128) Bound.least pk
      (integerToBytes 0 1 ++ integerToBytes 0 1 ++ [] ++ sign65.msg) s = some true := by
    rw [near_verify near_real (by decide) (by decide)]
    simp only [verify, List.length_nil] at hv
    simpa using hv
  exact wins_at strong hkg hvi

end Fips204.Witness
