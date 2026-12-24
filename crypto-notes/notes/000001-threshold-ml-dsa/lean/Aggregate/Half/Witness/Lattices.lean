import Aggregate.Half.Proof.Lattices
import Aggregate.Half.Proof.Relax
import Fips204.Witness.Main
open Aggregate.Half.Proof

/-! # Controls: a published signature meets the premises of `Solves`, and the game on the oracle can be won -/

namespace Aggregate.Half
open Fips204 Common

attribute [local irreducible] Fips204.sampleInBall in
theorem met_of {b pk M sig} (hb : b.ball ≤ 256) (hv : verifyInternal ml65 real b pk M sig = some true) : Met := by
  obtain ⟨h, e, A, hA, c, hc, r⟩ := relaxes b pk M sig (by omega) hv
  refine ⟨b, pk, M, (_, _), _, A, hA, Ladder.high_scaleUp _, ?_, r⟩
  unfold verifyInternal verifyMu at hv
  split at hv
  · cases hv
  generalize sigDecode ml65 sig = s at hv e hc ⊢
  obtain ⟨ct, z, _ | h'⟩ := s
  · cases e
  cases e
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, decide_eq_true_eq] at hv
  obtain ⟨A', hA', c', hc', -, hct⟩ := hv
  obtain rfl := Option.some.inj (hA'.symm.trans hA)
  obtain rfl := Option.some.inj (hc'.symm.trans hc)
  have k : Fips204.sampleInBall ml65 real ⟨256, 0, 0, 0⟩ ct = some c' :=
    sampleInBall_keeps ct ⟨b.ball, 0, 0, 0⟩ ⟨256, 0, 0, 0⟩ ⟨hb, le_rfl, le_rfl, le_rfl⟩ c' (by simpa only [sampleInBall_fold] using hc')
  exact Option.isSome_iff_exists.2 ⟨c', hct ▸ k⟩
theorem met : Met := by
  obtain ⟨pk, sk, s, -, -, -, h⟩ := Fips204.Witness.signs_published.2.1
  rw [Fips204.verify, if_neg (by simp)] at h
  obtain ⟨v, h1, h2⟩ := Option.map_eq_some_iff.1 h
  cases h2
  exact met_of (by decide +kernel) h1

section
open Common.Threshold.Witness Fips204.Witness Fips204.Derived Fips204.Keccak
set_option maxRecDepth 10000
attribute [local irreducible] Fips204.sampleInBall in
theorem relaxes_near (b : Bound) (hb : b.ball ≤ 1024) (pk M sig : Bytes)
    (hv : verifyInternal ml65 real b pk M sig = some true) : ∃ w z, RelaxedAt (xofOf realTable shake128) pk M w z := by
  obtain ⟨h, hh, A, hA, c, hc, hr⟩ := relaxes b pk M sig (by omega) hv
  obtain ⟨a1, a2, a3, c', hc', rest⟩ := hr
  rw [expandAt_G] at rest
  refine ⟨_, _, (relaxedAt_iff _ pk M (_, _)).2 ⟨a1, a2, a3, c', ?_, rest⟩⟩
  rw [near_h near_real (by norm_num), near_h near_real (by norm_num), near_h near_real (by norm_num)]
  unfold verifyInternal verifyMu at hv
  split at hv
  · cases hv
  dsimp only at hv hh hA hc hc' ⊢
  generalize sigDecode ml65 sig = s at hv hh hc hc' ⊢
  obtain ⟨ct, z, _ | h'⟩ := s
  · cases hv
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, decide_eq_true_eq] at hv
  obtain ⟨A', hA', c'', hc'', hz, hct⟩ := hv
  obtain rfl : h' = h := Option.some.inj hh
  obtain rfl : A' = A := Option.some.inj (hA'.symm.trans hA)
  obtain rfl : c'' = c := Option.some.inj (hc''.symm.trans hc)
  have e1 := challenge_of (by omega) hc''
  rw [hct] at e1
  obtain rfl : c'' = c' := Option.some.inj (e1.symm.trans hc')
  rw [hct] at hc''
  refine sampleInBall_keeps _ ⟨b.ball, 0, 0, 0⟩ ⟨1032, 0, 0, 0⟩ ⟨by show b.ball ≤ 1032; omega, le_rfl, le_rfl, le_rfl⟩ _ ?_
  show Fips204.sampleInBall ml65 (xofOf realTable shake128) ⟨b.ball, 0, 0, 0⟩ _ = _
  rw [near_ball (b := ⟨b.ball, 0, 0, 0⟩) near_real hb]
  have key (y : Bytes) : Fips204.sampleInBall ml65 real ⟨b.ball, 0, 0, 0⟩ y = Fips204.sampleInBall ml65 real b y := by
    rw [sampleInBall_fold, sampleInBall_fold]
  exact (key _).trans hc''

theorem winnable : Winnable := by
  obtain ⟨pk, sk, s, hk, -, -, hv⟩ := SignCase.holds (.inr (.inl rfl)) sign65_check
  have hvi : verifyInternal ml65 real Bound.least pk
      (integerToBytes 0 1 ++ integerToBytes 0 1 ++ [] ++ sign65.msg) s = some true := by
    simp only [Fips204.verify, List.length_nil] at hv
    simpa using hv
  obtain ⟨w, z, hr⟩ := relaxes_near _ (by decide) _ _ _ hvi
  generalize integerToBytes 0 1 ++ integerToBytes 0 1 ++ [] ++ sign65.msg = M at hr
  refine ⟨fun _ => pure (M, w, z), fun _ => ⟨trivial, trivial⟩, ?_⟩
  rw [oracle_eq, Env.Pr]
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  rw [← PMF.mem_support_iff, env0, Ladder.law_random]
  refine support_lazy _ realTable (fun _ => PMF.mem_support_uniformOfFintype _) _ _ (fun _ _ h => by cases h) ?_
  have hx : List.ofFn (fun i : Fin 32 => sign65.seed.getD i 0) = sign65.seed := by decide
  have hkg : keyGenInternal ml65 (xofOf realTable shake128) Bound.least
      (List.ofFn fun i : Fin 32 => sign65.seed.getD i 0) = some (pk, sk) := by
    rw [hx, near_keyGen near_real (by decide)]; exact hk
  have e := fixed_told (G := real.G) (b := Bound.least) (B := fun _ => pure (M, w, z)) realTable
  rw [PMF.mem_support_iff]
  intro h0
  rw [h0, ENNReal.toReal_zero] at e
  have e' := (Env.Pr_fixed ..).symm.trans e
  rw [ENNReal.toReal_eq_zero_iff] at e'
  refine e'.elim (fun e' => ?_) (PMF.apply_ne_top _ _)
  revert e'
  rw [imp_false, ← Ne, ← PMF.mem_support_iff]
  refine (fixed_bind ..).symm ▸ ?_
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨(pk, sk), ?_, ?_⟩
  · refine (fixed_map ..).symm ▸ ?_
    refine (PMF.mem_support_map_iff _ _ _).2 ⟨fun i : Fin 32 => sign65.seed.getD i 0, ?_, ?_⟩
    · exact (PMF.mem_support_bind_iff _ _ _).2 ⟨_, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff _ _).2 rfl⟩
    · exact congrArg (·.getD ([], [])) hkg
  · exact (PMF.mem_support_pure_iff _ _).2 (eq_true ⟨hr, List.not_mem_nil⟩).symm
end

end Aggregate.Half
