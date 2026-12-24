import Sylvanite.Proof.Impl.ReduceChainCost
import Sylvanite.Proof.Impl.ReduceForgerSuite
import Sylvanite.Proof.Impl.ReduceVictimSim
import Sylvanite.Proof.Math.Cost.Chain
import Sylvanite.Proof.Math.Final.Secure
/-!
Parts for the timed claims: the `Prices` of single steps, the `Parts` the layers supply, and lemmas such as
`Parts.cross` from the typed forger to the timed one.
-/
open ENNReal Aeneas Aeneas.Std sylvanite_core sylvanite_reduce
namespace Sylvanite.Impl.Chain
open Cost Final Final.Model Scheme
open Seeding (WOQ WOR WForgery wireOmuAdv)
open Sylvanite.Comp hiding pure

/-- Bounds on single steps. -/
structure Prices where
  cache : Cache.Nums
  (cs ch cb ce : ℕ → ℕ)
  E : ℕ
  forger : Forger.Nums
  victim : Victim.Nums
  (c₀ c₁ cH cE cV : ℕ)

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) (cx : params_ctx.Ctx) (id : U8)
  (conf : ℕ → ℕ → omu.Conf) (K : ℕ) (π : Prices)

structure Parts where
  short : T.Short
  eps : T.ε ≤ (2 ^ 16 : ℕ) * (2 ^ 256)⁻¹
  loss : 1 ≤ K
  hyp : CacheHyp T
  core : Cache.Core T cx
  cache : Cache.Steps core π.cache
  ground : Guess.Ground id T.strS.fresh
  tidy : Guess.TidyServers T.strS.fresh
  guess : ∀ col, Guess.Priced id col π.cs π.ch π.cb π.ce
  each : ∀ k, π.ce k ≤ π.E
  (code code' : ClientCode cx T.strS T.strL T.strX T.strE T.ε)
  forger : ∀ u, Forger.StepBounds code u π.forger
  victim : Victim.Steps code' π.victim
  base : ∀ {A : Forger (C.suite N)} {t qH qE qV l U}, Limits (S := C.suite N) encD A t qH qE qV l →
    qH + 2 ^ 9 * qE + qV + 3 ≤ U →
    wireOmuAdv T.W T.β (eraseW (settled A)) ≤ K * (machines (N := N) id cx conf).solves A
      + K * U / 2 ^ num(level) + K * U ^ 2 / 2 ^ num(digestBits - 5) + 1 / 2 ^ 200 ∧
    (machines (N := N) id cx conf).Run A (t + π.c₀ + π.c₁ * l + π.cH * qH + π.cE * qE + π.cV * qV) qE qV
  fair : ∀ {A : Forger (C.suite N)}, (∀ pk, Words isTick (A pk)) → (machines (N := N) id cx conf).Fair A

theorem u128_val {i} (h : i < 2 ^ 128) : (u128 i).val = i := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h)

theorem run_mono {Z Leak} {M : Machines Z Leak} {F t t' e e' v v'} (h : M.Run F t e v) (a : t ≤ t')
    (b : e ≤ e') (c : v ≤ v') : M.Run F t' e' v' :=
  ⟨fun i A y => (h.1 i A y).mono a fun _ x => x, fun i A y => (h.2.1 i A y).mono a fun _ x => x,
    h.2.2.1.mono a fun _ x => x, h.2.2.2.mono (by gcongr)⟩

theorem slack {a : ℕ → ℝ≥0∞} {K u U U₀ q : ℕ} (hK : 1 ≤ K) (hu : 0 < u) (hU : U₀ + q ≤ U) {x ε : ℝ≥0∞}
    (hx : x ≤ 16 * tau U) (hε : ε ≤ (2 ^ 16 : ℕ) * (2 ^ 256)⁻¹) :
    ∑ i ∈ Finset.range u, (K * a i + K * U₀ / 2 ^ num(level) + K * U₀ ^ 2 / 2 ^ num(digestBits - 5) + 1 / 2 ^ 200) + (32 * q : ℕ) * ε + x ≤
      ∑ i ∈ Finset.range u, (K * (a i + U / 2 ^ num(level) + U ^ 2 / 2 ^ num(digestBits - 5)) + U ^ 2 / 2 ^ num(digestBits - 4) + 1 / 2 ^ 200) := by
  have e1 : (32 * q : ℕ) * ε ≤ K * (q / 2 ^ num(level) : ℝ≥0∞) := by
    refine le_trans ?_ (le_mul_of_one_le_left' (by exact_mod_cast hK))
    rw [div_eq_mul_inv, Nat.cast_mul, mul_comm ((32 : ℕ) : ℝ≥0∞), mul_assoc]
    gcongr
    refine (mul_le_mul_right hε _).trans ?_
    rw [inv_two_pow 256 num(digestBits - 256) rfl, inv_two_pow num(level) num(digestBits - level) rfl, ← mul_assoc, ← mul_assoc]
    gcongr
    exact_mod_cast (by norm_num : 32 * 2 ^ 16 * 2 ^ num(digestBits - 256) ≤ 2 ^ num(digestBits - level))
  have s := tau_shift U 4 (by omega)
  norm_num only at s
  have k : ∀ i, K * a i + K * U₀ / 2 ^ num(level) + K * U₀ ^ 2 / 2 ^ num(digestBits - 5) + 1 / 2 ^ 200 + ((32 * q : ℕ) * ε + x) ≤
      K * (a i + U / 2 ^ num(level) + U ^ 2 / 2 ^ num(digestBits - 5)) + U ^ 2 / 2 ^ num(digestBits - 4) + 1 / 2 ^ 200 := fun i => by
    have b : (U₀ : ℝ≥0∞) / 2 ^ num(level) + q / 2 ^ num(level) ≤ U / 2 ^ num(level) := by
      rw [ENNReal.div_add_div_same]; gcongr; exact_mod_cast hU
    have c : U₀ ≤ U := by omega
    calc _ ≤ K * a i + K * U₀ / 2 ^ num(level) + K * U ^ 2 / 2 ^ num(digestBits - 5) + 1 / 2 ^ 200 + (K * (q / 2 ^ num(level)) + 16 * tau U) := by
          gcongr
      _ = K * (a i + (U₀ / 2 ^ num(level) + q / 2 ^ num(level)) + U ^ 2 / 2 ^ num(digestBits - 5)) + 16 * tau U + 1 / 2 ^ 200 := by
          rw [mul_div_assoc, mul_div_assoc]; ring
      _ ≤ _ := by rw [s]; gcongr
  obtain ⟨u, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ, add_assoc, add_assoc]
  exact add_le_add (Finset.sum_le_sum fun i _ => le_self_add.trans (k i)) (k u)

variable {T cx id conf K π} (p : Parts T cx id conf K π)
include p

omit p in
theorem oneKey_words {i} {A : timed.Adv Srv (Srv.Ans ℕ) (Option Forgery)} (h : Words isTick A) (pk) :
    Words isTick (oneKey (N := N) id cx i A pk) :=
  Layer.run_words _ (layerEnv_paid ..) (fun _ => Layer.run_words _ (layerEnv_paid ..) (fun _ => h) _) _

omit p in
theorem work_le (n : Count) : n.work ≤ strings n := by
  simp only [Count.work, strings]; omega

omit p in
theorem fresh_untimed (A : timed.Adv Srv (Srv.Ans ℕ) Forgery) :
    T.strS.fresh.omuAdv (untimed A) ≤ T.strS.fresh.omuAdv ((·.getD (0, [], [])) <$> some <$> A) := by
  rw [← omuAdv_timedOf, Functor.map_map]
  simpa using omuAdv_le T.strS.fresh (A := timedOf (untimed A)) (A' := A) (good := fun _ _ _ => True) (ε := 0)
    (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩)
    fun H => by rw [fix_untimed]; exact Sim.refl _ _

omit p in
theorem padded_refl {α} (A : T.model.Adv Srv (Srv.Ans ℕ) α) : Padded A A := by
  simpa using padded_map id A

omit p in
theorem padded_typed {α β} {A : Rom.Adv Srv (Srv.Ans ℕ) α} {B : Rom.Adv Srv (Srv.Ans ℕ) β} (h : Padded A B) :
    Padded (typedAdv T.β.lower A) (typedAdv T.β.lower B) := by
  induction h with
  | pure a b => exact .pure ..
  | query q _ ih =>
    rcases q with (e | b) | q
    exacts [e.elim, .query _ ih, .query _ ih]
  | sample q _ ih => exact .sample q ih
  | extra i t x y _ ih => exact .extra i t x y ih

/-- From the typed forger of the games to the forger on the timed adversary. -/
theorem Parts.cross {α β} {B : T.model.Adv Srv (Srv.Ans ℕ) β} {A : timed.Adv Srv (Srv.Ans ℕ) α}
    (h : Padded B (typedAdv T.β.lower (untimed A))) (u) :
    T.sch.fresh.omuAdv (T.sch.forger T.lst T.sim (echo T.W T.Good) u B) ≤
      T.strS.fresh.omuAdv (T.strS.forger T.strL T.strX T.strE u (some <$> A)) := by
  refine (h.omuAdv T.pointwise _ u).trans ?_
  simpa using Setting.cross p.short (ε := 0) (Ψ := fun _ _ => True) (B := typedAdv T.β.lower (untimed A))
    (B' := some <$> A) (fun H => by
      rw [fixT_typed, fixP_untimed, show fixP two H (some <$> A) = some <$> fixP two H A from subst_map ..]
      exact Sim.map_right ((Sim.refl _ _).mono (fun _ _ _ => trivial) le_rfl)) u

end Sylvanite.Impl.Chain
