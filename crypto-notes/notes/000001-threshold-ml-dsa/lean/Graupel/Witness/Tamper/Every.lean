import Graupel.Witness.Delivery.EveryBlock
import Graupel.Witness.Tamper.Correct
import Graupel.Witness.Tamper.Unique
open Graupel.Proof
/-! # Graupel after a tampered key generation: an evaluator that passes every block and meets the wider premise -/
noncomputable section
namespace Graupel.Tamper.Search
open Classical Finset Common
open Graupel.Luck.Every (shows_nonces tiny bind_all bind_le gamma_le sparse_le trit_le coef_le)
open Graupel.Proof.Two.Actual.Wit (clear gives)
open Graupel.Proof.Up.Sums.Wit (small_le q6_big)
open Graupel.Proof.Plan (each_meets)
open scoped ENNReal
set_option maxRecDepth 100000

/-- The secrets of some short key with the table T, if there is one. -/
def secretsOf (T : Table) : rowsSk.Sec × Pair × Gamma :=
  if h : ∃ κ, Brief κ ∧ κ.table = T then (h.choose.sk, h.choose.s, h.choose.Γ) else 0
theorem secretsOf_eq {κ : Keys} (h : Brief κ) (binds : Binding (κ.table.halvesOk.2.2.1 0)) :
    secretsOf κ.table = (κ.sk, κ.s, κ.Γ) := by
  have ex : ∃ κ', Brief κ' ∧ κ'.table = κ.table := ⟨κ, h, rfl⟩
  obtain ⟨h', same⟩ := ex.choose_spec
  rw [secretsOf, dif_pos ex, sk_whole h h' same.symm binds, s_eq h h' same.symm binds, gamma_eq h h' same.symm binds]
/-- A block holds the secrets read off the table and the streams. The ciphertexts hold the plaintexts in the clear. -/
def searching : Evaluator where
  Block := (rowsSk.Sec × Pair × Gamma) × Streams
  eval T α := (secretsOf T, α)
  passes _ := True
  ctNonce b j := ((shows_nonces b.1.1 b.2).choose j, 0)
  ctValue _ b k c := clear ((rejectionTest (generate (seedOf b.1.1) b.2) k c b.1.2.1 b.1.2.2).1.val / P4)
  ctReject _ b k j := let y := generate (seedOf b.1.1) b.2
    clear ((if window (maskBits y k) j then 0 else 1) / P)
  scaled k m x := (x.val * (m * 2 ^ k) / Q : ℕ)
  scaled_near k m x := ⟨0, by simpa only [q6, Int.cast_zero, add_zero] using Proof.Actual.Wit.cut_near k m x⟩
theorem searching_alike : searching.Alike := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
theorem searching_right {κ : Keys} (h : secretsOf κ.table = (κ.sk, κ.s, κ.Γ)) : searching.Right κ := by
  have block (α) : searching.eval κ.table α = ((κ.sk, κ.s, κ.Γ), α) := congrArg (·, α) h
  refine ⟨fun α k _ => ?_, fun α k c _ _ _ => ?_, searching_alike.products κ⟩
  · have same : (fun j => phase κ.ok (searching.ctNonce ((κ.sk, κ.s, κ.Γ), α) j)) = (shows_nonces κ.sk α).choose :=
      funext fun j => (congrArg _ (zero_mul _)).trans (add_zero _)
    rw [block, same]
    exact (shows_nonces κ.sk α).choose_spec k
  · rw [block, q6]
    refine ⟨gives _ _ ?_ ?_, fun g => gives _ _ ?_ ?_⟩
    · have := small_le (x := -101.49) 102 (by norm_num)
      have := one_div_le_one_div_of_le (by positivity) q6_big
      linarith
    · linarith [small_le (x := -118.55) 119 (by norm_num)]
    · linarith [small_le (x := -123) 123 (by norm_num)]
    · linarith [small_le (x := -123.9) 124 (by norm_num)]

/-- What holds of the dealer's keys, whatever their errors. -/
structure Usual (κ : Keys) : Prop where
  key : (∀ i, |κ.s.1 i| ≤ 4) ∧ ∀ i, |κ.s.2 i| ≤ 4
  gamma : ∀ k, |κ.Γ k| ≤ 2 ^ 30
  sk : ∀ a k, |κ.sk.1 a k| ≤ 1
  ok : ∀ k, |κ.ok k| ≤ 1
  image : κ.table.t = _root_.Common.image κ.table.A κ.s
  binds : Binding (κ.table.halvesOk.2.2.1 0)
theorem unusual : keyGenDist.toOuterMeasure {κ | ¬ Usual κ} ≤ .ofReal (2 ^ (-1000 : ℝ)) := by
  refine le_of_le_of_eq ?_ (add_zero tiny)
  unfold keyGenDist keyGen
  rw [lazy_sample]
  refine bind_all fun ρ _ => ?_
  rw [lazy_sample]
  refine bind_all fun seed _ => ?_
  refine (congrArg (fun p : PMF Keys => p.toOuterMeasure _) (lazy_three Oracle.dist (x := .expandA ρ) (y := .halvesSk seed)
    (z := .halvesOk seed) _ nofun nofun nofun)).trans_le ?_
  refine bind_all fun A _ => bind_all fun a _ => bind_le (fun a' : rowsOk.R => Binding (a'.2.2.1 0)) unbound fun a' _ binds => ?_
  rw [lazy_sample]
  refine bind_all fun s hs => ?_
  have small := Sign.mem_stockKey.1 ((Sign.Wit.given_mem Sign.some_pass s).1 hs).2
  rw [lazy_sample]
  refine bind_all fun Γ hΓ => ?_
  rw [lazy_sample]
  refine bind_all fun g _ => ?_
  rw [lazy_sample]
  refine bind_all fun sk hsk => ?_
  rw [lazy_sample]
  refine bind_all fun ok hok => ?_
  rw [lazy_sample]
  refine bind_all fun b _ => ?_
  rw [lazy_sample]
  refine bind_all fun b' _ => ?_
  obtain ⟨S, hS, rest⟩ := (PMF.mem_support_bind_iff ..).1 hsk
  obtain ⟨w, -, same⟩ := (PMF.mem_support_bind_iff ..).1 rest
  have first : sk.1 = S := congrArg Prod.fst ((PMF.mem_support_pure_iff ..).1 same)
  exact ((PMF.toOuterMeasure_pure_apply ..).trans (if_neg (not_not.2 ⟨small, gamma_le small hΓ,
    fun a k => sparse_le (each_meets (each_meets (first ▸ hS) a) k), fun k => trit_le (each_meets hok k), rfl, binds⟩))).le
theorem coef_of_sq {n : ℕ} {v : Fin n → ℤ} {B : ℤ} (hB : 0 ≤ B) (h : ∑ k, v k ^ 2 ≤ B ^ 2) (k) : |v k| ≤ B :=
  abs_le_of_sq_le_sq' ((single_le_sum (f := fun k => v k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)).trans h) hB |> abs_le.2
attribute [local irreducible] rowsUnderSk rowsUnderOk in
/-- Keys that pass the test are brief, if their other secrets are those of usual keys. -/
theorem brief {κ κ' : Keys} (h : Usual κ) (p : Short κ') (s : κ'.s = κ.s) (sk : κ'.sk.1 = κ.sk.1) (ok : κ'.ok = κ.ok)
    (t : κ'.table.t = κ.table.t) (A : κ'.table.A = κ.table.A) (γ : ∀ k, |κ'.Γ k| ≤ 2 ^ 35) : Brief κ' := by
  refine ⟨s ▸ h.key, γ, sk ▸ h.sk, fun b a k => ?_, ok ▸ h.ok, by rw [t, A, s, h.image],
    ⟨_, (Premise.quiet_iff ..).1 p.1, by ring⟩, _, (Premise.quiet_iff ..).1 p.2.2.1, ?_, ?_, by ring⟩
  · exact (coef_le (B := 2665796) ((Premise.size_iff (by norm_num) _).1 (p.2.1 b)) a k).trans (by norm_num)
  · exact let ⟨v, hv, ev⟩ := p.2.2.2.1; ⟨v, coef_of_sq (by norm_num) hv, ev⟩
  · exact let ⟨v, hv, ev⟩ := p.2.2.2.2.1 0; ⟨v, coef_of_sq (by norm_num) hv, ev⟩
theorem searching_correct : Correct searching (2 ^ (-1000 : ℝ)) := by
  refine unusual.trans' (MeasureTheory.measure_mono fun κ ⟨d, p, bad⟩ (good : Usual κ) => bad (searching_right (secretsOf_eq
    (brief good p rfl rfl rfl rfl rfl fun k => ?_) good.binds)))
  have a := abs_le.1 (good.gamma k)
  have b := abs_le.1 (coef_of_sq (by norm_num) d.gamma.2 k)
  show |κ.Γ k + d.gamma.1 k| ≤ _
  rw [abs_le]; constructor <;> omega
theorem tails : (2 : ℝ) ^ (-1000 : ℝ) + 2 ^ (-993 : ℝ) ≤ 2 ^ (-990 : ℝ) := by
  have a := Builds.two_le (a := -1000) (b := -991) (by norm_num)
  have b := Builds.two_le (a := -993) (b := -991) (by norm_num)
  rw [show (-990 : ℝ) = 1 + -991 by norm_num, Real.rpow_add two_pos, Real.rpow_one]
  linarith
theorem searching_wide : Correct searching (2 ^ (-990 : ℝ)) :=
  searching_correct.trans (ENNReal.ofReal_le_ofReal (Builds.two_le (by norm_num)))
theorem searching_dealt : searching.Correct (2 ^ (-990 : ℝ)) :=
  (Premise.wider _ _ (by positivity) searching_correct).trans (ENNReal.ofReal_le_ofReal tails)
end Graupel.Tamper.Search
theorem Graupel.Tamper.Premise.every : Graupel.Tamper.Premise.Every :=
  ⟨_, fun _ => trivial, Graupel.Tamper.Search.searching_alike, Graupel.Tamper.Search.searching_wide⟩
