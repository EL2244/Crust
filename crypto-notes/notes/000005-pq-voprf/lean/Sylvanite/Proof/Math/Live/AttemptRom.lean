import Sylvanite.Proof.Math.Live.AttemptDefs
import Sylvanite.Proof.Math.Protocol.Omu.KeyGen
import Sylvanite.Proof.Math.Live.RateDefs
/-! Success rates of one attempt, from the rates of its parts, for any suite. -/
open ENNReal
namespace Sylvanite.Live
open Sylvanite.Comp Privacy Params Suite
variable {S : Suite}

theorem one_sub_le {M β γ} (D : PMF M) (p : M → PMF (Option β × γ)) {g : Option β × γ → ℝ≥0∞}
    (hg : ∀ b c, 1 ≤ g (some b, c)) {φ : ℝ≥0∞}
    (h : (Ex D fun m => Pr (p m) fun o => o.1 = none) ≤ φ) :
    1 - φ ≤ Ex D fun m => Ex (p m) g := by
  classical
  rw [tsub_le_iff_right, ← ex_const D 1]
  refine (ex_mono _ fun m _ => ?_).trans ((ex_add ..).trans_le (add_le_add le_rfl h))
  rw [← ex_ite_eq_pr, ← ex_add, ← ex_const (p m) 1]
  refine ex_mono _ fun ⟨o, c⟩ _ => ?_
  cases o with
  | none => simp [ex_const]
  | some b => exact le_add_right (hg b c)

/-- On average over its mask, the key prover restarts with probability at most `φ` on a tested
witness, from any table of at most `T` entries. -/
def PkRestart (S : Suite) (T : ℕ) (φ : ℝ≥0∞) : Prop :=
  ∀ pk M w, S.cert w → ∀ L : S.pk.L, L.length ≤ T →
    (Ex S.DpkMask fun m => Pr ((S.pk.prove pk M w m).run S.pk.ro L) fun o => o.1 = none) ≤ φ

/-- The same for the client prover on a witness with the given norms. -/
def ClRestart (S : Suite) (X₀ X₁ T : ℕ) (φ : ℝ≥0∞) : Prop :=
  ∀ st K w, Norms w K st.h st.ct X₀ X₁ → ∀ L : S.cl.L, L.length ≤ T →
    (Ex S.Dmask fun m => Pr ((S.cl.prove st K w m).run S.cl.ro L) fun o => o.1 = none) ≤ φ

open Classical in
theorem key_rate {T : ℕ} {a φ εA : ℝ≥0∞}
    (hA : Pr (PMF.uniformOfFintype S.H.RA) (fun r => S.H.toA r = none) ≤ εA)
    (hc : a ≤ Pr S.keyCoins fun c => S.cert c.wit ∧ c.K2) (hp : PkRestart S T φ)
    {L : S.Logs} (hL : S.Leftover T L) :
    a * (1 - φ) ≤ Pr (S.keyAttempt.run S.rom L) (fun o => o.1.isSome = true)
      + (εA + T / Fintype.card S.H.Seed) := by
  have ha1 : a * (1 - φ) ≤ 1 := mul_le_one' (hc.trans (Pr_le_one _ _)) tsub_le_self
  simp only [keyAttempt, run_bind, run_coin, pr_bind_ex, ex_map]
  rw [← ex_const (PMF.uniformOfFintype S.H.Seed) (a * (1 - φ)), ← add_assoc, add_right_comm]
  refine le_trans (ex_le_add (c := εA) (g := fun seed => _ + if L.1.get (.expA seed) ≠ none then 1 else 0)
    _ fun seed _ => ?_) (add_le_add ((ex_add ..).trans_le (add_le_add le_rfl ?_)) le_rfl)
  swap
  · rw [ex_ite_eq_pr]
    exact (pr_seed_used _).trans (by gcongr; exact hL.2.1)
  cases hs : L.1.get (.expA seed) with
  | some r => rw [if_pos (by simp)]; exact ha1.trans (le_add_right le_add_self)
  | none =>
    erw [run_hash_rom]
    rw [if_neg (by simp), add_zero, ro_of_none _ hs, ex_map, ex_map,
      ← ex_const (unif S.HR (.expA seed)) (a * (1 - φ))]
    refine le_trans (ex_mono (g := fun r => _ + if S.H.toA r = none then 1 else 0) _ fun r _ => ?_)
      ((ex_add ..).trans_le (add_le_add le_rfl ((ex_ite_eq_pr _ _).trans_le hA)))
    dsimp only
    cases S.H.toA r with
    | none => rw [if_pos rfl]; exact ha1.trans le_add_self
    | some M =>
      simp only [run_bind, run_coin, pr_bind_ex, ex_map]
      refine le_add_right ((mul_le_mul_left hc _).trans ?_)
      rw [← ex_ite_eq_pr, ← ex_mul_const]
      refine ex_mono _ fun c _ => ?_
      by_cases h : S.cert c.wit ∧ c.K2
      · simp only [h, and_self, not_true, if_true, if_false, one_mul, run_bind, run_coin,
          pr_bind_ex, ex_map, run_liftPk]
        refine one_sub_le _ _ (fun π L' => ?_) (hp ⟨seed, c.pub M⟩ M c.wit h.1 _ hL.2.2.2)
        simp only [run_bind, pure_def, run_pure, pr_bind_ex, Pr_pure]
        simp [ex_const]
      · simp [h]

theorem keyRate {T : ℕ} {a φ εA α : ℝ≥0∞}
    (hA : Pr (PMF.uniformOfFintype S.H.RA) (fun r => S.H.toA r = none) ≤ εA)
    (hc : a ≤ Pr S.keyCoins fun c => S.cert c.wit ∧ c.K2) (hp : PkRestart S T φ)
    (hf : εA + T / Fintype.card S.H.Seed ≠ ∞)
    (hα : α + (εA + T / Fintype.card S.H.Seed) ≤ a * (1 - φ)) : S.KeyRate T α :=
  fun _ hL => (ENNReal.add_le_add_iff_right hf).1 (hα.trans (key_rate hA hc hp hL))

/-- The mask is independent of the other secrets. -/
theorem ex_encCoins_mask (h xs) (F : Option S.Enc → ℝ≥0∞) :
    Ex (S.encCoins h xs) F = Ex (S.encCoins h xs) fun o =>
      Ex S.Dmask fun m => F (o.map fun c => { c with mask := m }) := by
  simp only [encCoins, Bind.bind, ex_bind]
  congr 1; funext w
  split_ifs
  · simp [Pure.pure, ex_pure, ex_const]
  · simp only [Pure.pure, ex_bind, ex_pure, ex_const, Option.map]

open Classical in
/-- Drawing the secrets, proving and testing the norms: `F` averages to at most `ε + φ`, when `F` is at most 1 and at
most the prover's restart chance on short witnesses. -/
theorem attempt_fails {X₀ X₁ T : ℕ} {ε φ : ℝ≥0∞} (hN : NormsWhp S X₀ X₁ ε)
    (hp : ClRestart S X₀ X₁ T φ) (h₀ : X₀ ≤ S.P.B ^ 2) (h₁ : X₁ ≤ S.P.W ^ 2)
    (ck : S.ClientKey) (tag h xs) (hh : ∀ b, Neg.nsq (S.P.short (h b)) ≤ S.P.Fh2)
    {L : S.cl.L} (hL : L.length ≤ T) {F : Option S.Enc → ℝ≥0∞} (h1 : ∀ o, F o ≤ 1)
    (hF : ∀ c, c.wit.Short ck.K h (c.ct ck.K) → F (some c) ≤
      Pr ((S.cl.prove ⟨ck.kid, tag, h, c.ct ck.K⟩ ck.K c.wit c.mask).run S.cl.ro L) (·.1 = none)) :
    Ex (S.encCoins h xs) F ≤ ε + φ := by
  rw [ex_encCoins_mask]
  refine le_trans (ex_le_add (c := φ) _ fun o _ => ?_)
    (add_le_add ((ex_ite_eq_pr _ _).trans_le (hN ck.K h _ hh)) le_rfl)
  split_ifs with hb
  · exact le_add_right (ex_le_of_le _ fun _ _ => h1 _)
  obtain ⟨c, rfl, hc⟩ : ∃ c, o = some c ∧ Norms c.wit ck.K h (c.ct ck.K) X₀ X₁ := by
    simpa using hb
  have hs : c.wit.Short ck.K h (c.ct ck.K) :=
    ⟨hc.1.trans (by exact_mod_cast h₀), hc.2.trans (by exact_mod_cast h₁)⟩
  rw [zero_add]
  exact le_trans (ex_mono _ fun m _ => hF { c with mask := m } hs)
    (hp ⟨ck.kid, tag, h, c.ct ck.K⟩ ck.K c.wit hc L hL)

variable {X₀ X₁ T : ℕ} {ε φ : ℝ≥0∞} (hN : NormsWhp S X₀ X₁ ε)
    (hp : ClRestart S X₀ X₁ T φ) (h₀ : X₀ ≤ S.P.B ^ 2) (h₁ : X₁ ≤ S.P.W ^ 2)
include hN hp h₀ h₁

open Classical in
theorem blindFails : S.BlindFails T (ε + φ) := by
  intro ck tag inputs h x hh _ L hL
  simp only [blindAttempt, run_bind, run_coin, pr_bind_ex, ex_map]
  refine ex_le_of_le _ fun sel _ => attempt_fails hN hp h₀ h₁ ck tag h _ hh hL
    (fun _ => Pr_le_one _ _) fun c hs => ?_
  simp only [run_bind, pr_bind_ex]
  rw [← ex_ite_eq_pr]
  refine ex_mono _ fun ⟨o, L'⟩ _ => ?_
  cases o with
  | none => exact (Pr_le_one _ _).trans (by simp)
  | some π => simp [hs]

open Classical in
theorem dummyFails : S.DummyFails T (ε + φ) := by
  intro ck tag h hh L hL
  simp only [dummyAttempt, run_bind, run_coin, pr_bind_ex, ex_map]
  refine attempt_fails hN hp h₀ h₁ ck tag h _ hh hL (fun _ => Pr_le_one _ _) fun c hs => ?_
  simp only [run_bind, pr_bind_ex]
  rw [← ex_ite_eq_pr]
  refine ex_mono _ fun ⟨o, L'⟩ _ => ?_
  cases o with
  | none => exact (Pr_le_one _ _).trans (by simp)
  | some π => simp [hs]

end Sylvanite.Live
