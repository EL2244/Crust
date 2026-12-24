import Sylvanite.Proof.Math.Live.RateDefs
import Sylvanite.Proof.Math.Oracle.Basic
/-! How many attempts a simulated session makes: a geometric sum in place of the cap. -/
open PMF ENNReal
namespace Sylvanite

/-- `1 + f + … + f^(n-1)`, with `f` cut at 1: a bound on the expected number of attempts. -/
noncomputable def geo (f : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ := ∑ i ∈ Finset.range n, min f 1 ^ i

theorem geo_succ (f : ℝ≥0∞) (n : ℕ) : geo f (n + 1) = 1 + min f 1 * geo f n := by
  simp only [geo, Finset.sum_range_succ', pow_succ', Finset.mul_sum, pow_zero, add_comm]

theorem geo_le (f : ℝ≥0∞) (n : ℕ) : geo f n ≤ n := by
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => pow_le_one' (min_le_right _ _) i).trans ?_
  simp

theorem geo_le_of {f κ : ℝ≥0∞} (h : 1 + f * κ ≤ κ) (n : ℕ) : geo f n ≤ κ := by
  induction n with
  | zero => simp [geo]
  | succ n ih => rw [geo_succ]; exact le_trans (by gcongr; exact min_le_left _ _) h

theorem geo_mono {f g : ℝ≥0∞} (h : f ≤ g) (n : ℕ) : geo f n ≤ geo g n := by
  unfold geo; gcongr

/-- One step of a hybrid over a retry loop: the rest matters only after a failed attempt. -/
theorem Close.retry_step {α σ β} {p : PMF (Option α × σ)} {f e : ℝ≥0∞} {k k' : Option α × σ → PMF β}
    (hp : Pr p (fun o => o.1 = none) ≤ f) (h0 : ∀ o ∈ p.support, o.1 = none → Close e (k o) (k' o))
    (h1 : ∀ o, o.1 ≠ none → k o = k' o) : Close (min f 1 * e) (p.bind k) (p.bind k') := by
  classical
  refine (Close.bind_left_ex p (fun o => (if o.1 = none then 1 else 0) * e) fun o ho => ?_).mono ?_
  · split_ifs with h
    · simpa using h0 o ho h
    · exact Close.of_eq (h1 o h)
  · rw [ex_mul_const]
    gcongr
    have : (Ex p fun o => if o.1 = none then 1 else 0) = Pr p fun o => o.1 = none := by
      rw [pr_eq_ex]; congr 1; funext a; congr
    exact this ▸ le_min hp (Privacy.Pr_le_one _ _)

namespace Suite
open Privacy
open Sylvanite.Comp hiding pure
variable {S : Suite} {X : S.cl.Sim} {cp : ℕ} {δ : ℕ → ℝ≥0∞} {ε₂ : ℝ≥0∞}

/-- The least bound on the failure of an all-dummy attempt from tables of `T` entries. -/
noncomputable def failMax (S : Suite) (T : ℕ) : ℝ≥0∞ := sInf {f | S.DummyFails T f}

theorem dummyFails_failMax (T : ℕ) : S.DummyFails T (S.failMax T) :=
  fun ck tag h hh L hL => le_sInf fun _ hf => hf ck tag h hh L hL

theorem failMax_le {T T' : ℕ} {f} (h : S.DummyFails T' f) (hT : T ≤ T') : S.failMax T ≤ f :=
  sInf_le fun ck tag h' hh L hL => h ck tag h' hh L (hL.trans hT)

/-- A bound on the expected number of attempts of a simulated session. -/
noncomputable def tries (S : Suite) (δ : ℕ → ℝ≥0∞) (ε₂ : ℝ≥0∞) (T : ℕ) : ℝ≥0∞ :=
  geo (S.failMax T + (δ T + ε₂)) S.P.blindTries

variable (hZ : X.ZK (fun _ _ _ => True) cp δ) (hS : S.ShortWhp ε₂) {ck : S.ClientKey}
  {h : Fin S.P.e → S.P.F} (hh : ∀ b, Neg.nsq (S.P.short (h b)) ≤ S.P.Fh2) (tag : S.H.Tag)
include hZ hS hh

theorem Dummy.attempt_close {T : ℕ} (L : S.cl.L) (hL : L.length ≤ T)
    (D : Option (S.Request × (S.P.Slot → S.P.F)) → Comp S.cl.Q S.cl.R Bool)
    (hD : ∀ o, (D o).QBound T) :
    Close (δ T + ε₂) (((S.dummyAttempt ck tag h >>= D).run S.cl.ro L).map Prod.fst)
      ((S.simAttempt X ck tag h L).bind fun o => ((D o.1).run S.cl.ro o.2).map Prod.fst) := by
  classical
  unfold dummyAttempt simAttempt dummyView view
  simp only [coin_bind, sample_bind, run_sample, PMF.map_bind, PMF.bind_bind]
  refine Close.bind_of_bad (ε := δ T) _ (hS ck.K h _ hh) fun oc hoc => ?_
  cases oc with
  | none => simp only [PMF.pure_bind]; exact Close.refl _ _
  | some c =>
    have hs : c.wit.Short ck.K h (c.ct ck.K) := by
      by_contra hn; exact hoc ⟨c, rfl, hn⟩
    have := hZ.close ⟨ck.kid, tag, h, c.ct ck.K⟩ ck.K c.wit c.mask trivial T L hL
      (fun oπ => D (oπ.map fun π => (⟨c.ct ck.K, π⟩, S.P.slots c.w))) fun _ => hD _
    simp only [PMF.bind_map, Function.comp_def]
    convert this using 3
    simp only [bind_assoc]
    congr 1; funext oπ
    cases oπ <;> simp [hs]

theorem simAttempt_fails {T : ℕ} (L : S.cl.L) (hL : L.length ≤ T) :
    Pr (S.simAttempt X ck tag h L) (fun o => o.1 = none) ≤ S.failMax T + (δ T + ε₂) := by
  have := (Dummy.attempt_close hZ hS hh tag (ck := ck) L hL (fun o => .pure o.isNone)
    (fun _ => Cost.pure _ _) (· = true)).2
  refine le_trans (le_of_eq ?_) (this.trans (add_le_add (le_trans (le_of_eq ?_)
    (dummyFails_failMax T ck tag h hh L hL)) le_rfl))
  · simp only [run_pure, PMF.pure_map]
    rw [show (fun o : Option (S.Request × (S.P.Slot → S.P.F)) × S.cl.L => PMF.pure o.1.isNone)
      = PMF.pure ∘ fun o => o.1.isNone from rfl, PMF.bind_pure_comp, Pr_map]
    simp
  · simp only [run_bind, run_pure, PMF.map_bind, PMF.pure_map]
    rw [show (fun o : Option (S.Request × (S.P.Slot → S.P.F)) × S.cl.L => PMF.pure o.1.isNone)
      = PMF.pure ∘ fun o => o.1.isNone from rfl, PMF.bind_pure_comp, Pr_map]
    simp

end Suite
end Sylvanite
