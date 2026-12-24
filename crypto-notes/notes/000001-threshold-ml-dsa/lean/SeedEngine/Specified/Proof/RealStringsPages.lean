import SeedEngine.Specified.Proof.HopsBase
import SeedEngine.Keyed.Proof.PartsBase
import SeedEngine.Proof.PagesCore
import Common.Tools.OracleTable
/-! All pages of the hash may be drawn at the start. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming
open scoped ENNReal
set_option linter.unusedSectionVars false
attribute [-instance] instDecidableEqSum instDecidableEqProd

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {α : Type}

/-- The call asks for a page. -/
def RealIsPage (z : Y.Raw) : Prop := ∃ κ p, z = .inr (.page κ p)

theorem hopsPaged_other (τ : Y.Book) {z : Y.Raw} (h : ¬ RealIsPage z) : hopsPaged τ z = call (R := Y.Ans) z := by
  rcases z with x | z
  · rfl
  · cases z <;> first | rfl | exact absurd ⟨_, _, rfl⟩ h

/-- The pages that a table holds, and those of τ elsewhere. -/
def realFilledBook (T : Tab Y.Ans) (τ : Y.Book) : Y.Book := fun y => (T (.inr (.page y.1 y.2)) : Option Y.Page).getD (τ y)

theorem real_paged_tables (p : Y.Code α) (φ : α → ℝ≥0∞) (T T' : Tab Y.Ans) (e : ∀ z, ¬ RealIsPage z → T z = T' z) :
    mean (lawWith (ro Y.law) p T) (fun r => φ r.1) = mean (unif Y.Book) fun τ =>
      mean (lawWith (ro Y.law) (p.via (hopsPaged (realFilledBook T τ))) T') fun r => φ r.1 := by
  induction p using Prog.induction_do generalizing T T' with
  | hp a => simp only [via_pure, mean_lawWith_pure, mean_const]
  | hs β l k ih =>
    simp only [via_bind, via_sample, mean_lawWith_sample_seq, ih _ T T' e]
    exact mean_comm _ _ _
  | hc z k ih =>
    by_cases hz : RealIsPage z
    · obtain ⟨κ, n, rfl⟩ := hz
      have v₀ (τ : Y.Book) : (call (R := Y.Ans) (.inr (.page κ n)) >>= k).via (hopsPaged τ) = (k (τ (κ, n))).via (hopsPaged τ) := rfl
      simp only [v₀, mean_lawWith_call_seq]
      cases h : T (.inr (.page κ n)) with
      | some v =>
        rw [ro_some Y.law h, mean_pure, ih _ T T' e]
        refine mean_congr _ fun τ _ => ?_
        rw [show realFilledBook T τ (κ, n) = v from by simp only [realFilledBook, h]; rfl]
      | none =>
        rw [ro_none Y.law h, mean_map, SeedEngine.Proof.Pages.redraw (κ, n)]
        refine mean_congr (unif Y.Page) fun v _ => ?_
        rw [ih _ _ T' fun z hz => (update_of_ne (fun c => hz ⟨_, _, c⟩) ..).trans (e z hz)]
        refine mean_congr _ fun τ _ => ?_
        have b : realFilledBook T (update τ (κ, n) v) = realFilledBook (update T (.inr (.page κ n)) (some v)) τ := by
          funext y
          by_cases c : y = (κ, n)
          · subst c
            simp only [realFilledBook, h, update_self]
            rfl
          · have c' : (.inr (.page y.1 y.2) : Y.Raw) ≠ .inr (.page κ n) := fun a => c (by cases y; cases a; rfl)
            simp only [realFilledBook, update_of_ne c, update_of_ne c']
        have a : realFilledBook (update T (.inr (.page κ n)) (some v)) τ (κ, n) = v := by
          simp only [realFilledBook, update_self]
          rfl
        rw [b, a]
    · simp only [via_bind, via_call, hopsPaged_other _ hz, mean_lawWith_call_seq]
      rw [mean_comm (unif _)]
      cases h : T z with
      | some v => rw [ro_some Y.law h, ro_some Y.law ((e z hz).symm.trans h), mean_pure, mean_pure, ih _ T T' e]
      | none =>
        rw [ro_none Y.law h, ro_none Y.law ((e z hz).symm.trans h), mean_map, mean_map]
        refine mean_congr _ fun v _ => ?_
        rw [ih _ _ (update T' z (some v)) fun z' hz' => ?_]
        · refine mean_congr _ fun τ _ => ?_
          have b : realFilledBook (update T z (some v)) τ = realFilledBook T τ := by
            funext y
            have c' : (.inr (.page y.1 y.2) : Y.Raw) ≠ z := fun a => hz ⟨_, _, a.symm⟩
            simp only [realFilledBook, update_of_ne c']
          rw [b]
        · by_cases c : z' = z
          · subst c; simp only [update_self]
          · simp only [update_of_ne c, e z' hz']

/-- Pages drawn as they are read, or all at the start. -/
theorem real_paged {i : Fintype Y.Book} (p : Y.Code α) :
    Y.oracle.law p = (@unif Y.Book i _).bind fun τ => Y.oracle.law (p.via (hopsPaged τ)) := by
  rw [Subsingleton.elim i Pi.instFintype]
  refine ext_mean fun φ => ?_
  have one (q : Y.Code α) : mean (Y.oracle.law q) φ = mean (lawWith (ro Y.law) q fun _ => none) fun r => φ r.1 := by
    rw [Env.mean_law]; exact mean_pure _ _
  simp only [mean_bind, one]
  exact real_paged_tables p φ _ _ fun _ _ => rfl

theorem real_pages_paged (τ : Y.Book) (e : Reach Y.No) (κ : Fin e.keys → G.Dg) :
    (Y.pages e κ).via (hopsPaged τ) = pure fun k p => τ (κ k, e.number k p) := by
  have one (a : G.Dg) (n : Y.No) : (Y.ask (.page a n)).via (hopsPaged τ) = pure (τ (a, n)) := rfl
  simp only [Hashing.pages, Keyed.Proof.via_every, via_each, one, each_pure, Keyed.Proof.every_pure]

theorem real_lengthen_paged (τ : Y.Book) (l : S.short.Label) (a : S.short.Ans l) :
    (S.lengthen l a).via (hopsPaged τ) = pure (S.lengthened τ l a) := by
  rcases l with u | y <;> exact (via_map ..).trans (congrArg _ (real_pages_paged ..))

end SeedEngine.Specified.Proof
