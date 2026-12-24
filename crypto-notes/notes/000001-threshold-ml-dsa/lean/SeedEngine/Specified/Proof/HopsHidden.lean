import SeedEngine.Specified.Proof.HopsHiddenRun
import Common.Tools.StatDist
/-! Pages under hidden keys are uniform streams. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {α : Type}

namespace HopsHid

variable (S) in
/-- The calls of the run in the general form. -/
def hiddenBook : (c : HiddenAsk S) → Prog (Y.Raw ⊕ BookAsk S.short.Label G.Dg)
    (Two Y.Ans (BookAsk.Ans Y.Page (hiddenReach S))) (HiddenAns S c)
  | .inl z => call (R := Two Y.Ans (BookAsk.Ans Y.Page (hiddenReach S))) (.inl z)
  | .inr (.inl l) => call (R := Two Y.Ans (BookAsk.Ans Y.Page (hiddenReach S))) (.inr (.tail l))
  | .inr (.inr κ) => call (R := Two Y.Ans (BookAsk.Ans Y.Page (hiddenReach S))) (.inr (.column κ))

theorem book_chained (d : HiddenKeys S) (τ : Y.Book) (E : HiddenProg S α) :
    (E.via (hiddenBook S)).via (bookChained (hiddenReach S) d τ) =
      E.via (hiddenFlat (fun l k p => τ (d l k, (hiddenReach S l).number k p)) τ) := by
  rw [via_via]
  congr 1
  funext c
  rcases c with z | l | κ <;> rfl

theorem book_apart (d : HiddenKeys S) (t : HiddenPages S) (τ : Y.Book) (E : HiddenProg S α) :
    (E.via (hiddenBook S)).serve (bookApart (hiddenReach S) d t) τ = (·, τ) <$> E.via (hiddenFlat t τ) := by
  induction E with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask c k ih =>
    rcases c with z | l | κ
    · exact congrArg (Prog.ask z) (funext ih)
    · exact ih _
    · exact ih _

theorem book_spent {E : HiddenProg S α} {n : ℕ} (h : E.Spent (hiddenWeight S) n) :
    (E.via (hiddenBook S)).Spent (bookWeight (hiddenReach S)) n := by
  refine HiddenSpent.via (fun c => ?_) h
  rcases c with z | l | κ <;> exact ⟨le_rfl, fun _ => trivial⟩

variable (S) in
/-- Answers under all labels are keys and plain parts. -/
def hiddenShorts : HiddenPlain S × HiddenKeys S ≃ S.short.Streams where
  toFun x l := hiddenShort l (x.2 l, x.1 l)
  invFun r := (fun l => ((hiddenShort l).symm (r l)).2, fun l => ((hiddenShort l).symm (r l)).1)
  left_inv x := by simp
  right_inv r := by funext l; simp

variable (S) in
/-- Streams under all labels are pages and plain parts. -/
def hiddenLongs : HiddenPlain S × HiddenPages S ≃ S.long.Streams where
  toFun x l := hiddenLong l (x.2 l, x.1 l)
  invFun r := (fun l => ((hiddenLong l).symm (r l)).2, fun l => ((hiddenLong l).symm (r l)).1)
  left_inv x := by simp
  right_inv r := by funext l; simp

theorem mean_aboveOn (C : Finset G.Sets) (F : S.short.Fn) (τ : Y.Book) (g : S.long.Streams) (D : HopsRun S α) (φ : α → ℝ≥0∞) :
    mean (hopsAboveOn C F τ g D) φ =
      mean (lawWith Y.oracle.answer (D.serve (hopsAbove C F τ g) none) fun _ => none) fun a => φ a.1.1 := by
  rw [hopsAboveOn, Env.mean_law]
  exact (mean_pure ..).trans (mean_lawWith_map Y.oracle.answer (fun r => φ r.1) Prod.fst _ _)

theorem ofReal_square (n : ℕ) : ENNReal.ofReal ((n : ℝ) ^ 2 / Fintype.card G.Dg) = n * (n / Fintype.card G.Dg) := by
  have d : (0 : ℝ) < Fintype.card G.Dg := by exact_mod_cast Fintype.card_pos
  rw [ENNReal.ofReal_div_of_pos d, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, sq, mul_div_assoc]

end HopsHid
open HopsHid

theorem hopsHidden_of (h : HopsBook) : HopsHidden := by
  intro G _ Y S C F most hm α D T R hT hR
  refine (statDist_le_iff (by positivity)).2 (excess_le_of_means fun φ hφ => ?_)
  rw [ofReal_square]
  have left : mean (hopsShortWorld C F D) φ = mean (unif (HiddenPlain S)) fun π => mean (unif (HiddenKeys S)) fun d =>
      mean (unif Y.Book) fun τ => mean (lawWith Y.oracle.answer (((D.serve (hiddenHost C F π) none).via (hiddenBook S)).via
        (bookChained (hiddenReach S) d τ)) fun _ => none) fun a => φ a.1.1 := by
    rw [hopsShortWorld, mean_bind]
    simp only [mean_bind]
    rw [mean_comm, ← mean_unif_congr (hiddenShorts S), mean_unif_prod]
    refine mean_congr _ fun π _ => mean_congr _ fun d _ => mean_congr _ fun τ _ => ?_
    rw [mean_aboveOn, book_chained, flat_run]
    congr 4
    funext l
    cases l <;> rfl
  have right : mean (hopsAboveWorld C F D) φ = mean (unif (HiddenPlain S)) fun π => mean (unif (HiddenKeys S)) fun d =>
      mean (unif Y.Book) fun τ => mean (unif (HiddenPages S)) fun t =>
        mean (lawWith Y.oracle.answer (((D.serve (hiddenHost C F π) none).via (hiddenBook S)).serve
          (bookApart (hiddenReach S) d t) τ) fun _ => none) fun a => φ a.1.1.1 := by
    simp only [book_apart, mean_const, flat_run]
    rw [hopsAboveWorld, mean_bind, mean_comm]
    refine mean_congr _ fun τ _ => ?_
    rw [mean_bind, ← mean_unif_congr (hiddenLongs S), mean_unif_prod]
    exact mean_congr _ fun π _ => mean_congr _ fun t _ => (mean_aboveOn ..).trans
      (mean_lawWith_map Y.oracle.answer (fun a : ((α × Option S.short.Named) × Y.Book) × Y.oracle.σ => φ a.1.1.1) (·, τ) _ _).symm
  rw [left, right, ← mean_add_const]
  refine mean_mono _ fun π _ => ?_
  exact h Y.Raw S.short.Label G.Dg Y.No Y.Page _ _ Y.Ans (hiddenReach S) Y.oracle.answer (fun _ => none)
    (fun a : α × Option S.short.Named => φ a.1) (fun _ => hφ _) _ _
    (book_spent (HiddenSpent.serve (spent_host C F π hm) hT hR none))

end SeedEngine.Specified.Proof
