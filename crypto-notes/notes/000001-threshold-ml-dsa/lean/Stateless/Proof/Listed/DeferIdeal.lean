import Stateless.Proof.Listed.DeferViews
import Stateless.Proof.Listed.Detach
/-! # Late attempts may be ideal

With every late attempt on a uniform vector, no late attempt reads its nonce's lacking piece but through `ψ`, which is
shown at most once on a nonce, and then uniform. So the late attempts may be ideal (`idealEq_of`). The proof draws the
lacking piece afresh given the rounding, by `val_defer`, twice. First, the late game's kernel has the law of its lazy form,
which draws the piece at each attempt on a nonce with no attempt, or on a nonce after the signing nonce whose first passing
attempt is not yet found (`Op1`). Second, the first game of the detach phase has the law of the same lazy form, for a
redraw of every nonce with no attempt or after the signing nonce (`Op2`). -/
noncomputable section
namespace Stateless.Listed
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open Nunatak (NoncePiece View cOf)
open scoped BigOperators ENNReal

namespace IdealDefer

/-! ## Three means over a view on a uniform sample -/
section Means
variable (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (P : Party → AttemptPiece) (mu : Bytes)

/-- A view on a uniform sample is, apart from an event of its early part, a value of its early part, which is uniform. -/
theorem mean_split (hh : Hides) (c : Early → Prop) (X : Party → NoncePiece) (f : View → ℝ≥0∞) (g : Early → ℝ≥0∞)
    (hfg : ∀ v : View, ¬ c (v.1, v.2.1) → f v = g (v.1, v.2.1)) :
    mean (unif (Vec 6 Fq)) (fun b => mean (unif (Vec 6 (Fin 16))) fun u => f (viewOn H A s J X P mu b u)) =
      mean (unif (Vec 6 Fq)) (fun b => mean (unif (Vec 6 (Fin 16))) fun u =>
        if c ((viewOn H A s J X P mu b u).1, (viewOn H A s J X P mu b u).2.1) then f (viewOn H A s J X P mu b u) else 0) +
      mean (unif Early) fun e => if c e then 0 else g e := by
  rw [← mean_hides hh H A s J X P mu, ← mean_add]
  refine congrArg _ (funext fun b => ?_)
  rw [← mean_add]
  refine congrArg _ (funext fun u => ?_)
  by_cases hc : c ((viewOn H A s J X P mu b u).1, (viewOn H A s J X P mu b u).2.1)
  · rw [if_pos hc, if_pos hc, add_zero]
  · rw [if_neg hc, if_neg hc, zero_add, hfg _ hc]

/-- **A piece redrawn after a view that hides it.** With the lacking piece drawn given the rounding and a view on a uniform
sample, redrawing the piece after the view, where the view's event `c` fails, changes nothing, if there the value reads the
view only through its early part. -/
theorem late_redraw (hh : Hides) (c : Early → Prop) (X0 : Party → NoncePiece) (F : (Party → NoncePiece) → View → ℝ≥0∞)
    (G : (Party → NoncePiece) → Early → ℝ≥0∞) (hFG : ∀ X (v : View), ¬ c (v.1, v.2.1) → F X v = G X (v.1, v.2.1)) :
    mean (drawGiven J X0 (gOf X0)) (fun x => mean (unif (Vec 6 Fq)) fun b => mean (unif (Vec 6 (Fin 16))) fun u =>
      F (update X0 J x) (viewOn H A s J (update X0 J x) P mu b u)) =
    mean (drawGiven J X0 (gOf X0)) (fun x => mean (unif (Vec 6 Fq)) fun b => mean (unif (Vec 6 (Fin 16))) fun u =>
      if c ((viewOn H A s J (update X0 J x) P mu b u).1, (viewOn H A s J (update X0 J x) P mu b u).2.1) then
        F (update X0 J x) (viewOn H A s J (update X0 J x) P mu b u)
      else mean (drawGiven J X0 (gOf X0)) fun x' => F (update X0 J x') (viewOn H A s J (update X0 J x) P mu b u)) := by
  have l := fun x => mean_split H A s J P mu hh c (update X0 J x) (F (update X0 J x)) (G (update X0 J x))
    (fun v hv => hFG _ v hv)
  have r := fun x => mean_split H A s J P mu hh c (update X0 J x)
    (fun v => if c (v.1, v.2.1) then F (update X0 J x) v else mean (drawGiven J X0 (gOf X0)) fun x' => F (update X0 J x') v)
    (fun e => mean (drawGiven J X0 (gOf X0)) fun x' => G (update X0 J x') e)
    (fun v hv => by rw [if_neg hv]; exact mean_congr _ fun x' _ => hFG _ v hv)
  rw [mean_congr _ fun x _ => l x, mean_congr _ fun x _ => r x, mean_add, mean_add, mean_const]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine mean_congr _ fun x _ => congrArg _ (funext fun b => congrArg _ (funext fun u => ?_))
    split_ifs <;> rfl
  · rw [mean_comm]
    refine congrArg _ (funext fun e => ?_)
    by_cases hc : c e
    · simp only [hc, if_true, mean_const]
    · simp only [hc, if_false]
end Means

/-! ## The kernels -/
section Kernels
variable (H : Bytes → Out) (J : Party) (N : ℕ) (a : Rho × Mat) (s : Pair)

theorem refreshLaw_zero (X : Party → NoncePiece) (prev : Option ℕ) : refreshLaw J 0 X prev = PMF.pure X := by
  unfold refreshLaw; rw [if_neg]; cases prev <;> simp

theorem late_late {j : ℕ} (hj : j < N) {late : Prop} (hl : late) (r : NonceRec) (P : Party → AttemptPiece) (msg mu : Bytes) :
    Kern.of (lateAns H J a s N) j late r P msg mu = (unif (Vec 6 Fq)).bind fun b => (unif (Vec 6 (Fin 16))).map fun u =>
      (r.X, ((viewOn H a.2 s J r.X P mu b u, none), none), false) := by
  unfold Kern.of lateAns
  rw [if_pos ⟨hj, hl⟩, Gyre.Online.law_bind, Gyre.Online.law_sample]
  exact congrArg _ (funext fun b => law_onRes H J a s r.X P mu b false)

theorem late_not {j : ℕ} {late : Prop} (hl : ¬ late) (r : NonceRec) (P : Party → AttemptPiece) (msg mu : Bytes) :
    Kern.of (lateAns H J a s N) j late r P msg mu =
      (unif AttemptPiece).map fun p => (r.X, settle H a.2 s J r.X (update P J p) mu, false) := by
  unfold Kern.of lateAns
  rw [if_neg fun h => hl h.2]
  exact law_trueAttempt H J a s r.X P mu

theorem detach_late {j : ℕ} {late : Prop} (hl : late) (r : NonceRec) (P : Party → AttemptPiece) (msg mu : Bytes) :
    Kern.of (detachAns H J a s 0) j late r P msg mu = (unif View).map fun v => (r.X, ((v, none), none), false) := by
  rw [kern_detach, if_pos hl, law_idealLate]

theorem detach_not {j : ℕ} {late : Prop} (hl : ¬ late) (r : NonceRec) (P : Party → AttemptPiece) (msg mu : Bytes) :
    Kern.of (detachAns H J a s 0) j late r P msg mu =
      (unif AttemptPiece).map fun p => (r.X, settle H a.2 s J r.X (update P J p) mu, false) := by
  rw [kern_detach, if_neg hl, refreshLaw_zero, PMF.pure_bind, law_trueAttempt]

/-- The lazy form of the late game's kernel: on a nonce with no attempt, or after the signing nonce with its first passing
attempt not yet found, it first draws the lacking piece afresh given the rounding. -/
def midKern : Kern := fun j late r P msg mu =>
  if r.found = none ∧ (r.last = none ∨ late) then
    (drawGiven J r.X (gOf r.X)).bind fun x => Kern.of (lateAns H J a s N) j late { r with X := update r.X J x } P msg mu
  else Kern.of (lateAns H J a s N) j late r P msg mu
end Kernels

/-- The nonces that the first use redraws: those whose first passing attempt is not found, and that have no attempt or come
after the signing nonce. -/
def Op1 : Prop → Option ℕ → Option Bool → Prop := fun sb last found => found = none ∧ (last = none ∨ sb)
/-- The nonces that the second use redraws: those with no attempt, and those after the signing nonce. -/
def Op2 : Prop → Option ℕ → Option Bool → Prop := fun sb last _ => last = none ∨ sb

/-! ## The two uses -/
section Cores
variable (H : Bytes → Out) (J : Party) (N : ℕ) (a : Rho × Mat) (s : Pair) (t : Vec 6 Fq)

/-- **The first use.** The late game's kernel has the law of its lazy form. -/
theorem core1 (hh : Hides) : DeferCore H J N t Op1 (Kern.of (lateAns H J a s N)) (midKern H J N a s) := by
  intro j sb r P msg mu hj hp hf Ψ hΨ
  by_cases hop : r.found = none ∧ (r.last = none ∨ sb)
  · have hm : midKern H J N a s j (r.found.isSome ∨ sb) r P msg mu = (drawGiven J r.X (gOf r.X)).bind fun x =>
        Kern.of (lateAns H J a s N) j (r.found.isSome ∨ sb) { r with X := update r.X J x } P msg mu := by
      unfold midKern; rw [if_pos ⟨hop.1, hop.2.imp id Or.inr⟩]
    have hpre : piecesOf J Op1 sb r.last r.found r.X = (drawGiven J r.X (gOf r.X)).map (update r.X J) := by
      unfold piecesOf; rw [if_pos (show Op1 sb r.last r.found from hop)]
    rw [hpre, mean_map, hm, mean_bind]
    by_cases hsb : sb
    · have hL : r.found.isSome ∨ sb := Or.inr hsb
      simp only [late_late H J N a s hj hL, mean_bind, mean_map]
      refine (late_redraw H a.2 s J P mu hh (fun e => r.found = none ∧ PassesLow t (cOf H mu e.1) e.1 e.2) r.X
        (fun X v => Ψ (X, ((v, none), none), false)) (fun X e => Ψ (X, (((e.1, e.2, 0), none), none), false))
        (fun X v hv => hΨ _ _ ⟨rfl, rfl, rfl, fun h => absurd h hv, rfl, fun h => absurd hL h⟩)).trans ?_
      refine mean_congr _ fun x hx => congrArg _ (funext fun b => congrArg _ (funext fun u => ?_))
      unfold piecesOf foundAfter
      by_cases hc : r.found = none ∧ PassesLow t (cOf H mu (viewOn H a.2 s J (update r.X J x) P mu b u).1)
          (viewOn H a.2 s J (update r.X J x) P mu b u).1 (viewOn H a.2 s J (update r.X J x) P mu b u).2.1
      · rw [if_pos hc, if_pos hc, if_neg (fun h => Option.some_ne_none _ h.1), mean_pure]
      · rw [if_neg hc, if_neg hc, if_pos (show Op1 sb (some j) r.found from ⟨hop.1, Or.inr hsb⟩), mean_map,
          drawGiven_again hx]
        simp only [update_idem]
    · have hR : ∀ z : Res, mean (piecesOf J Op1 sb (some j) (foundAfter H t mu r z.2.1.1.1) z.1) (fun X => Ψ (X, z.2)) =
          Ψ z := fun z => by
        unfold piecesOf
        rw [if_neg (fun h => h.2.elim (Option.some_ne_none _) hsb), mean_pure]
      simp only [hR]
  · have hpre : piecesOf J Op1 sb r.last r.found r.X = PMF.pure r.X := by
      unfold piecesOf; rw [if_neg (show ¬ Op1 sb r.last r.found from hop)]
    have hm : midKern H J N a s j (r.found.isSome ∨ sb) r P msg mu =
        Kern.of (lateAns H J a s N) j (r.found.isSome ∨ sb) r P msg mu := by
      unfold midKern
      rw [if_neg]
      rintro ⟨h1, h2⟩
      refine hop ⟨h1, h2.imp id fun hl => hl.elim (fun h => ?_) id⟩
      rw [h1] at h; exact absurd h (by simp)
    have hR : ∀ z : Res, mean (piecesOf J Op1 sb (some j) (foundAfter H t mu r z.2.1.1.1) z.1) (fun X => Ψ (X, z.2)) =
        Ψ z := fun z => by
      unfold piecesOf
      rw [if_neg, mean_pure]
      rintro ⟨h1, h2⟩
      rcases hfound : r.found with _ | f0
      · rcases h2 with h2 | h2
        · exact Option.some_ne_none _ h2
        · exact hop ⟨hfound, Or.inr h2⟩
      · rw [foundAfter_of_isSome H t mu (by rw [hfound]; rfl), hfound] at h1
        exact Option.some_ne_none _ h1
    rw [hpre, mean_pure, hm]
    simp only [hR]
end Cores

section Cores2
variable (H : Bytes → Out) (J : Party) (N : ℕ) (a : Rho × Mat) (s : Pair) (t : Vec 6 Fq)

/-- **The second use.** The first game of the detach phase has the law of the lazy form of the late game's kernel. -/
theorem core2 (hh : Hides) (hu : prep.Uniform) :
    DeferCore H J N t Op2 (Kern.of (detachAns H J a s 0)) (midKern H J N a s) := by
  intro j sb r P msg mu hj hp hf Ψ hΨ
  set G : (Party → NoncePiece) → Early → ℝ≥0∞ := fun X e => Ψ (X, (((e.1, e.2, 0), none), none), false) with hGd
  by_cases hsb : sb
  · have hL : r.found.isSome ∨ sb := Or.inr hsb
    have hpre : piecesOf J Op2 sb r.last r.found r.X = (drawGiven J r.X (gOf r.X)).map (update r.X J) := by
      unfold piecesOf; rw [if_pos (show Op2 sb r.last r.found from Or.inr hsb)]
    have hpost : ∀ f X, piecesOf J Op2 sb (some j) f X = (drawGiven J X (gOf X)).map (update X J) := fun f X => by
      unfold piecesOf; rw [if_pos (show Op2 sb (some j) f from Or.inr hsb)]
    simp only [hpre, hpost, mean_map]
    simp only [detach_late H J a s hL, mean_map]
    by_cases hfd : r.found = none
    · have hm : midKern H J N a s j (r.found.isSome ∨ sb) r P msg mu = (drawGiven J r.X (gOf r.X)).bind fun x =>
          Kern.of (lateAns H J a s N) j (r.found.isSome ∨ sb) { r with X := update r.X J x } P msg mu := by
        unfold midKern; rw [if_pos ⟨hfd, Or.inr hL⟩]
      rw [hm]
      simp only [late_late H J N a s hj hL, mean_bind, mean_map]
      refine (mean_comm _ _ _).trans ((mean_uniform hu H a.2 s J r.X P mu fun v =>
        mean (drawGiven J r.X (gOf r.X)) fun x' => Ψ (update r.X J x', ((v, none), none), false)).symm.trans ?_)
      refine mean_congr _ fun x hx => congrArg _ (funext fun b => congrArg _ (funext fun u => ?_))
      rw [drawGiven_again hx]
      simp only [update_idem]
    · have hm : midKern H J N a s j (r.found.isSome ∨ sb) r P msg mu =
          Kern.of (lateAns H J a s N) j (r.found.isSome ∨ sb) r P msg mu := by
        unfold midKern; rw [if_neg fun h => hfd h.1]
      have hG : ∀ X (v : View), Ψ (X, ((v, none), none), false) = G X (v.1, v.2.1) := fun X v =>
        hΨ _ _ ⟨rfl, rfl, rfl, fun h => absurd h.1 hfd, rfl, fun h => absurd hL h⟩
      rw [hm]
      simp only [late_late H J N a s hj hL, mean_bind, mean_map, hG]
      rw [mean_hides hh H a.2 s J r.X P mu fun e => mean (drawGiven J r.X (gOf r.X)) fun x' => G (update r.X J x') e]
      simp only [mean_early]
      exact mean_comm _ _ _
  · have hpost : ∀ f X, piecesOf J Op2 sb (some j) f X = PMF.pure X := fun f X => by
      unfold piecesOf; rw [if_neg (show ¬ Op2 sb (some j) f from fun h => h.elim (Option.some_ne_none _) hsb)]
    simp only [hpost, mean_pure]
    by_cases hl0 : r.last = none
    · have hfd : r.found = none := hf hl0
      have hL : ¬ (r.found.isSome ∨ sb) := fun h => h.elim (fun h => by rw [hfd] at h; exact absurd h (by simp)) hsb
      have hpre : piecesOf J Op2 sb r.last r.found r.X = (drawGiven J r.X (gOf r.X)).map (update r.X J) := by
        unfold piecesOf; rw [if_pos (show Op2 sb r.last r.found from Or.inl hl0)]
      have hm : midKern H J N a s j (r.found.isSome ∨ sb) r P msg mu = (drawGiven J r.X (gOf r.X)).bind fun x =>
          Kern.of (lateAns H J a s N) j (r.found.isSome ∨ sb) { r with X := update r.X J x } P msg mu := by
        unfold midKern; rw [if_pos ⟨hfd, Or.inl hl0⟩]
      rw [hpre, mean_map, hm, mean_bind]
      simp only [detach_not H J a s hL, late_not H J N a s hL]
    · have hpre : piecesOf J Op2 sb r.last r.found r.X = PMF.pure r.X := by
        unfold piecesOf; rw [if_neg (show ¬ Op2 sb r.last r.found from fun h => h.elim hl0 hsb)]
      have hm : midKern H J N a s j (r.found.isSome ∨ sb) r P msg mu =
          Kern.of (lateAns H J a s N) j (r.found.isSome ∨ sb) r P msg mu := by
        unfold midKern
        rw [if_neg]
        rintro ⟨h1, h2⟩
        rcases h2 with h2 | h2
        · exact hl0 h2
        · rcases h2 with h2 | h2
          · rw [h1] at h2; exact absurd h2 (by simp)
          · exact hsb h2
      rw [hpre, mean_pure, hm]
      by_cases hL : r.found.isSome ∨ sb
      · have hfd : r.found ≠ none := fun h => hL.elim (fun h' => by rw [h] at h'; exact absurd h' (by simp)) hsb
        have hG : ∀ X (v : View), Ψ (X, ((v, none), none), false) = G X (v.1, v.2.1) := fun X v =>
          hΨ _ _ ⟨rfl, rfl, rfl, fun h => absurd h.1 hfd, rfl, fun h => absurd hL h⟩
        simp only [detach_late H J a s hL, late_late H J N a s hj hL, mean_map, mean_bind, hG]
        rw [mean_early, mean_hides hh H a.2 s J r.X P mu]
      · simp only [detach_not H J a s hL, late_not H J N a s hL]
end Cores2
end IdealDefer

/-- **Late attempts may be ideal** (`IdealEq`), from the early part hiding the nonce (`Hides`) and the uniform view of the
generic core (`prep.Uniform`). -/
theorem idealEq_of_uniform (hh : Hides) (hu : prep.Uniform) : IdealEq := by
  intro H expandA J N B
  show (World.plain H expandA).Pr (gameWith H expandA J N B fun a s => lateAns H J a s N) =
    (World.plain H expandA).Pr (gameWith H expandA J N B fun a s => detachAns H J a s 0)
  rw [pr_gameWith, pr_gameWith]
  refine congrArg (fun f => (Gyre.Online.overKeys expandA f).toReal) (funext fun a => funext fun s => ?_)
  unfold chance
  exact (val_defer H J N _ _ IdealDefer.Op1 (fun _ _ _ => ⟨fun h => ⟨h.1, Or.inl rfl⟩, fun h => ⟨h.1, Or.inl rfl⟩⟩)
      (fun _ => ⟨rfl, Or.inl rfl⟩) (IdealDefer.core1 H J N a s _ hh) (wins_redraw H _) _).trans
    (val_defer H J N _ _ IdealDefer.Op2 (fun _ _ _ => ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩) (fun _ => Or.inl rfl)
      (IdealDefer.core2 H J N a s _ hh hu) (wins_redraw H _) _).symm

/-- **Late attempts may be ideal** (`IdealEq`), from `Hides` and `MeetsCore`, of which it reads only `prep.Uniform`. -/
theorem idealEq_of (hh : Hides) (hm : MeetsCore) : IdealEq := idealEq_of_uniform hh hm.2.1
end Stateless.Listed
