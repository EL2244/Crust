import Stateless.Proof.Listed.DeferViews
import Stateless.Proof.Listed.Detach
/-! # On a uniform sample the two distinguishers of the detach phase have one law

With the sample drawn at attempt `τ` (`detach_mix`), the two distinguishers differ only at an attempt that is not late and
whose nonce's previous attempt is `τ`: the second draws the lacking piece afresh there. Draw afresh, given the rounding, the
lacking piece of each nonce that has had no attempt, and of the nonce whose newest attempt is `τ` if that attempt was not
late (`Op`). Attempt `τ` reads its piece only through `(w₁, ψ')`, which on a uniform sample is uniform whatever the piece
(`Hides`), unless it passes (T1) and (T2), which stops the run and leaves the nonce late from then on. So each of the two
answers, with these pieces drawn when they are read (`lazyK`), has the law of the run (`val_defer`), and both give the same
lazy answers. -/
noncomputable section
namespace Stateless.Listed
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open Nunatak (NoncePiece View cOf)
open scoped BigOperators ENNReal

namespace FlatDefer
section Flat
variable (H : Bytes → Out) (J : Party) (a : Rho × Mat) (s : Pair) (τ : ℕ)

/-- The nonces whose lacking piece is drawn afresh: those with no attempt, and the one whose newest attempt is `τ` if that
attempt was not late. -/
def Op : Prop → Option ℕ → Option Bool → Prop := fun sb last found => last = none ∨ (last = some τ ∧ ¬(found.isSome ∨ sb))

/-- The answers of the distinguisher `fresh` with the sample drawn at attempt `τ`. -/
abbrev KF (fresh : Bool) : Kern := detachMid H J a s fresh τ (unif (Vec 6 Fq))

/-- The answers of the second distinguisher, with the lacking piece of an `Op` nonce drawn when it is read. -/
def lazyK : Kern := fun j late r P msg mu =>
  if r.last = none ∨ (r.last = some τ ∧ ¬ late) then
    (drawGiven J r.X (gOf r.X)).bind fun x => KF H J a s τ true j late { r with X := update r.X J x } P msg mu
  else KF H J a s τ true j late r P msg mu

theorem kf_late (fresh : Bool) (j : ℕ) {late : Prop} (hl : late) (r : NonceRec) (P : Party → AttemptPiece) (msg mu : Bytes) :
    KF H J a s τ fresh j late r P msg mu = law (idealLate r.X : Gyre.Online.Closed Res) := by
  by_cases hj : j = τ
  · subst hj; simp only [KF, detachMid, if_true, kern_test, if_pos hl, PMF.bind_const]
  · simp only [KF, detachMid, if_neg hj]; rw [kern_detach, if_pos hl]

theorem kf_off (fresh : Bool) {j : ℕ} (hj : j ≠ τ) {late : Prop} (hl : ¬ late) (r : NonceRec) (P : Party → AttemptPiece)
    (msg mu : Bytes) : KF H J a s τ fresh j late r P msg mu =
      (refreshLaw J (if fresh then τ + 1 else τ) r.X r.last).bind fun X => law (trueAttempt H J a.2 s X P mu : Gyre.Online.Closed Res) := by
  simp only [KF, detachMid, if_neg hj]; rw [kern_detach, if_neg hl]

theorem kf_at (fresh : Bool) {late : Prop} (hl : ¬ late) (r : NonceRec) (P : Party → AttemptPiece) (msg mu : Bytes) :
    KF H J a s τ fresh τ late r P msg mu = (unif (Vec 6 Fq)).bind fun b =>
      (refreshLaw J (if fresh then τ + 1 else τ) r.X r.last).bind fun X => onK H J a s X P mu b := by
  simp only [KF, detachMid, if_true, kern_test, if_neg hl]

theorem refresh_none (d : ℕ) (X : Party → NoncePiece) : refreshLaw J d X none = PMF.pure X := by
  simp [refreshLaw]

theorem refresh_lt {d p : ℕ} (h : p < d) (X : Party → NoncePiece) :
    refreshLaw J d X (some p) = (drawGiven J X (gOf X)).map (update X J) := by
  simp [refreshLaw, h]

theorem refresh_ge {d p : ℕ} (h : ¬ p < d) (X : Party → NoncePiece) : refreshLaw J d X (some p) = PMF.pure X := by
  simp [refreshLaw, h]
end Flat
end FlatDefer

namespace FlatDefer
section Core
variable (H : Bytes → Out) (J : Party) (N : ℕ) (a : Rho × Mat) (s : Pair) (τ : ℕ)

/-- (T1) and (T2) on the early part of a view. -/
def LowE (mu : Bytes) (e : Early) : Prop := PassesLow (Common.image a.2 s) (cOf H mu e.1) e.1 e.2

/-- The mean of a result of `onK`. -/
theorem mean_onK (X : Party → NoncePiece) (P : Party → AttemptPiece) (mu : Bytes) (b : Vec 6 Fq) (F : Res → ℝ≥0∞) :
    mean (onK H J a s X P mu b) F = mean (unif (Vec 6 (Fin 16))) fun u =>
      F (X, ((viewOn H a.2 s J X P mu b u, none), none),
        decide (LowE H a s mu ((viewOn H a.2 s J X P mu b u).1, (viewOn H a.2 s J X P mu b u).2.1))) := by
  simp only [onK, mean_map]; rfl

/-- A value that the host reads alike, at an attempt that fails (T1) or (T2): it reads only the pieces and `(w₁, ψ')`. -/
theorem psi_low {mu : Bytes} {r : NonceRec} {late : Prop} {Ψ : Res → ℝ≥0∞}
    (hΨ : ∀ z z', Same H (Common.image a.2 s) mu r late z z' → Ψ z = Ψ z') (X : Party → NoncePiece) (v : View)
    (hp : ¬ LowE H a s mu (v.1, v.2.1)) :
    Ψ (X, ((v, none), none), decide (LowE H a s mu (v.1, v.2.1))) = Ψ (X, ((((v.1, v.2.1, 0) : View), none), none), false) := by
  rw [decide_eq_false hp]
  refine hΨ _ _ ⟨rfl, rfl, rfl, fun h => absurd h.2 hp, rfl, fun _ => ⟨rfl, fun h => absurd rfl h⟩⟩


theorem red_pieces (fresh : Bool) (sb : Prop) (r : NonceRec) (P : Party → AttemptPiece) (msg mu : Bytes)
    (hlt : ∀ p, r.last = some p → p < τ) (hl : ¬ (r.found.isSome = true ∨ sb)) (F : Res → ℝ≥0∞) :
    mean (piecesOf J (Op τ) sb r.last r.found r.X)
        (fun X => mean (KF H J a s τ fresh τ (r.found.isSome = true ∨ sb) { r with X := X } P msg mu) F) =
      mean (drawGiven J r.X (gOf r.X)) fun x => mean (unif (Vec 6 Fq)) fun b =>
        mean (onK H J a s (update r.X J x) P mu b) F := by
  simp only [kf_at H J a s τ fresh hl]
  rcases hlast : r.last with _ | p
  · unfold piecesOf Op
    rw [if_pos (Or.inl rfl), mean_map]
    simp only [refresh_none, PMF.pure_bind, mean_bind]
  · have hp := hlt p hlast
    have hp' : p < (if fresh then τ + 1 else τ) := by split_ifs <;> omega
    unfold piecesOf Op
    rw [if_neg (by simp only [reduceCtorEq, Option.some.injEq, false_or, not_and]; intro h; omega), mean_pure]
    simp only [refresh_lt J hp', mean_bind, mean_map]
    exact mean_comm _ _ _

theorem red_lazy (sb : Prop) (r : NonceRec) (P : Party → AttemptPiece) (msg mu : Bytes)
    (hlt : ∀ p, r.last = some p → p < τ) (hl : ¬ (r.found.isSome = true ∨ sb)) (F : Res → ℝ≥0∞) :
    mean (lazyK H J a s τ τ (r.found.isSome = true ∨ sb) r P msg mu) F =
      mean (drawGiven J r.X (gOf r.X)) fun x => mean (unif (Vec 6 Fq)) fun b =>
        mean (onK H J a s (update r.X J x) P mu b) F := by
  unfold lazyK
  rcases hlast : r.last with _ | p
  · rw [if_pos (Or.inl rfl), mean_bind]
    simp only [kf_at H J a s τ true hl, refresh_none, PMF.pure_bind, mean_bind]
  · have hp := hlt p hlast
    rw [if_neg (by simp only [reduceCtorEq, Option.some.injEq, false_or, not_and]; intro h; omega)]
    simp only [kf_at H J a s τ true hl, if_true, hlast, refresh_lt J (show p < τ + 1 by omega), mean_bind, mean_map]
    exact mean_comm _ _ _

/-- At attempt `τ`, not late: both answers read the lacking piece drawn given the rounding, on a fresh sample. -/
theorem core_at (hh : Hides) (fresh : Bool) (sb : Prop) (r : NonceRec) (P : Party → AttemptPiece) (msg mu : Bytes)
    (hlt : ∀ p, r.last = some p → p < τ) (hl : ¬ (r.found.isSome = true ∨ sb)) (Ψ : Res → ℝ≥0∞)
    (hΨ : ∀ z z', Same H (Common.image a.2 s) mu r (r.found.isSome = true ∨ sb) z z' → Ψ z = Ψ z') :
    mean (piecesOf J (Op τ) sb r.last r.found r.X)
        (fun X => mean (KF H J a s τ fresh τ (r.found.isSome = true ∨ sb) { r with X := X } P msg mu) Ψ) =
      mean (lazyK H J a s τ τ (r.found.isSome = true ∨ sb) r P msg mu) fun z =>
        mean (piecesOf J (Op τ) sb (some τ) (foundAfter H (Common.image a.2 s) mu r z.2.1.1.1) z.1) fun X => Ψ (X, z.2) := by
  have hf : r.found = none := by
    rcases e : r.found with _ | f
    · rfl
    · exact absurd (Or.inl (by simp [e])) hl
  have hsb : ¬ sb := fun h => hl (Or.inr h)
  set D := drawGiven J r.X (gOf r.X) with hD
  -- the value at one sample, dither and piece, on each side
  set W : NoncePiece → Vec 6 Fq → Vec 6 (Fin 16) → View := fun x b u => viewOn H a.2 s J (update r.X J x) P mu b u with hW
  set Z : NoncePiece → Vec 6 Fq → Vec 6 (Fin 16) → Res := fun x b u =>
    (update r.X J x, ((W x b u, none), none), decide (LowE H a s mu ((W x b u).1, (W x b u).2.1))) with hZ
  set G : NoncePiece → Early → ℝ≥0∞ := fun x e => Ψ (update r.X J x, ((((e.1, e.2, 0) : View), none), none), false) with hG
  set A : NoncePiece → ℝ≥0∞ := fun x => mean (unif (Vec 6 Fq)) fun b => mean (unif (Vec 6 (Fin 16))) fun u =>
    if LowE H a s mu ((W x b u).1, (W x b u).2.1) then Ψ (Z x b u) else 0 with hA
  have hLx : ∀ x, (mean (unif (Vec 6 Fq)) fun b => mean (unif (Vec 6 (Fin 16))) fun u => Ψ (Z x b u)) =
      A x + mean (unif Early) fun e => if LowE H a s mu e then 0 else G x e := fun x => by
    rw [← mean_hides hh H a.2 s J (update r.X J x) P mu, hA, ← mean_add]
    refine congrArg _ (funext fun b => ?_)
    rw [← mean_add]
    refine congrArg _ (funext fun u => ?_)
    show Ψ (Z x b u) = (if LowE H a s mu ((W x b u).1, (W x b u).2.1) then Ψ (Z x b u) else 0) +
      (if LowE H a s mu ((W x b u).1, (W x b u).2.1) then 0 else G x ((W x b u).1, (W x b u).2.1))
    by_cases hp : LowE H a s mu ((W x b u).1, (W x b u).2.1)
    · rw [if_pos hp, if_pos hp, add_zero]
    · rw [if_neg hp, if_neg hp, zero_add]
      exact psi_low H a s hΨ (update r.X J x) (W x b u) hp
  set post : Res → ℝ≥0∞ := fun z =>
    mean (piecesOf J (Op τ) sb (some τ) (foundAfter H (Common.image a.2 s) mu r z.2.1.1.1) z.1) fun X => Ψ (X, z.2) with hpost
  have hRx : ∀ x ∈ D.support, (mean (unif (Vec 6 Fq)) fun b => mean (unif (Vec 6 (Fin 16))) fun u => post (Z x b u)) =
      A x + mean (unif Early) fun e => if LowE H a s mu e then 0 else mean D fun x' => G x' e := fun x hx => by
    rw [← mean_hides hh H a.2 s J (update r.X J x) P mu, hA, ← mean_add]
    refine congrArg _ (funext fun b => ?_)
    rw [← mean_add]
    refine congrArg _ (funext fun u => ?_)
    show post (Z x b u) = (if LowE H a s mu ((W x b u).1, (W x b u).2.1) then Ψ (Z x b u) else 0) +
      (if LowE H a s mu ((W x b u).1, (W x b u).2.1) then 0 else mean D fun x' => G x' ((W x b u).1, (W x b u).2.1))
    by_cases hp : LowE H a s mu ((W x b u).1, (W x b u).2.1)
    · rw [if_pos hp, if_pos hp, add_zero]
      have hfa : foundAfter H (Common.image a.2 s) mu r (W x b u) =
          some (decide (∀ i, InResponseWindow ((W x b u).2.2 i))) := by
        unfold foundAfter; rw [if_pos ⟨hf, hp⟩]
      show mean (piecesOf J (Op τ) sb (some τ) (foundAfter H (Common.image a.2 s) mu r (W x b u)) (update r.X J x))
        (fun X => Ψ (X, (Z x b u).2)) = Ψ (Z x b u)
      rw [hfa]
      unfold piecesOf Op
      rw [if_neg (by simp), mean_pure]
    · rw [if_neg hp, if_neg hp, zero_add]
      have hfa : foundAfter H (Common.image a.2 s) mu r (W x b u) = none := by
        unfold foundAfter; rw [if_neg (fun h => hp h.2), hf]
      show mean (piecesOf J (Op τ) sb (some τ) (foundAfter H (Common.image a.2 s) mu r (W x b u)) (update r.X J x))
        (fun X => Ψ (X, (Z x b u).2)) = mean D fun x' => G x' ((W x b u).1, (W x b u).2.1)
      rw [hfa]
      unfold piecesOf Op
      rw [if_pos (Or.inr ⟨rfl, by simp [hsb]⟩), mean_map, drawGiven_again hx]
      refine mean_congr _ fun x' _ => ?_
      rw [update_idem]
      exact psi_low H a s hΨ (update r.X J x') (W x b u) hp
  rw [red_pieces H J a s τ fresh sb r P msg mu hlt hl Ψ, red_lazy H J a s τ sb r P msg mu hlt hl]
  simp only [mean_onK]
  change (mean D fun x => mean (unif (Vec 6 Fq)) fun b => mean (unif (Vec 6 (Fin 16))) fun u => Ψ (Z x b u)) =
    mean D fun x => mean (unif (Vec 6 Fq)) fun b => mean (unif (Vec 6 (Fin 16))) fun u => post (Z x b u)
  rw [mean_congr _ fun x _ => hLx x, mean_congr _ fun x hx => hRx x hx, mean_add, mean_add]
  refine congrArg (fun c => mean D A + c) ?_
  rw [mean_comm, mean_const]
  refine congrArg _ (funext fun e => ?_)
  by_cases he : LowE H a s mu e
  · simp only [he, if_true, mean_const]
  · simp only [he, if_false]

/-- **The hypothesis on one attempt**, for either distinguisher against the lazy answers. -/
theorem core (hh : Hides) (fresh : Bool) (N : ℕ) :
    DeferCore H J N (Common.image a.2 s) (Op τ) (KF H J a s τ fresh) (lazyK H J a s τ) := by
  intro j sb r P msg mu _ hlt _ Ψ hΨ
  by_cases hl : (r.found.isSome = true ∨ sb)
  · have hpost : ∀ z : Res, piecesOf J (Op τ) sb (some j) (foundAfter H (Common.image a.2 s) mu r z.2.1.1.1) z.1 =
        PMF.pure z.1 := fun z => by
      unfold piecesOf Op
      rw [if_neg]
      rintro (h | ⟨-, h⟩)
      · exact Option.some_ne_none _ h
      · apply h
        rcases hl with h1 | h1
        · left; rw [foundAfter_of_isSome H _ mu h1]; exact h1
        · right; exact h1
    simp only [hpost, mean_pure]
    unfold lazyK piecesOf Op
    by_cases hc : r.last = none ∨ (r.last = some τ ∧ ¬(r.found.isSome = true ∨ sb))
    · rw [if_pos hc, if_pos hc, mean_map, mean_bind]
      refine mean_congr _ fun x _ => ?_
      rw [kf_late H J a s τ fresh j hl, kf_late H J a s τ true j hl]
    · rw [if_neg hc, if_neg hc, mean_pure, kf_late H J a s τ fresh j hl, kf_late H J a s τ true j hl]
  · by_cases hj : j = τ
    · rw [hj]
      exact core_at H J a s τ hh fresh sb r P msg mu (fun p hp => hj ▸ hlt p hp) hl Ψ hΨ
    · have hpost : ∀ z : Res, piecesOf J (Op τ) sb (some j) (foundAfter H (Common.image a.2 s) mu r z.2.1.1.1) z.1 =
          PMF.pure z.1 := fun z => by
        unfold piecesOf Op
        rw [if_neg]
        rintro (h | ⟨h, -⟩)
        · exact Option.some_ne_none _ h
        · exact hj (Option.some.inj h)
      simp only [hpost, mean_pure]
      unfold lazyK piecesOf Op
      simp only [kf_off H J a s τ _ hj hl]
      by_cases hc : r.last = none ∨ (r.last = some τ ∧ ¬(r.found.isSome = true ∨ sb))
      · rw [if_pos hc, if_pos hc, mean_map, mean_bind]
        rcases hc with h0 | ⟨h0, -⟩
        · refine mean_congr _ fun x _ => ?_
          simp only [h0, refresh_none]
        · cases fresh
          · simp only [h0, Bool.false_eq_true, if_false, if_true, refresh_ge J (lt_irrefl τ),
              refresh_lt J (Nat.lt_succ_self τ), PMF.pure_bind, mean_bind, mean_map]
            have e : ∀ x ∈ (drawGiven J r.X (gOf r.X)).support,
                (mean (drawGiven J (update r.X J x) (gOf (update r.X J x))) fun x' =>
                  mean (law (trueAttempt H J a.2 s (update (update r.X J x) J x') P mu : Gyre.Online.Closed Res)) Ψ) =
                mean (drawGiven J r.X (gOf r.X)) fun x' =>
                  mean (law (trueAttempt H J a.2 s (update r.X J x') P mu : Gyre.Online.Closed Res)) Ψ := fun x hx => by
              rw [drawGiven_again hx]; simp only [update_idem]
            rw [mean_congr _ e, mean_const]
          · rfl
      · rw [if_neg hc, if_neg hc, mean_pure]
        have hne : r.last ≠ some τ := fun e => hc (Or.inr ⟨e, hl⟩)
        cases fresh
        · simp only [Bool.false_eq_true, if_false, if_true, refresh_agree J τ r.X r.last hne]
        · rfl
end Core
end FlatDefer

/-- **On a uniform sample the two distinguishers of the detach phase have one law.** It needs only `Hides`. -/
theorem detachFlat_of (hh : Hides) : DetachFlat := by
  intro H expandA J N B τ
  dsimp only
  have h1 := pr_sampled H expandA J N B (ν := unif (Vec 6 Fq)) (fun _ b => b)
    (fun a s b => detachTestAns H J a s false τ b) _ fun a b => detachTest_eq H J expandA N B false τ a b
  have h2 := pr_sampled H expandA J N B (ν := unif (Vec 6 Fq)) (fun _ b => b)
    (fun a s b => detachTestAns H J a s true τ b) _ fun a b => detachTest_eq H J expandA N B true τ a b
  rw [h1, h2]
  refine congrArg (fun g => (Gyre.Online.overKeys expandA g).toReal) (funext fun a => funext fun s => ?_)
  unfold chance
  rw [detach_mix H J a s N false τ _ _ _ _ _ _, detach_mix H J a s N true τ _ _ _ _ _ _]
  have hOp : ∀ sb sb' f, FlatDefer.Op τ sb none f ↔ FlatDefer.Op τ sb' none f :=
    fun _ _ _ => ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
  have hNew : ∀ sb, FlatDefer.Op τ sb none none := fun _ => Or.inl rfl
  rw [val_defer H J N _ _ (FlatDefer.Op τ) hOp hNew (FlatDefer.core H J a s τ hh false N) (wins_redraw H _),
    val_defer H J N _ _ (FlatDefer.Op τ) hOp hNew (FlatDefer.core H J a s τ hh true N) (wins_redraw H _)]
end Stateless.Listed
