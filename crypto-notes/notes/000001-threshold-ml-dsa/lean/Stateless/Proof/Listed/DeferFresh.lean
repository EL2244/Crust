import Stateless.Proof.Listed.Defer
import Stateless.Proof.Listed.Detach
import Stateless.Proof.Listed.Pr
/-! # Every attempt on a lacking nonce piece of its own

Once every attempt after the first on a nonce draws a fresh lacking piece with the nonce's rounding, the first may too
(`FreshEq`). Two uses of `val_defer` meet at the answer `kStar`, which draws a fresh lacking piece for each attempt that is not
late, and keeps the piece that it used. Before the first attempt on a nonce the piece is read only through the rounding, so
the last game of the detach phase has the law of `kStar` (the redraw of nonces with no attempt). After an attempt, neither
`kStar` nor the first game of the mask phase reads the stored piece but through the rounding, so the two have one law (the
redraw of every nonce). -/
noncomputable section
namespace Stateless.Listed
open Classical Finset Function Common Common.Regularity
open LowerBounds.Exact (law fixedHash)
open Nunatak (NoncePiece View cOf)
open scoped BigOperators ENNReal

namespace FreshDefer
section Answers
variable (H : Bytes → Out) (J : Party) (L : ℕ) (a : Rho × Mat) (s : Pair)

theorem law_idealLate (X : Party → NoncePiece) :
    law (idealLate X : Gyre.Online.Closed Res) = (unif View).map fun v => (X, ((v, none), none), false) := by
  unfold idealLate
  rw [Gyre.Online.law_bind, Gyre.Online.law_sample, ← PMF.bind_pure_comp]
  exact congrArg _ (funext fun v => Gyre.Online.law_pure _)

theorem kern_mask0 (j : ℕ) (late : Prop) (r : NonceRec) (P : Party → AttemptPiece) (msg mu : Bytes) :
    Kern.of (maskAns H J L a s 0) j late r P msg mu = if late then law (idealLate r.X : Gyre.Online.Closed Res) else
      (prep.real H a.2 s (J, r.X) (gOf r.X) P mu).map fun o => (r.X, o, false) := by
  unfold Kern.of maskAns
  by_cases hl : late
  · rw [if_pos hl, if_pos hl]
  · rw [if_neg hl, if_neg hl, if_neg (Nat.not_lt_zero j), Gyre.Online.law_bind, Gyre.Online.law_sample,
      ← PMF.bind_pure_comp]
    exact congrArg _ (funext fun o => Gyre.Online.law_pure _)

/-- An answer that draws a fresh lacking nonce piece, with the nonce's rounding, for each attempt that is not late and keeps
it; a late attempt is ideal, and on a nonce with no attempt it keeps a fresh piece too. -/
def kStar : Kern := fun _ late r P _ mu =>
  if late then
    (if r.last = none then (drawGiven J r.X (gOf r.X)).bind fun x => law (idealLate (update r.X J x) : Gyre.Online.Closed Res)
     else law (idealLate r.X : Gyre.Online.Closed Res))
  else (drawGiven J r.X (gOf r.X)).bind fun x => law (trueAttempt H J a.2 s (update r.X J x) P mu : Gyre.Online.Closed Res)
end Answers
end FreshDefer

namespace FreshDefer
section Cores
variable (H : Bytes → Out) (J : Party) (L : ℕ) (a : Rho × Mat) (s : Pair) (N : ℕ) (t : Vec 6 Fq)

theorem refreshLaw_none (d : ℕ) (X : Party → NoncePiece) : refreshLaw J d X none = PMF.pure X := by
  unfold refreshLaw; rw [if_neg (by simp)]

theorem refreshLaw_lt {d p : ℕ} (hp : p < d) (X : Party → NoncePiece) :
    refreshLaw J d X (some p) = (drawGiven J X (gOf X)).map (update X J) := by
  unfold refreshLaw; rw [if_pos (by simpa using hp)]

/-- **The first step.** Before its first attempt a nonce's lacking piece is read only through its rounding, so the last game
of the detach phase, after a redraw of the nonces with no attempt, answers as `kStar`. -/
theorem core_detach : DeferCore H J N t (fun _ last _ => last = none) (Kern.of (detachAns H J a s N)) (kStar H J a s) := by
  intro j sb r P msg mu hj hp hf Ψ hΨ
  have hR : ∀ z : Res, mean (piecesOf J (fun _ last _ => last = none) sb (some j) (foundAfter H t mu r z.2.1.1.1) z.1)
      (fun X => Ψ (X, z.2)) = Ψ z := fun z => by
    unfold piecesOf; rw [if_neg (Option.some_ne_none j), mean_pure]
  simp only [hR]
  simp only [kern_detach]
  unfold kStar
  rcases hlast : r.last with _ | p
  · simp only [piecesOf]
    rw [if_pos trivial, mean_map]
    by_cases hl : r.found.isSome ∨ sb
    · simp only [if_pos hl, if_pos trivial, mean_bind]
    · simp only [if_neg hl, mean_bind, refreshLaw_none, PMF.pure_bind]
  · have hpN : p < N := lt_trans (hp p hlast) hj
    unfold piecesOf
    rw [if_neg (by simp), mean_pure]
    by_cases hl : r.found.isSome ∨ sb
    · simp only [if_pos hl, if_neg (Option.some_ne_none p)]
    · simp only [if_neg hl, refreshLaw_lt J hpN, PMF.bind_map, mean_bind]
      rfl
end Cores
end FreshDefer

namespace FreshDefer
section Cores2
variable (H : Bytes → Out) (J : Party) (L : ℕ) (a : Rho × Mat) (s : Pair) (N : ℕ) (t : Vec 6 Fq)

/-- **The second step.** After an attempt neither `kStar` nor the first game of the mask phase reads the stored piece but
through the rounding, so a redraw of every nonce moves across an attempt from one to the other. -/
theorem core_mask : DeferCore H J N t (fun _ _ _ => True) (Kern.of (maskAns H J L a s 0)) (kStar H J a s) := by
  intro j sb r P msg mu hj hp hf Ψ hΨ
  simp only [piecesOf, if_pos trivial, mean_map, kern_mask0]
  unfold kStar
  by_cases hl : r.found.isSome ∨ sb
  · simp only [if_pos hl, law_idealLate, mean_map]
    rcases hlast : r.last with _ | p
    · rw [if_pos rfl, mean_bind]
      simp only [mean_map]
      calc _ = mean (unif View) (fun v => mean (drawGiven J r.X (gOf r.X)) fun x =>
              Ψ (update r.X J x, ((v, none), none), false)) := mean_comm _ _ _
        _ = _ := by
          rw [← mean_const (drawGiven J r.X (gOf r.X)) (mean (unif View) fun v => mean (drawGiven J r.X (gOf r.X)) fun x =>
              Ψ (update r.X J x, ((v, none), none), false))]
          refine mean_congr _ fun x hx => mean_congr _ fun v _ => ?_
          rw [drawGiven_again hx]
          simp only [update_idem]
    · rw [if_neg (Option.some_ne_none p)]
      simp only [mean_map]
      exact mean_comm _ _ _
  · simp only [if_neg hl, mean_bind, law_trueAttempt, mean_map]
    calc _ = mean (drawGiven J r.X (gOf r.X)) (fun x => mean (drawGiven J r.X (gOf r.X)) fun x' =>
            mean (unif AttemptPiece) fun p => Ψ (update r.X J x, settle H a.2 s J (update r.X J x') (update P J p) mu, false)) :=
          mean_congr _ fun x hx => by
            rw [drawGiven_again hx]
            simp only [update_idem]
      _ = mean (drawGiven J r.X (gOf r.X)) (fun x' => mean (unif AttemptPiece) fun p => mean (drawGiven J r.X (gOf r.X))
            fun x => Ψ (update r.X J x, settle H a.2 s J (update r.X J x') (update P J p) mu, false)) := by
          rw [mean_comm]
          exact congrArg _ (funext fun x' => mean_comm _ _ _)
      _ = _ := mean_congr _ fun x' hx' => congrArg _ (funext fun p => by
          rw [drawGiven_again hx']
          simp only [update_idem])
end Cores2
end FreshDefer

/-- **Every attempt on a lacking nonce piece of its own** (`FreshEq`). The last game of the detach phase and the first game of
the mask phase have one chance. It takes no hypothesis on the attempt. -/
theorem freshEq : FreshEq := by
  intro H expandA J N L B
  show (World.plain H expandA).Pr (gameWith H expandA J N B fun a s => detachAns H J a s N) =
    (World.plain H expandA).Pr (gameWith H expandA J N B fun a s => maskAns H J L a s 0)
  rw [pr_gameWith, pr_gameWith]
  refine congrArg (fun f => (Gyre.Online.overKeys expandA f).toReal) (funext fun a => funext fun s => ?_)
  unfold chance
  exact (val_defer H J N _ _ (fun _ last _ => last = none) (fun _ _ _ => Iff.rfl) (fun _ => rfl)
    (FreshDefer.core_detach H J a s N _) (wins_redraw H _) _).trans
    (val_defer H J N _ _ (fun _ _ _ => True) (fun _ _ _ => Iff.rfl) (fun _ => trivial)
      (FreshDefer.core_mask H J L a s N _) (wins_redraw H _) _).symm
end Stateless.Listed
