import LargeTables.Proof.Wire.Moves.BlindsTools
import LargeTables.Proof.Wire.Moves.Facts

/-! # Totals that read the blinds with an effect only -/
noncomputable section
namespace LargeTables.Wire.Moves.Blinds
open Common Finset Function Classical
open MoulinTables (Name)
open MoulinCores (Chal Blur)
open LargeTables.Wire.Rare (toCells)
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party) (B : Rec R) (j : p.Party) (J : Job R) (chals : List Chal)

/-- The sums at a position that shows. -/
def shown (v : View p) (i : ℕ) (b : Fin p.T → R.K) (k : Terms R × Terms R) : Terms R × Terms R := let β : R.K := if J.Passes v i then 1 else 0
  (fun l => ranked b v.list.signers l * (1 - β) + k.1 l, fun l => ranked b v.list.signers l * β + k.2 l)
def pair (v : View p) (i : ℕ) : Ops R (Terms R × Terms R) := do pure (← keysO C v.list.signers .lock v i, ← keysO C v.list.signers .next v i)
def tail (v : View p) (i : ℕ) (b : Fin p.T → R.K) : Ops R (Terms R × Terms R) :=
  if B.Shows C J chals j v i then shown J v i b <$> pair C v i else sample (unif _)
def gap (v : View p) : R.K := R.enc J.coin - (v.toss.map R.enc).getD 0
def total (get : Name → Ops R (Fin p.T → R.K)) : (l : Label p) → Ops R (l.Msg R)
  | .commit a => pure (J.sums C a)
  | .list _ => pure (R.enc J.coin)
  | .number v => if B.Last C (.number v) v.list.signers j then (if v.toss = some J.coin then keysO C v.list.signers .wrap v 0 else do
      let b ← get (position v 0).attempt; (fun k l => ranked b v.list.signers l * gap J v + k l) <$> keysO C v.list.signers .wrap v 0) else pure 0
  | .release v => do
    let b : Blinds R ← each 16 fun i => if B.Shows C J chals j v i.val then get (position v i).attempt else pure 0
    each 16 fun i => tail C B j J chals v i (b i)
def send (get : Name → Ops R (Fin p.T → R.K)) : Sender R := fun j l J chals B M => do rest C C' j l J chals B M (← total C B j J chals get l)
def fromCells (a : Name) : Ops R (Fin p.T → R.K) := op (.cell (.blind a))
def fresh (_ : Name) : Ops R (Fin p.T → R.K) := sample (unif _)

/-- The part of a total that a message reads. -/
def cutT : (l : Label p) → l.Msg R → l.Msg R
  | .number v, t => if B.Last C (.number v) v.list.signers j then cut v.list.signers t else 0
  | .release v, t => fun i => (cut v.list.signers (t i).1, cut v.list.signers (t i).2)
  | _, t => t
theorem rest_cut (l : Label p) (M : Mem R) (t : l.Msg R) : rest C C' j l J chals B M t = rest C C' j l J chals B M (cutT C B j l t) := by
  have e (u) : completed C B M j l J t u = completed C B M j l J (cutT C B j l t) u := by
    cases l with
    | number v =>
      funext x
      simp only [completed, Label.gather, cutT]
      split_ifs with a b <;> first | rfl | simp [cut, a]
    | release v =>
      funext i
      simp only [completed, Label.gather, cutT]
      refine Prod.ext (funext fun x => ?_) (funext fun x => ?_) <;> dsimp only <;> split_ifs with a b <;> first | rfl | simp [cut, a]
    | _ => rfl
  simp only [rest, e]
variable {C C' B j J chals}
theorem blur_rest {l : Label p} {M : Mem R} {g g' : Ops R (l.Msg R)}
    (h : Blur Cell.law (g.via toCells >>= fun t => pure (cutT C B j l t)) (g'.via toCells >>= fun t => pure (cutT C B j l t))) :
    Blur Cell.law ((g >>= rest C C' j l J chals B M).via toCells) ((g' >>= rest C C' j l J chals B M).via toCells) := by
  have e (g : Ops R (l.Msg R)) : (g >>= rest C C' j l J chals B M).via toCells =
      (g.via toCells >>= fun t => pure (cutT C B j l t)) >>= fun t => (rest C C' j l J chals B M t).via toCells := by
    simp only [via_bind, bind_assoc, pure_bind, ← rest_cut]
  rw [e, e]; exact h.left _
theorem any_release (v : View p) : (Label.release v).any R = unif (Fin 16 → Terms R × Terms R) := rfl

theorem blur_first (B : Rec R) (M : Mem R) (j : p.Party) (l : Label p) (J : Job R) (chals : List Chal) :
    Blur Cell.law (sendC (deadSend C C') j l J chals B M) (sendC (send C C' fromCells) j l J chals B M) := by
  have e : deadSend C C' j l J chals B M = ((if B.Last C l l.signers j then do pure (← blindsO l, ← allKeys C l) else pure (0, 0)) >>=
      fun x => veiled C B j J chals l (J.total C x.1 l x.2)) >>= rest C C' j l J chals B M := by
    simp only [deadSend, bind_assoc]; split_ifs <;> simp only [bind_assoc]
  rw [sendC, e]
  refine blur_rest ?_
  cases l with
  | commit a => split_ifs <;> exact .refl _
  | list l => split_ifs <;> exact .refl _
  | number v =>
    by_cases last : B.Last C (.number v) v.list.signers j
    · have last' : B.Last C (.number v) (Label.number v).signers j := last
      simp only [if_pos last', total, if_pos last, veiled, via_bind, via_pure, bind_assoc, pure_bind, allKeys]
      split_ifs with t
      · refine Blur.trans (Blur.right _ fun b => blur_eq ?_) (Blur.drop _ _)
        refine congrArg _ (funext fun k => congrArg (fun x => pure (cutT C B j (.number v) x)) (funext fun x => ?_))
        simp [Job.total, t]
      · refine blur_eq ?_
        simp only [blindsO, each_succ, if_true, Fin.succ_ne_zero, if_false, each_pure, via_bind, via_pure, bind_assoc, pure_bind, via_map, bind_map_left]
        rfl
    · have last' : ¬ B.Last C (.number v) (Label.number v).signers j := last
      simp only [if_neg last', total, if_neg last, veiled, via_bind, via_pure, pure_bind, cutT]
      exact .refl _
  | release v =>
    refine Blur.left ?_ _
    simp only [total, via_bind, via_each, via_ite, via_pure]
    refine Blur.trans ?_ (blur_fuse _ fun (i : Fin 16) b => (tail C B j J chals v i b).via toCells).symm
    by_cases last : B.Last C (.release v) v.list.signers j
    · have last' : B.Last C (.release v) (Label.release v).signers j := last
      simp only [if_pos last', veiled, via_bind, via_pure, bind_assoc, pure_bind, allKeys, blindsO, via_each, via_map, via_sample, any_release, via_ite]
      refine Blur.trans (p' := each 16 fun i : Fin 16 => (if Released v i then (op (.cell (.blind (position v i).attempt))).via toCells else pure 0) >>= fun b =>
        (pair C v i).via toCells >>= fun k => sample (unif (Terms R × Terms R)) >>= fun u => pure (if B.Shows C J chals j v i.val then shown J v i b k else u)) ?_ ?_
      · refine Blur.trans (Blur.right _ fun b => ?_) (blur_fuse _ _)
        simp only [pair, via_bind, via_pure]
        refine Blur.trans (Blur.right _ fun k => ?_) (blur_fuse _ _)
        rw [← bind_pure_comp]
        refine ((blur_unif 16).left _).trans (Blur.trans (Blur.right _ fun u => blur_eq ?_) (blur_fuse _ _))
        exact (each_pure _).symm
      · refine blur_each fun i => ?_
        by_cases s : B.Shows C J chals j v i.val
        · simp only [if_pos s, if_pos s.1, tail, via_map, fromCells]
          refine Blur.right _ fun b => ?_
          rw [← bind_pure_comp]
          exact Blur.right _ fun k => Blur.drop _ _
        · simp only [if_neg s, tail, pure_bind, via_sample, bind_pure]
          exact (Blur.drop _ _).trans (Blur.drop _ _)
    · have last' : ¬ B.Last C (.release v) (Label.release v).signers j := last
      have s (i : ℕ) : ¬ B.Shows C J chals j v i := fun s => last s.2.1
      simp only [if_neg last', veiled, via_bind, via_pure, pure_bind, via_map, via_sample, any_release, s, if_false, tail]
      exact (blur_eq (id_map _)).trans (blur_unif 16)

end LargeTables.Wire.Moves.Blinds
