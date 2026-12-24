import Rime.Mldsa87.Proof.BoxLateDefs
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Box.Late
open Classical Finset Function Shared.Games Common
open Rime.Mldsa87.Tokens (Head realHead lateHead)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Cn κ κ' : Type} {C' : PieceSet (Gs ρ W)} {O : Opener ρ Cn} {G : (z : Deep ρ W) → z.Ans}
  {n tk : Fin W.qC} {mu ct : Dig} {i : Fin ρ.n} {a : Slot ρ W} {S : SignerSet (Gs ρ W)} {H : Mat → PMF (Head ρ)} {sv : Mldsa87.Bound 13 → Prop}
theorem fixed_sample {β : Type} (p : PMF β) : fixed G (sample p) = p := PMF.bind_pure p
variable (G) in
def Tests (tk : Fin W.qC) (mu : Dig) : Prop :=
  Named tk mu (G (.gm (head mu))) ∧ low ρ.wb (G (.entry tk mu)).2 ∧ narrow (G (.entry tk mu)).1
theorem tested_pos (h : Tests G tk mu) : fixed G (tested tk mu) = PMF.pure (some (digitsAt G (tk, mu))) :=
  congrArg PMF.pure (if_pos h)
theorem tested_neg (h : ¬ Tests G tk mu) : fixed G (tested tk mu) = PMF.pure none := congrArg PMF.pure (if_neg h)
theorem fixed_picked (A : Mat) : fixed G (picked A a.total tk mu (digitsAt G (tk, mu))) = PMF.pure (pickedAt A G a (tk, mu)) :=
  fixed_eval G (noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_each fun _ =>
    noDraw_bind (noDraw_map _ (noDraw_call _)) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_pure _) fun _ => noDraw_pure _)
section
variable {r : Front ρ W (Kept ρ W)}
theorem held_idle (h : (r.book.may n tk mu).filter (fun _ => ¬ r.lost) = none ∨ ¬ Tests G tk mu) :
    fixed G (holding C' true H sv (.ask n tk mu) r) = PMF.pure (none, r) := by
  rcases e : (r.book.may n tk mu).filter (fun _ => ¬ r.lost) with _ | ⟨i, a⟩
  · simp only [holding, e]; rfl
  · have t : ¬ Tests G tk mu := h.resolve_left (by rw [e]; exact Option.some_ne_none _)
    simp only [holding, e, fixed_bind, tested_neg t, PMF.pure_bind, Option.elim, fixed_pure]
theorem held_ask (h : (r.book.may n tk mu).filter (fun _ => ¬ r.lost) = some (i, a)) (t : Tests G tk mu) (F) :
    mean (fixed G (holding C' true H sv (.ask n tk mu) r)) F =
    mean ((if n = tk then r.x.head tk else realHead r.k.A (r.x.body n)).late (digitsAt G (tk, mu))) fun v =>
      v.elim (F (some none, { r with book := r.book.stop n })) fun v =>
        mean (respond r.book r.x.bares n a (tk, mu) (r.share i a.S) v (pickedAt r.k.A G a (tk, mu)).1 (pickedAt r.k.A G a (tk, mu)).2)
          fun q => F (some (some q.1), { r with book := q.2.1, x := { r.x with bares := q.2.2 } }) := by
  simp only [holding, h, fixed_bind, tested_pos t, PMF.pure_bind, Option.elim, fixed_sample, mean_bind]
  refine mean_congr _ fun v _ => ?_
  rcases v with _ | v
  · exact mean_pure ..
  · simp only [fixed_bind, fixed_picked, PMF.pure_bind, fixed_map, fixed_sample, mean_map]
theorem held_off_idle {c} (h : (r.book.mayOff n ct).filter (fun _ => ¬ r.lost) = none) :
    fixed G (holding C' true H sv (.askOff n ct c) r) = PMF.pure (none, r) := by simp only [holding, h]; rfl
theorem held_off {c} (h : (r.book.mayOff n ct).filter (fun _ => ¬ r.lost) = some (i, S)) (F) :
    mean (fixed G (holding C' true H sv (.askOff n ct c) r)) F = mean (abortLaw ρ) fun stop =>
      if stop then F (some none, { r with book := r.book.stop n }) else
        mean (flags (fun k => (c k).filter (admissible ρ.filt)) (r.share i S) (r.x.body n).x) fun f =>
          F (some (some f), { r with book := r.book.note n (.inr ct) f }) := by
  simp only [holding, h, fixed_bind, fixed_sample, mean_bind]
  refine mean_congr _ fun v _ => ?_
  cases v
  · simp only [Bool.false_eq_true, if_false, fixed_map, fixed_sample, mean_map]
  · exact mean_pure ..
theorem held_commit_idle (h : r.fresh i S = none) : fixed G (holding C' true H sv (.commit i S) r) = PMF.pure (none, r) := by
  simp only [holding, h]; rfl
theorem held_commit (h : r.fresh i S = some n) (F) : mean (fixed G (holding C' true H sv (.commit i S) r)) F =
    mean (voidLaw ρ) fun void => if void then F (none, { r with book := r.book.made n none }) else
      if Leads i S then mean (H r.k.A) fun x => F (some (x.d, fun a => encode ρ.nu (x.D a)), { r with
        book := r.book.made n (some (i, S)), lost := decide (¬ ∀ k, sv (x.d k)), x := { r.x with head := update r.x.head n x } })
      else mean (bodies ρ true) fun b => F (some (shown r.k.A b),
        { r with book := r.book.made n (some (i, S)), x := { r.x with body := update r.x.body n b } }) := by
  simp only [holding, h, fixed_bind, fixed_sample, mean_bind]
  refine mean_congr _ fun v _ => ?_
  cases v
  · simp only [Bool.false_eq_true, if_false]
    split_ifs <;> simp only [fixed_map, fixed_sample, mean_map]
  · exact mean_pure ..
end
section
variable {r : Front ρ W (Staged ρ W)}
theorem staged_idle (h : (r.book.may n tk mu).filter (fun _ => ¬ r.lost) = none ∨ ¬ Tests G tk mu) :
    fixed G (staging C' O .real (.ask n tk mu) r) = PMF.pure (none, r) := by
  rcases e : (r.book.may n tk mu).filter (fun _ => ¬ r.lost) with _ | ⟨i, a⟩
  · simp only [staging, e]; rfl
  · have t : ¬ Tests G tk mu := h.resolve_left (by rw [e]; exact Option.some_ne_none _)
    simp only [staging, e, fixed_bind, tested_neg t, PMF.pure_bind, Option.elim, fixed_pure]
theorem staged_ask (h : (r.book.may n tk mu).filter (fun _ => ¬ r.lost) = some (i, a)) (t : Tests G tk mu) (F) :
    mean (fixed G (staging C' O .real (.ask n tk mu) r)) F = mean ((r.x.img n).stops O) fun stop =>
      if stop then F (some none, { r with book := r.book.stop n }) else mean (reply O .real r n tk mu i a (digitsAt G (tk, mu))
        (pickedAt r.k.A G a (tk, mu)).1 (pickedAt r.k.A G a (tk, mu)).2) F := by
  simp only [staging, h, fixed_bind, tested_pos t, PMF.pure_bind, Option.elim, fixed_sample, mean_bind]
  refine mean_congr _ fun v _ => ?_
  cases v
  · simp only [Bool.false_eq_true, if_false, fixed_bind, fixed_picked, PMF.pure_bind, fixed_sample]
  · exact mean_pure ..
theorem staged_off_idle {c} (h : (r.book.mayOff n ct).filter (fun _ => ¬ r.lost) = none) :
    fixed G (staging C' O .real (.askOff n ct c) r) = PMF.pure (none, r) := by simp only [staging, h]; rfl
theorem staged_off {c} (h : (r.book.mayOff n ct).filter (fun _ => ¬ r.lost) = some (i, S)) (F) :
    mean (fixed G (staging C' O .real (.askOff n ct c) r)) F = mean (abortLaw ρ) fun stop =>
      if stop then F (some none, { r with book := r.book.stop n }) else
        mean (each ρ.K fun k => ((c k).filter (admissible ρ.filt)).elim (pure false) fun c =>
          flag ρ .real r.k.A c (r.share i S) ((r.x.img n).cell O r.k.A k 0)) fun f =>
          F (some (some f), { r with book := r.book.note n (.inr ct) f }) := by
  simp only [staging, h, fixed_bind, fixed_sample, mean_bind]
  refine mean_congr _ fun v _ => ?_
  cases v
  · simp only [Bool.false_eq_true, if_false, fixed_map, fixed_sample, mean_map]
  · exact mean_pure ..
theorem staged_commit_idle (h : r.fresh i S = none) : fixed G (staging C' O .real (.commit i S) r) = PMF.pure (none, r) := by
  simp only [staging, h]; rfl
theorem staged_commit (h : r.fresh i S = some n) (F) : mean (fixed G (staging C' O .real (.commit i S) r)) F =
    mean (voidLaw ρ) fun void => if void then F (none, { r with book := r.book.made n none }) else
      mean (makeLaw O r.k.A (imageLaw ρ .real r.k.A) (Leads i S)) fun x => F (some x.1, { r with
        book := r.book.made n (some (i, S)), lost := decide (Leads i S ∧ ¬ ∀ k, O.serves (x.1.1 k))
        x := { r.x with img := update r.x.img n x.2 } }) := by
  simp only [staging, h, fixed_bind, fixed_sample, mean_bind]
  refine mean_congr _ fun v _ => ?_
  cases v
  · simp only [Bool.false_eq_true, if_false, fixed_map, fixed_sample, mean_map]
  · exact mean_pure ..
end
theorem common_put (x : Call ρ W) (s : Front ρ W κ) (y : κ') : fixed G (common C' x (put s y)) =
    PMF.pure ((Hop.eval G (common C' x s)).1, put (Hop.eval G (common C' x s)).2 y) := by
  cases x with
  | ct tk mu | digits tk mu k | offset tk mu k =>
    by_cases h : (s.book.slots tk).isSome <;> simp only [common, put, h, if_true, Bool.false_eq_true, if_false] <;> rfl
  | deal img =>
    simp only [common, Front.deal, put, eval_pure, fixed_pure]
    congr 1
    by_cases h : s.asked = true ∧ s.img = none
    · simp only [h, and_self, if_true]
    · simp only [h, if_false]
  | load i E =>
    obtain ⟨k, asked, img, sh, lost, book, x⟩ := s
    simp only [common, Front.load, put, eval_pure, fixed_pure]
    congr 1
    rcases img with _ | img
    · rfl
    · dsimp only
      by_cases h : i ∉ W.C ∧ sh i = none
      · simp only [h, not_false_eq_true, and_self, if_true]
        split_ifs <;> rfl
      · simp only [h, if_false]
  | _ => rfl
end Rime.Mldsa87.Box.Late
