import Gyre.Party.Bridge.Proof.DeliverDet
import Gyre.Party.Bridge.Proof.All
/-! # A delivery keeps the relation, from its runs on fixed coins -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped ENNReal
open Gyre.Keyed (Key Digest Primitives Seeds Service Book)
open Gyre.Keyed.Typed (In)
variable {p : Setup} {κ : Fixed} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop}

/-- The delivery in the game with drawn secrets draws the dealer's secrets and the coins of signatures. -/
theorem mean_deliver {g ids} {X : Drawn.State p} {n b q} (short : ¬ 2 ^ 62 ≤ b.length) (hq : X.procs[n]? = some q) (F : _ → ℝ≥0∞) :
    mean (fixed (fun _ => ()) (Drawn.answer κ g H E Ends wd ids (.deliver n b) X)) F =
      mean (unif (Seed → Seed32)) fun R => mean (unif (Draws p)) fun k => F (deliverL κ H E Ends g ids X n q b k R) := by
  simp only [Drawn.answer, if_neg short, hq, Option.elim_some]
  rw [mean_comm]
  unfold deliverL walletOf
  rcases e : q.member.phase with _ | _ | _ | _
  · rw [mean_unif_prod]
    simp only [mean_unif_prod]
    exact (mean_bind _ _ _).trans (congrArg _ (funext fun _ => (mean_bind _ _ _).trans (congrArg _ (funext fun _ =>
      (mean_bind _ _ _).trans (congrArg _ (funext fun _ => mean_map _ _ _))))))
  all_goals dsimp only; rw [mean_const]; exact mean_map _ _ _
theorem delivers_of (hD : Det) : Delivers := by
  intro p κ H E Ends n b ok hC hκ gt gp ids z X d s bk root m
  have m₀ := m.marks [] (t := d.twin) id
  rw [rightMove_eq, rt_answerM, Env.closed, Env.law_fixed]
  have stay : Coupled (fun l r => ((r.1.1.2.twin ∨ r.1.2.forged) ∨ Twin κ r.1.2) ∨ (l.1 = r.1.1.1 ∧ Mirror κ H E Ends gt gp z l.2 r.1.1.2 r.1.2 r.2)) 1 0
      (.pure ((throw .outOfTurn : Except Abort Bytes), X)) (PMF.map (fun r : ((Except Abort Bytes × Desk p) × TState p κ) × TBook p κ =>
        (((r.1.1.1, { r.1.1.2 with twin := r.1.1.2.twin || d.twin }), r.1.2), r.2)) (.pure (((throw .outOfTurn, { d with signed := [] }), s), bk))) := by
    rw [PMF.pure_map]; exact Coupled.pure (.inr ⟨rfl, m.marks _ fun e => by simp [e]⟩)
  by_cases short : 2 ^ 62 ≤ b.length
  · simp only [Drawn.answer, answerB, if_pos short]; exact stay
  rcases hq : X.procs[n]? with _ | q
  · simp only [Drawn.answer, answerB, if_neg short, hq, deliverT, rt_get,
      List.getElem?_eq_none (m.procs.2.1 ▸ List.getElem?_eq_none_iff.1 hq)]
    exact stay
  simp only [answerB, if_neg short]
  intro F F' top hF
  have det (R sign) := hD p κ gt gp z H E Ends ids X ⟨{ d with signed := [] }, s, bk, R⟩ n b q sign ok hC hκ root m₀ rfl hq (not_le.1 short)
  let G (r : ((Except Abort Bytes × Desk p) × TState p κ) × TBook p κ) := F' (((r.1.1.1, { r.1.1.2 with twin := r.1.1.2.twin || d.twin }), r.1.2), r.2)
  have real := coins_couple gt z ((((deliverT κ wd H E Ends n b).run { d with signed := [] }).via (onTable κ gp)).serve
    (Gyre.Keyed.Typed.answer enc (mat E) su H E z.public) s) bk (fun r => min (⨆ a, F a) (G r))
    (fun r => if r ∈ (rt H E gt gp z (realSvc z) (deliverT κ wd H E Ends n b) { d with signed := [] } s bk).support then G r else ⊤)
    (fun r => (min_le_left _ _).trans (iSup_le top)) fun r r' k => by
      split_ifs with hr
      swap
      · exact le_top
      rcases k with rfl | ⟨l, e, bad⟩
      · exact min_le_right _ _
      obtain ⟨R, hR⟩ := real_support gt z _ _ r' hr
      obtain ⟨out, law, facts⟩ := det R 0
      obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ((congrArg (r' ∈ PMF.support ·) law).mp hR)
      refine (min_le_left _ _).trans (iSup_le fun a => hF a _ (.inl (.inl (.inl ?_))))
      rcases tw : (out k).2.d.twin with _ | _
      · obtain ⟨⟨l', e', nd⟩, -⟩ := facts k tw
        exact absurd (List.append_cancel_right (e'.symm.trans e) ▸ nd) bad
      · simp [tw]
  rw [mean_deliver short hq, mean_map]
  refine le_trans ?_ (real.trans_eq (congrArg (1 * · + 0) (mean_congr _ fun r hr => if_pos hr)))
  rw [mean_bind]
  refine mean_mono _ fun R _ => ?_
  obtain ⟨out, law, facts⟩ := det (fun _ => coinsOf R) R
  refine le_trans ?_ (congrArg (mean · _) law).ge
  rw [mean_map]
  refine mean_mono _ fun k _ => le_min (le_iSup F _) (hF _ _ ?_)
  rcases tw : (out k).2.d.twin with _ | _
  · by_cases two : Twin κ (out k).2.s
    · exact .inl (.inr two)
    · obtain ⟨e, mir⟩ := (facts k tw).2 rfl two
      exact .inr ⟨e, mir.marks _ fun q => absurd (tw.symm.trans q) nofun⟩
  · exact .inl (.inl (.inl (by simp [tw])))
end Gyre.Party.Bridge
