import Gyre.Party.Many.Proof.DeliverDet
/-! # A delivery keeps the relation, from its runs on fixed coins -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped ENNReal
open Gyre.Keyed (Key Digest)
open Gyre.Records.Typed (In)
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop}

/-- The delivery in the game with drawn secrets draws the dealer's secrets and the coins of signatures. -/
theorem mean_deliver {g dec} {v : Locks p K} {X : Drawn.State p} {n b q} (short : ¬ 2 ^ 62 ≤ b.length) (hq : X.procs[n]? = some q)
    (F : _ → ℝ≥0∞) : mean (fixed (fun _ => ()) (Drawn.answer κ K v.ids g H E Ends dec wd v.toVault (.deliver n b) X)) F =
      mean (unif (Seed → Seed32)) fun R => mean (unif (Draws p)) fun k => F (deliverL κ H E Ends g v X n q b k R) := by
  simp only [Drawn.answer, if_neg short, hq, Option.elim_some]
  rw [mean_comm]
  unfold deliverL walletOf
  rcases e : q.member.1.phase with _ | _ | _ | _
  · rw [mean_unif_prod]
    simp only [mean_unif_prod]
    exact (mean_bind _ _ _).trans (congrArg _ (funext fun _ => (mean_bind _ _ _).trans (congrArg _ (funext fun _ =>
      (mean_bind _ _ _).trans (congrArg _ (funext fun _ => mean_map _ _ _))))))
  all_goals dsimp only; rw [mean_const]; exact mean_map _ _ _
theorem delivers_of (hD : Det) {dec n b} (hC : Coded wd p) (hκ : Sizes κ) : MoveMirrors (p := p) κ K H E Ends dec (.deliver n b) :=
  moves_placed fun gt gp v z X d s bk ground pl m _ _ sg _ => by
  have stay : Coupled (fun l r => (r.1.1.2.twin ∨ Twin κ r.1.2) ∨ (l.1 = r.1.1.1 ∧ Mirror H E Ends gt gp v z.toSeeds l.2 r.1.1.2 r.1.2 r.2)) 1 0
      (.pure ((throw .outOfTurn : Except Abort Bytes), X)) (.pure (((throw .outOfTurn, d), s), bk)) := Coupled.pure (.inr ⟨rfl, m⟩)
  by_cases short : 2 ^ 62 ≤ b.length
  · simp only [Drawn.answer, answerB, short, if_true]; exact stay
  rcases hq : X.procs[n]? with _ | q
  · simp only [Drawn.answer, answerB, if_neg short, hq, deliverT, rt_get,
      List.getElem?_eq_none (m.procs.1 ▸ List.getElem?_eq_none_iff.1 hq)]
    exact stay
  simp only [answerB, if_neg short]
  intro F F' top hF
  have det (R sign) := hD p κ K gt gp z H E Ends v X ⟨d, s, bk, R⟩ n b q sign hC hκ ground pl m sg hq (not_le.1 short)
  have real := coins_couple gt z ((((deliverT κ K wd H E Ends n b).run d).via (onTable κ gp)).serve
    (Records.Typed.answer enc (mat E) su H E z.public) s) bk (fun r => min (⨆ a, F a) (F' r))
    (fun r => if r ∈ (rt H E gt gp z (tabSvc z) (deliverT κ K wd H E Ends n b) d s bk).support then F' r else ⊤)
    (fun r => (min_le_left _ _).trans (iSup_le top)) fun r r' k => by
      split_ifs with hr
      swap
      · exact le_top
      rcases k with rfl | ⟨l, e, bad⟩
      · exact min_le_right _ _
      obtain ⟨R, hR⟩ := real_support gt z _ _ r' hr
      obtain ⟨out, law, facts⟩ := det R 0
      obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ((congrArg (r' ∈ PMF.support ·) law).mp hR)
      refine (min_le_left _ _).trans (iSup_le fun a => hF a _ (.inl (.inl ?_)))
      rcases tw : (out k).2.d.twin with _ | _
      · obtain ⟨⟨l', e', nd⟩, -⟩ := facts k tw
        exact absurd (List.append_cancel_right (e'.symm.trans e) ▸ nd) bad
      · rfl
  rw [mean_deliver short hq]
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
    · exact .inr ((facts k tw).2 rfl two)
  · exact .inl (.inl tw)
end Gyre.Party.Many
