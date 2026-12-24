import HelpedWhiteout.Proof.MaskLayer
/-! # Each step of the veiled or summed game beside the same step of the layer over the box -/
noncomputable section
namespace HelpedWhiteout.Mask
open Common Common.Hop Classical Finset Function Sessions
variable {G : Setting} {g : (z : Pt G ⊕ Slot G) → LowAns G z} {b : Bool} {t : Box G} {K' K : Mid G}
  (i₀ : Given G) (F : Party G → Share G)

theorem fixed_piece (x : Label G) : fixed (side g) (cellPiece x) = .pure (G.draw (whole g (.inl (.inr (.piece x))))) := rfl
theorem real_lend (π S J j y) : fixed (cells g) (Sums.real (.lend π S J j y : Ask G)) = .pure (y - ∑ i ∈ S, cells g (.hand π j i)) := by
  refine (fixed_eval _ ?_).trans ?_
  · exact noDraw_bind (noDraw_row _ fun _ => noDraw_call _) fun _ => trivial
  simp only [Sums.real, eval_bind, eval_row, eval_pure, eval_call]
  rw [sum_congr rfl fun i h => if_pos h]
theorem real_answer (π S J i θ x) : fixed (cells g) (Sums.real (.answer π S J i θ x : Ask G)) =
    .pure (x + ∑ j ∈ J, cells g (.hand π j i) + signed S i fun j => cells g (.mask π θ (min i j) (max i j))) := by
  refine (fixed_eval _ ?_).trans ?_
  · exact noDraw_bind (noDraw_row _ fun _ => noDraw_call _) fun _ => noDraw_bind (noDraw_row _ fun _ => noDraw_call _) fun _ => trivial
  simp only [Sums.real, eval_bind, eval_row, eval_pure, eval_call]
  rw [sum_congr rfl fun i h => if_pos h, signed_congr fun j h => if_pos h]
theorem link_lend (n : Near b t K' K) (j : Party G) (β : Shape G) (k : ℕ)
    (ok : ∀ y, Sums.Ok t (.lend (β.rid, k) (β.S \ G.C) ((β.M \ β.S) \ G.C) j y)) :
    Link (whole g) (below g b) (((coded b i₀ F).lend j β k).run K') (((masked i₀ F).lend j β k).run K) t fun x y t' =>
      x.1 = y.1 ∧ Near b t' x.2 y.2 ∧ ∃ u z, t' = t.after (.lend (β.rid, k) (β.S \ G.C) ((β.M \ β.S) \ G.C) j u) z := by
  cases b
  · refine Link.bind (link_side t (C := Eq) (.same _)) ?_
    rintro y _ _ ⟨rfl, rfl⟩
    refine Link.bind (link_ask (C := Eq) (ok _) (.same _)) ?_
    rintro δ _ _ ⟨rfl, rfl⟩
    exact .pure ⟨rfl, ⟨n.shut, n.known, n.seen, n.cells, n.lost, n.y, n.said,
      fun e => by rw [n.owed e]; dsimp only [Sums.State.after]; congr; exact Subsingleton.elim _ _⟩, _, _, rfl⟩
  · show Both (fixed _ ((·, K') <$> lent i₀.a.2 onCell (β.rid, k, j) (β.S \ G.C))) (lawWith _ (_ >>= _) t) _
    rw [fixed_map, fixed_eval _ (noDraw_lent _ (cell := onCell) (fun _ => noDraw_call _) _ _), eval_lent, lawWith_seq, below_second, fixed_piece,
      PMF.pure_map, PMF.pure_map, PMF.pure_bind, lawWith_map, below_ask g _ (ok _), if_pos rfl, real_lend, PMF.pure_map, PMF.pure_map]
    exact .pure ⟨rfl, ⟨n.shut, n.known, n.seen, n.cells, n.lost, n.y, nofun, nofun⟩, _, _, rfl⟩
theorem link_answer (n : Near b t K' K) (i : Party G) (β : Shape G) (rq : Request G) (sd : Party G → Seed)
    (ok : ∀ θ x, Sums.Ok t (.answer (rq.rid, rq.k) (β.S \ G.C) ((β.M \ β.S) \ G.C) i θ x)) :
    Link (whole g) (below g b) (((coded b i₀ F).answer i β rq sd).run K') (((masked i₀ F).answer i β rq sd).run K) t fun x y t' =>
      x.1 = y.1 ∧ Near b t' x.2 y.2 ∧
        (t' = t ∨ ∃ θ u z, t' = t.after (.answer (rq.rid, rq.k) (β.S \ G.C) ((β.M \ β.S) \ G.C) i θ u) z) := by
  have look := link_side (b := b) t (par_looked (g := g) i₀.a.2 β rq sd K' K n)
  cases b
  · refine Link.bind look ?_
    rintro ⟨o, K'⟩ ⟨_, K⟩ _ ⟨⟨⟨⟩, n⟩, rfl⟩
    rcases o with _ | ⟨ct, c⟩
    · exact .pure ⟨rfl, n, .inl rfl⟩
    dsimp only [Option.elim] at n ⊢
    by_cases p : G.Peak c
    swap
    · rw [if_pos p, if_neg p]; exact .pure ⟨rfl, n, .inl rfl⟩
    rw [if_neg (not_not.2 p), if_pos p]
    refine Link.bind (link_ask (C := Eq) (ok _ _) ?_) ?_
    · rw [n.said rfl, n.owed rfl, n.y]
      simp only [Bool.false_eq_true, if_false, Sums.ideal]
      split_ifs <;> exact .same _
    · rintro z _ _ ⟨rfl, rfl⟩
      exact .pure ⟨rfl, ⟨n.shut, n.known, n.seen, n.cells, n.lost, n.y, fun e => by rw [n.said e]; rfl,
        fun e => by rw [n.owed e, n.y]; dsimp only [Sums.State.after]; congr; exact Subsingleton.elim _ _⟩, .inr ⟨_, _, _, rfl⟩⟩
  · refine Link.bind look ?_
    rintro ⟨o, K'⟩ ⟨_, K⟩ _ ⟨⟨⟨⟩, n⟩, rfl⟩
    rcases o with _ | ⟨ct, c⟩
    · exact .pure ⟨rfl, n, .inl rfl⟩
    dsimp only [Option.elim] at n ⊢
    by_cases p : G.Peak c
    swap
    · rw [if_neg p, if_neg p]; exact .pure ⟨rfl, n, .inl rfl⟩
    rw [if_pos p, if_pos p, Link, fixed_bind, fixed_eval _ (noDraw_handsIn (cell := onCell) (fun _ => noDraw_call _) _ _ _ _ _), eval_handsIn, PMF.pure_bind,
      lawWith_map, below_ask g _ (ok _ _), if_pos rfl, real_answer, PMF.pure_map, PMF.pure_map, n.y, add_assoc _ (∑ j ∈ _, _)]
    exact .pure ⟨rfl, ⟨n.shut, n.known, n.seen, n.cells, n.lost, n.y, nofun, nofun⟩, .inr ⟨_, _, _, rfl⟩⟩
theorem link_step (few : #G.C < G.T) {L : Log G} (inv : L.Inv) (tie : Tied L t) (n : Near b t K' K) (x : Call G) :
    Link (whole g) (below g b) (Sessions.step (coded b i₀ F) x (L, K')) (Sessions.step (masked i₀ F) x (L, K)) t fun x y t' =>
      x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ Tied x.2.1 t' ∧ Near b t' x.2.2 y.2.2 := by
  cases x with
  | h y =>
    refine Link.map ((link_side t (C := Eq) (.same _)).mono ?_)
    rintro _ _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl, tie, n⟩
  | com x sd =>
    have : Both (fixed (whole g) (onCom K'.cells x sd)) (fixed (side g) (onCom K.cells x sd)) Eq := by
      rw [fixed_onCom, n.cells]; exact .same _
    refine Link.map ((link_side t this).mono ?_)
    rintro _ _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl, tie, n⟩
  | lend j β k =>
    simp only [Sessions.step]; split_ifs with c
    swap; · exact .pure ⟨rfl, rfl, tie, n⟩
    refine Link.map ((link_lend i₀ F n j β k fun y => ⟨tie.keeps c.1 k, honest few c.1, c.2.1, mt (tie.lent ..).1 c.2.2⟩).mono ?_)
    rintro x y _ ⟨e, n, u, z, rfl⟩
    refine ⟨congrArg some e, rfl, ⟨?_, fun π i => ?_, tie.said⟩, n⟩
    · dsimp only [Sums.State.after]; exact tie.named List.mem_cons_self (fun _ => List.mem_cons_of_mem _) k
    obtain ⟨d, k'⟩ := π
    simp only [Sums.State.after, List.mem_cons, tie.lent, Prod.mk.injEq, and_assoc]
  | commit i β k =>
    simp only [Sessions.step]; split_ifs with c
    swap; · exact .pure ⟨rfl, rfl, tie, n⟩
    refine Link.map ((link_side t (par_shutting (β.rid, k, i) K' K n)).mono ?_)
    rintro ⟨v, x⟩ ⟨_, y⟩ _ ⟨⟨⟨⟩, n⟩, rfl⟩
    refine ⟨rfl, rfl, ⟨fun π e m => ?_, tie.lent, tie.spent fun u e => by rw [c.2.2] at e; cases e⟩, n⟩
    obtain ⟨β', x, y⟩ := tie.sets π e m
    exact ⟨β', List.mem_cons_of_mem _ x, y⟩
  | bind i β rq =>
    simp only [Sessions.step]
    rcases e₀ : L.token (rq.rid, rq.k, i) with _ | u₀
    · exact .pure ⟨rfl, rfl, tie, n⟩
    simp only [Option.elim]; split_ifs with c
    swap; · exact .pure ⟨rfl, rfl, tie, n⟩
    refine Link.map ((link_side t (par_showing i₀.a.2 G.piece i rq u₀.sent K' K n)).mono ?_)
    rintro ⟨v, x⟩ ⟨_, y⟩ _ ⟨⟨⟨⟩, n⟩, rfl⟩
    exact ⟨rfl, rfl, ⟨tie.sets, tie.lent, tie.spent fun u e s => by rw [e₀] at e; cases e; exact s⟩, n⟩
  | answer i β k sd =>
    simp only [Sessions.step]
    rcases e₀ : L.token (β.rid, k, i) with _ | u₀
    · exact .pure ⟨rfl, rfl, tie, n⟩
    simp only [Option.elim]
    rcases e₁ : u₀.bound with _ | rq
    · exact .pure ⟨rfl, rfl, tie, n⟩
    dsimp only; split_ifs with c
    swap; · exact .pure ⟨rfl, rfl, tie, n⟩
    obtain ⟨β₀, c1, c2, c3, -, -, c6⟩ := inv.token _ u₀ e₀
    obtain rfl : β₀ = β := c.1.2.2.2 β₀ c1 c2
    obtain ⟨c7, -, c8⟩ := c6 rq e₁
    obtain ⟨r1, r2⟩ : rq.rid = β₀.rid ∧ rq.k = k := by simp only [Prod.mk.injEq] at c7; exact ⟨c7.1.symm, c7.2.1.symm⟩
    have ok (θ x) : Sums.Ok t (.answer (rq.rid, rq.k) (β₀.S \ G.C) ((β₀.M \ β₀.S) \ G.C) i θ x) := by
      refine ⟨r1 ▸ tie.keeps c.1 _, c3, fun θ m => ?_, fun j m => (tie.lent ..).2 ((inv.bound.2 _ _ _ c8).2.2.2.2 j m)⟩
      obtain ⟨u, e, s⟩ := tie.said _ _ _ m
      rw [r1, r2, e₀] at e; cases e; exact c.2 s
    refine Link.map ((link_answer i₀ F n i β₀ rq sd ok).mono ?_)
    rintro ⟨v, x⟩ ⟨_, y⟩ t' ⟨⟨⟩, n, e⟩
    refine ⟨rfl, rfl, ?_, n⟩
    have spent := tie.spent (x := (β₀.rid, k, i)) (v := ⟨u₀.sent, some rq, true⟩) fun _ _ _ => rfl
    obtain rfl | ⟨θ, u, z, rfl⟩ := e
    · exact ⟨tie.sets, tie.lent, spent⟩
    refine ⟨?_, tie.lent, fun π j θ' m => (List.mem_cons.1 m).elim (fun e => ?_) (spent π j θ')⟩
    · dsimp only [Sums.State.after]; rw [r1]; exact tie.named c1 (fun _ => id) _
    cases e
    exact ⟨_, by rw [r1, r2]; exact update_self .., rfl⟩
end HelpedWhiteout.Mask
