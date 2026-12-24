import Rime.Mldsa87.Proof.Stamped.DrawStep
open Common.Hop Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Share.Draw
open Classical Finset Shared.Games Shared.GamesRime Common
open Function (update)
open Rime.Mldsa87.Stamped (Req Token)
attribute [local irreducible] accept narrow cells low
variable {ρ : Row} {W : World ρ.n} {g : Fix ρ W} {g' : Tbl ρ W} {G : Group (Gs ρ W)} {L : Place ρ → Stamped.Link ρ W}
  {L' : Place ρ → Link ρ W} {y : Place ρ} {used spent} {s : LS ρ W} {k : Fin ρ.n → Key} {ks : Key} {E : PieceSet (Gs ρ W) → Pair}
  {room : Room} {n : ℕ}
theorem le_shares {i : Fin ρ.n} {b : Token ρ W} {a : Tok ρ W} (m : Match b a) (ap : Calls.Apart s.1)
    (old : ∀ lab, (s.2 (i, .coins lab)).isSome → ∃ τ X j, τ ≠ b.tau ∧ (.coin τ X j, lab) ∈ s.1)
    (ct : Dig) (d : Fin ρ.K → Digits ρ) (p : Fin ρ.K → Option Pick) : let X := g (.s (.challenges ct (cts p)))
    Le g i k (each ρ.K fun j => (p j).elim (pure none) fun x => Stamped.share ⟨i, ks, E⟩ b X j (d j) x.c) s
      (unif (Fin ρ.K → Fin 64 → B 8)) fun z s' u => New i (.coin b.tau X) (fun j => g (.s (.coin b.tau X j))) .coins s ρ.K s' ∧
        ∀ j, z j = sharesAt (mix g g') i E k a ct d p u j := by
  intro X
  rw [unif_each]
  have := le_each (g := g) (i := i) (k := k) (New i (.coin b.tau X) (fun j => g (.s (.coin b.tau X j))) .coins s) ρ.K 0
    (fun j => (p j).elim (pure none) fun x => Stamped.share ⟨i, ks, E⟩ b X j (d j) x.c)
    (fun _ => unif (Fin 64 → B 8)) (fun j z _ u => z = (p j).elim none fun x => shareAt (mix g g') i E k a X u j (d j) x.c)
    (fun _ _ _ _ _ _ q => q) (fun j s' _ w => ?_) s ap .start
  · rw [Nat.zero_add] at this; exact this
  rw [Nat.zero_add] at w ⊢
  cases p j with
  | none => exact le_sure fun r hr _ _ _ => by obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨w.pass (.refl _) rfl, rfl⟩
  | some x =>
    simp only [Option.elim_some, Stamped.share]
    refine le_det (ev_H _ _) fun a' => ?_
    have e := w.empty (fun _ _ q => (Stamped.Point.coin.inj q).2.2) (fun _ _ => Use.coins.inj) a' fun o => by
      obtain ⟨τ, X', j', ne, q⟩ := old _ o
      exact ne (Stamped.Point.coin.inj (a'.1 _ List.mem_cons_self _ (List.mem_cons_of_mem _ (w.1.mem q)) rfl)).1.symm
    rw [← PMF.bind_pure (unif (Fin 64 → B 8)), ← PMF.map_id (unif (Fin 64 → B 8))]
    refine le_bind (le_own (s := ((.coin b.tau X j, g (.s (.coin b.tau X j))) :: s'.1, s'.2)) e id) ?_
    rintro _ _ v - - ⟨rfl, rfl⟩
    have w' := w.draw e v
    simp only [shareAt, m.2.1, m.2.2.1]
    split_ifs with ac
    · refine le_sure_pure (sure_bind (sure_H _) (sure_bind (sure_masks _ _) (sure_pure _))) fun K' gr =>
        ⟨⟨w'.1.trans gr, fun z o => (w'.2 z o).imp_right fun ⟨j', b, d, m⟩ => ⟨j', b, d, gr.mem m⟩⟩, Eq.trans ?_ (if_pos ac).symm⟩
      simp only [eval_bind, eval_pure, eval_masks g', add_assoc]
      rfl
    · exact le_pure ⟨w', (if_neg ac).symm⟩
theorem le_answers {i : Fin ρ.n} {b : Token ρ W} {a : Tok ρ W} (m : Match b a)
    (old : ∀ lab, (s.2 (i, .coins lab)).isSome → ∃ τ X j, τ ≠ b.tau ∧ (.coin τ X j, lab) ∈ s.1) (total D mu ct d) :
    Le g i k (Stamped.answers G ⟨i, ks, E⟩ b total D mu ct d) s (answersR (mix g g') G i E k a total D mu ct d)
      fun r s' r' => r = r' ∧ ∀ z, (s'.2 z).isSome → (s.2 z).isSome ∨ ∃ X j lab, z.2 = .coins lab ∧ (.coin b.tau X j, lab) ∈ s'.1 := by
  unfold Stamped.answers answersR
  refine le_sure_bind (picks_sure g' total D mu d).1 (picks_sure g' total D mu d).2 fun K₁ _ g₁ => ?_
  generalize picksR (mix g g') G total D mu d = p
  refine le_sure_bind (a := g (.s (.challenges ct (cts p)))) (sure_H _) rfl fun K₂ a₂ g₂ => ?_
  rw [PMF.map]
  refine le_bind (le_shares (g' := g') m a₂ (fun lab o => ?_) ct d p) fun z s' u _ _ ⟨w, q⟩ => ?_
  · obtain ⟨τ, X, j, ne, q⟩ := old lab o; exact ⟨τ, X, j, ne, (g₁.trans g₂).mem q⟩
  obtain rfl : z = sharesAt (mix g g') i E k a ct d p u := funext q
  exact le_pure ⟨rfl, fun z o => (w.2 z o).imp_right fun ⟨j, _, e, o'⟩ => ⟨_, j, _, by rw [e], o'⟩⟩
theorem step_sign (h : Fit used spent L L' s) (u sd ctr ctx M) :
    Le g y.1 k (Stamped.step G ⟨y.1, ks, E⟩ room (.sign u sd ctr ctx M) (L y)) s
    (stepR (mix g g') G y.1 E k room n (.sign u sd ctr ctx M) (L' y)) (After L L' y (.sign u sd ctr ctx M)) := by
  rcases e : (L y).other with _ | ⟨b, c⟩
  · simp only [Stamped.step, stepR, e, h.none y e]; exact le_pure (.stay h)
  obtain ⟨us, live, one, a, e', m⟩ := h.live y b c e
  cases c with
  | none => simp only [Stamped.step, stepR, e, e']; exact le_pure (.stay h)
  | some c =>
    obtain ⟨n₀, _, _, _, _, _, pad⟩ := a
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := id m
    simp only [Stamped.step, stepR, e, e']
    refine le_ite Iff.rfl (fun _ => ?_) fun _ => le_pure (.stay h)
    refine le_sure_bind (a := padsR (mix g g') G b.S c sd) (sure_each fun j => by split_ifs; exacts [sure_H _, trivial])
      (by rw [eval_each]; funext j; unfold padsR; split_ifs <;> rfl) fun K₁ _ g₁ => ?_
    refine le_ite Iff.rfl (fun _ => ?_) fun _ => le_pure (.gone (h.same g₁ rfl))
    generalize eD : mix g g' (.s (.stamp G.gid b.S (c.cms ·) c.total fun j => (padsR (mix g g') G b.S c sd j).2)) = D
    refine le_sure_bind (a := D) (sure_H _) eD fun K₂ _ g₂ => le_sure_bind (sure_muOf _ _) (eval_mu g' _) fun K₃ _ g₃ => ?_
    generalize format (B.bytes D ++ ctr.bytes ++ ctx) M = msg
    generalize muR (mix g g') G msg = mu
    refine le_sure_bind (a := mix g g' (.s (.session D mu))) (sure_H _) rfl fun K₄ _ g₄ => ?_
    have g₄' := g₁.trans (g₂.trans (g₃.trans g₄))
    refine le_ite Iff.rfl (fun _ => ?_) fun _ => le_pure (.gone (h.same g₄' rfl))
    refine le_sure_bind (a := fun j => mix g g' (.s (.digits D mu j))) (sure_each fun _ => sure_H _) (by rw [eval_each]; rfl)
      fun K₅ _ g₅ => ?_
    have h₅ := h.same (g₄'.trans g₅) rfl
    refine le_ite Iff.rfl (fun _ => ?_) fun _ => le_pure (.gone h₅)
    have new : s.2 (y.1, .abort b.tau) = none := by
      by_contra o; exact live (h.abort _ _ (Option.isSome_iff_ne_none.2 o))
    refine le_bind (le_own (s := (K₅, s.2)) new (low ρ.eb)) ?_
    rintro v _ _ - g₆ ⟨rfl, rfl⟩
    have h₆ := (h₅.spend e).grow g₆ fun z o => by
      by_cases q : z = (y.1, .abort b.tau)
      · subst q; exact .inr (.inr (.inr (.inl ⟨_, rfl, .inr rfl⟩)))
      · exact .inl (by simpa only [Function.update_of_ne q] using o)
    refine le_ite Iff.rfl (fun _ => le_pure ⟨rfl, rfl, _, _, h₆⟩) fun _ => ?_
    refine le_bind (le_answers (g' := g') m (fun lab o => ?_) _ _ _ _ _) fun r s' _ _ gr ⟨q, w⟩ => ?_
    · obtain ⟨τ, X, j, sp, q⟩ := h₅.coins y.1 lab (by simpa using o)
      exact ⟨τ, X, j, fun t => live (t ▸ sp), q⟩
    subst q
    exact le_pure ⟨rfl, rfl, _, _, h₆.grow gr fun z o => (w z o).imp_right fun ⟨X, j, lab, q, o'⟩ =>
      .inr (.inr (.inr ⟨_, X, j, lab, q, .inr rfl, o'⟩))⟩
theorem step_le (h : Fit used spent L L' s) (hn : room.commit → n < W.qC) (x : Req ρ W) :
    Le g y.1 k (Stamped.step G ⟨y.1, ks, E⟩ room x (L y)) s (stepR (mix g g') G y.1 E k room n x (L' y)) (After L L' y x) := by
  cases x
  exacts [step_offer h, step_commit h hn _ _ _, step_bind h _ _ _, step_sign h _ _ _ _ _]
end Rime.Mldsa87.Share.Draw
