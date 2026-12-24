import Rime.BoundSessions.Proof.Sessions.ShareDrawStep
open Common.Hop
noncomputable section
namespace Rime.BoundSessions.Share.Draw
open Classical Finset Shared.Games Shared.GamesRime Common
open Function (update Injective)
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
attribute [local irreducible] gaussianSample accept
variable {ρ : Row} {W : World ρ.n} {g : Fix ρ W} {g' : Table ρ W} {G : Group (Gs ρ W)} {L : Place ρ → Masked.Link ρ W}
  {L' : Place ρ → Link ρ W} {y : Place ρ} {used spent} {s : LS ρ W} {k : Fin ρ.n → Key} {ks : Key} {E : PieceSet (Gs ρ W) → Pair}
  {room : Room} {n : ℕ}
theorem le_sure_pure {α β : Type} {i : Fin ρ.n} {p : Masked.Z ρ W α} {b : β} {Post} (h : Sure g i k s.2 p)
    (h' : ∀ K', Grow s (K', s.2) → Post (eval (tab g i k s.2) p) (K', s.2) b) : Le g i k p s (.pure b) Post := by
  rw [← bind_pure p]
  exact le_sure_bind h rfl fun K' _ gr => le_pure (h' K' gr)
def first (j : Fin 64) : Fin 160 := .ofNat _ j
theorem first_inj : Injective first := fun a b h => by
  have := congrArg Fin.val h
  simp only [first, Fin.val_ofNat] at this
  omega
theorem le_shares {i : Fin ρ.n} {u salt} (h : Fit g G used spent L L' s) (us : used i u salt) (live : ¬ spent u salt) (ap : Calls.Apart s.1)
    (c : Masked.Session ρ W) (a : Tok ρ) (p : Fin ρ.K → Option Pick) :
    let τ := tauAt g G i u salt; let X := g (.s (.challenges c.ssid (cts p)))
    Le g i k (each ρ.K fun j => (p j).elim (pure none) fun x => Masked.share ⟨i, ks, E⟩ c.S (valuesOf (g := g) G i u salt a) X j x.c) s
      (unif (Fin ρ.K → Fin 64 → B 8)) fun z s' b => New i (.coin τ X) (fun j => g (.s (.coin τ X j))) .coins s ρ.K s' ∧
        ∀ j, z j = sharesAt (mix g g') i E k c a p b j := by
  intro τ X
  rw [unif_each]
  have := le_each (g := g) (i := i) (k := k) (New i (.coin τ X) (fun j => g (.s (.coin τ X j))) .coins s) ρ.K 0
    (fun j => (p j).elim (pure none) fun x => Masked.share ⟨i, ks, E⟩ c.S (valuesOf (g := g) G i u salt a) X j x.c)
    (fun _ => unif (Fin 64 → B 8)) (fun j z _ b => z = (p j).elim none fun x => shareAt (mix g g') i E k c a X b j x.c)
    (fun _ _ _ _ _ _ q => q) (fun j s' _ w => ?_) s ap .start
  · rw [Nat.zero_add] at this; exact this
  rw [Nat.zero_add] at w ⊢
  cases p j with
  | none => exact le_sure fun r hr _ _ _ => by obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨w.pass (.refl _) rfl, rfl⟩
  | some x =>
    simp only [Option.elim_some, Masked.share]
    refine le_det (ev_H _ _) fun a' => ?_
    have e := w.empty (fun _ _ q => (Masked.Point.coin.inj q).2.2) (fun _ _ => Use.coins.inj) a' fun o => by
      obtain ⟨u', t, X', j', b, d, m⟩ := h.coins i _ o
      have sub {e} (q : e ∈ s.1) := List.mem_cons_of_mem (.coin τ X j, g (.s (.coin τ X j))) (w.1.mem q)
      have := (Masked.Point.coin.inj (a'.1 _ List.mem_cons_self _ (sub m) rfl)).1
      obtain ⟨rfl, rfl⟩ := tau_inj a' (sub (h.took i u salt us).2) (sub (h.took i u' t b).2) this
      exact live d
    rw [← PMF.bind_pure (unif (Fin 64 → B 8))]
    refine le_bind (Post := fun v s'' b => b = v ∘ first ∧ s'' = ((.coin τ X j, g (.s (.coin τ X j))) :: s'.1,
        update s'.2 (i, .coins (g (.s (.coin τ X j)))) (some v)))
      (le_couple (unif (Fin 160 → B 8)) _ (· ∘ first) (ev_own (s := (_, s'.2)) e) (unif_restrict first_inj).symm fun _ _ => ⟨rfl, rfl⟩) ?_
    rintro v _ _ - - ⟨rfl, rfl⟩
    have w' := w.draw e v
    split_ifs with ac
    · refine le_sure_pure (sure_bind (sure_H _) (sure_bind (sure_masks _ _) (sure_pure _))) fun K' gr =>
        ⟨⟨w'.1.trans gr, fun z o => (w'.2 z o).imp_right fun ⟨j', b, d, m⟩ => ⟨j', b, d, gr.mem m⟩⟩, Eq.trans ?_ (if_pos ac).symm⟩
      simp only [eval_bind, eval_pure, eval_masks g', add_assoc]
      rfl
    · exact le_pure ⟨w', (if_neg ac).symm⟩
theorem step_sign (h : Fit g G used spent L L' s) (u sd) :
    Le g y.1 k (Masked.step G ⟨y.1, ks, E⟩ room (.sign u sd) (L y)) s
    (stepR (mix g g') G y.1 E k room n (.sign u sd) (L' y)) (After g G L L' y (.sign u sd)) := by
  rcases e : (L y).other with _ | ⟨⟨u', salt⟩, c⟩
  · simp only [Masked.step, stepR, e, h.none y e]; exact le_pure (.stay h)
  obtain ⟨us, one, a, e', hold⟩ := h.live y u' salt c e
  cases c with
  | none => simp only [Masked.step, stepR, e, e']; exact le_pure (.stay h)
  | some c =>
    simp only [Masked.step, stepR, e, e']
    refine le_ite Iff.rfl (fun q => ?_) fun _ => le_pure (.stay h)
    obtain rfl : u' = u := q
    refine le_sure_bind (a := padsR (mix g g') G c sd) (sure_each fun j => by split_ifs; exacts [sure_H _, trivial])
      (by rw [eval_each]; funext j; unfold padsR; split_ifs <;> rfl) fun K₁ _ g₁ => ?_
    refine le_ite Iff.rfl (fun _ => ?_) fun _ => le_pure (.gone (h.same g₁ rfl))
    refine le_sure_bind (sure_picks _ _ _) (eval_picks' g' c sd) fun K₂ _ g₂ => ?_
    generalize picksR (mix g g') G c sd = p
    refine le_ite Iff.rfl (fun _ => ?_) fun _ => le_pure (.gone (h.same (g₁.trans g₂) rfl))
    refine le_sure_bind (a := g (.s (.challenges c.ssid (cts p)))) (sure_H _) rfl fun K₃ _ g₃ =>
      le_sure_bind (values_sure hold).1 (values_sure hold).2 fun K₄ a₄ g₄ => ?_
    have h₄ := h.same (g₁.trans (g₂.trans (g₃.trans g₄))) rfl
    rw [PMF.map]
    refine le_bind (le_shares (g' := g') h₄ us (fun o => (h.gone _ _ o).2 y _ e) a₄ c a p) fun z s' b _ _ ⟨w, q⟩ => ?_
    obtain rfl : z = sharesAt (mix g g') y.1 E k c a p b := funext q
    refine le_pure ⟨rfl, rfl, used, _, ((h₄.drop y).spend us fun x c' o => ?_).grow w.1 fun z o => ?_⟩
    · by_cases d : x = y
      · subst d; simp at o
      · rw [Function.update_of_ne d] at o; exact d (one x c' o)
    · rcases w.2 z o with o' | ⟨j, -, rfl, o'⟩
      · exact .inl o'
      · exact .inr (.inr (.inr ⟨u', salt, _, j, _, rfl, us, .inr ⟨rfl, rfl⟩, o'⟩))
theorem step_le (h : Fit g G used spent L L' s) (x : Req ρ W) : Le g y.1 k (Masked.step G ⟨y.1, ks, E⟩ room x (L y)) s
    (stepR (mix g g') G y.1 E k room n x (L' y)) (After g G L L' y x) := by
  cases x
  exacts [step_offer h, step_commit h _ _, step_reveal h _ _ _ _ _ _ _, step_sign h _ _]
end Rime.BoundSessions.Share.Draw
