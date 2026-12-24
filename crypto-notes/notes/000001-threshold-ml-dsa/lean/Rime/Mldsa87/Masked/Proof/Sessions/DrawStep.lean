import Rime.Mldsa87.Masked.Proof.Sessions.DrawLeft
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Share.Draw
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.MaskedForm.Masked (Wraps Req)
attribute [local irreducible] gaussianSample
variable {ρ : Row} {W : World ρ.n} (g : Fix ρ W) (g' : Table ρ W) (G : Group (Gs ρ W))
  (L : Place ρ → Masked.Link ρ W) (L' : Place ρ → Link ρ W) (y : Place ρ)
def After (x : Req ρ W) (a : Option x.Rep × Masked.Link ρ W × List (Note (Gs ρ W))) (s : LS ρ W) (b : Result x) : Prop :=
  a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ ∃ used spent, Fit g G used spent (update L y a.2.1) (update L' y b.2.1) s
variable {g g' G L L' y} {used spent} {s : LS ρ W} {k : Fin ρ.n → Key} {ks : Key} {E : PieceSet (Gs ρ W) → Pair} {room : Room} {n : ℕ}
theorem After.stay {x : Req ρ W} (h : Fit g G used spent L L' s) : After g G L L' y x (none, L y, []) s (none, L' y, []) :=
  ⟨rfl, rfl, used, spent, by rwa [update_eq_self, update_eq_self]⟩
theorem After.gone {x : Req ρ W} (h : Fit g G used spent L L' s) :
    After g G L L' y x (none, { L y with other := none }, []) s (none, { L' y with other := none }, []) :=
  ⟨rfl, rfl, used, spent, h.drop y⟩
theorem le_ite {α β : Type} {i : Fin ρ.n} {c c' : Prop} {d : Decidable c} {d' : Decidable c'} {p p' : Masked.Z ρ W α} {P P' : PMF β} {Post}
    (e : c ↔ c') (h : c → Le g i k p s P Post) (h' : ¬ c → Le g i k p' s P' Post) :
    Le g i k (@ite _ c d p p') s (@ite _ c' d' P P') Post := by
  by_cases x : c
  · rw [if_pos x, if_pos (e.1 x)]; exact h x
  · rw [if_neg x, if_neg fun z => x (e.2 z)]; exact h' x
theorem step_offer (h : Fit g G used spent L L' s) : Le g y.1 k (Masked.step G ⟨y.1, ks, E⟩ room .offer (L y)) s
    (stepR (mix g g') G y.1 E k room n .offer (L' y)) (After g G L L' y .offer) := by
  simp only [Masked.step, stepR]
  split_ifs
  · rw [PMF.map]
    refine le_bind (le_offer g' s) ?_
    rintro u _ _ a - ⟨rfl, r, rfl⟩
    exact le_pure ⟨rfl, rfl, used, spent, h.fresh y a⟩
  · exact le_pure (.stay h)

theorem le_nonces {i : Fin ρ.n} {u salt} (h : Fit g G used spent L L' s) (new : ∀ t, ¬ used i u t) (a : Calls.Apart s.1)
    (m : (.token G.gid i u salt, tauAt g G i u salt) ∈ s.1) :
    let τ := tauAt g G i u salt; let lab := fun j => g (.s (.nonce τ j))
    Le g i k (each ρ.K fun j => Masked.H (.nonce τ j) >>= fun l => gaussianSample (32 * ρ.V, 1) (ρ.V, 1) <$> Masked.own (.nonce l)) s
      (unif (Fin ρ.K → Strings)) fun x s' X => New i (.nonce τ) lab .nonce s ρ.K s' ∧
        ∀ j, x j = gaussianSample (32 * ρ.V, 1) (ρ.V, 1) (X j) ∧ s'.2 (i, .nonce (lab j)) = some (X j) := by
  intro τ lab
  rw [unif_each]
  have := le_each (g := g) (i := i) (k := k) (New i (.nonce τ) lab .nonce s) ρ.K 0
    (fun j => Masked.H (.nonce τ j) >>= fun l => gaussianSample (32 * ρ.V, 1) (ρ.V, 1) <$> Masked.own (.nonce l)) (fun _ => unif Strings)
    (fun j x s' X => x = gaussianSample (32 * ρ.V, 1) (ρ.V, 1) X ∧ s'.2 (i, .nonce (lab j)) = some X)
    (fun j x s s' X gr q => ⟨q.1, gr.2 _ _ q.2⟩) (fun j s' _ w => ?_) s a .start
  · simpa only [Nat.zero_add] using this
  rw [Nat.zero_add] at w ⊢
  refine le_det (ev_H _ _) fun a' => ?_
  have e := w.empty (fun _ _ q => (Masked.Point.nonce.inj q).2) (fun _ _ => Use.nonce.inj) a' fun o => by
    obtain ⟨u', t, j', b, c⟩ := h.nonce i _ o
    have sub {e} (q : e ∈ s.1) := List.mem_cons_of_mem (.nonce τ j, lab j) (w.1.mem q)
    have := (Masked.Point.nonce.inj (a'.1 _ List.mem_cons_self _ (sub c) rfl)).1
    exact new t (tau_inj a' (sub m) (sub (h.took i u' t b).2) this ▸ b)
  exact le_couple (unif Strings) (fun X => (gaussianSample (32 * ρ.V, 1) (ρ.V, 1) X, (.nonce τ j, lab j) :: s'.1,
    update s'.2 (i, .nonce (lab j)) (some X))) id
    ((ev_map ..).trans ((congrArg _ (ev_own (s := ((.nonce τ j, lab j) :: s'.1, s'.2)) e)).trans (PMF.map_comp ..))) (PMF.map_id _).symm fun X _ => ⟨w.draw e X, rfl, update_self ..⟩

theorem le_values (h : Fit g G used spent L L' s) {u} (salt) (c : (L y).offer = some u) :
    let τ := tauAt g G y.1 u salt
    Le g y.1 k (Masked.values G ⟨y.1, ks, E⟩ u salt) s ((unif (Fin ρ.K → Strings)).bind fun X => (unif Seed).bind fun d => .pure (X, d))
      fun v s' b => v = ⟨τ, fun j => gaussianSample (32 * ρ.V, 1) (ρ.V, 1) (b.1 j), b.2, (g (.s (.commit G.gid y.1 b.2))).1, (g (.s (.commit G.gid y.1 b.2))).2⟩ ∧
        Fit g G (fun i v t => used i v t ∨ i = y.1 ∧ u = v ∧ salt = t) spent (update L y ⟨none, (L y).other⟩)
          (update L' y ⟨none, (L' y).other⟩) s' ∧
        (∀ j, s'.2 (y.1, .nonce (g (.s (.nonce τ j)))) = some (b.1 j)) ∧ s'.2 (y.1, .abort τ) = some b.2 := by
  intro τ
  have new := (h.offered y u c).2.1
  unfold Masked.values
  refine le_det (ev_H _ _) fun a₀ => ?_
  set s₀ : LS ρ W := ((.token G.gid y.1 u salt, τ) :: s.1, s.2)
  have h₀ : Fit g G used spent L L' s₀ := h.same ⟨List.suffix_cons _ _, fun _ _ => id⟩ rfl
  have h₁ := h₀.take y c List.mem_cons_self
  refine le_bind (le_nonces h₀ (new _) a₀ List.mem_cons_self) fun x s₁ X a₁ g₁ ⟨w, q⟩ => ?_
  obtain rfl : x = fun j => gaussianSample (32 * ρ.V, 1) (ρ.V, 1) (X j) := funext fun j => (q j).1
  have e : s₁.2 (y.1, .abort τ) = none := by
    by_contra o
    rcases w.2 _ (Option.isSome_iff_ne_none.2 o) with o | ⟨_, _, ⟨⟩, _⟩
    obtain ⟨u', t, b, d⟩ := h.sd _ _ o
    exact new _ t (tau_inj a₀ List.mem_cons_self (h₀.took _ u' t b).2 d ▸ b)
  have own : Le g y.1 k (Masked.own (.abort τ)) s₁ (unif Seed) fun d s' d' => d = d' ∧ s' = (s₁.1, update s₁.2 (y.1, .abort τ) (some d)) :=
    le_couple (unif Seed) _ id (ev_own e) (PMF.map_id _).symm fun _ _ => ⟨rfl, rfl⟩
  refine le_bind own ?_
  rintro d _ _ - g₂ ⟨rfl, rfl⟩
  have h₂ := h₁.grow (g₁.trans g₂) fun z o => by
    by_cases b : z = (y.1, .abort τ)
    · subst b; exact .inr (.inr (.inl ⟨u, salt, rfl, .inr ⟨rfl, rfl, rfl⟩⟩))
    · rcases w.2 z (by simpa only [update_of_ne b] using o) with o' | ⟨j, -, rfl, o'⟩
      · exact .inl o'
      · exact .inr (.inl ⟨u, salt, j, _, rfl, .inr ⟨rfl, rfl, rfl⟩, o'⟩)
  exact le_det (ev_H _ _) fun _ => le_pure ⟨rfl, h₂.same ⟨List.suffix_cons _ _, fun _ _ => id⟩ rfl,
    fun j => g₂.2 _ _ (q j).2, update_self ..⟩
theorem step_commit (h : Fit g G used spent L L' s) (u salt) : Le g y.1 k (Masked.step G ⟨y.1, ks, E⟩ room (.commit u salt) (L y)) s
    (stepR (mix g g') G y.1 E k room n (.commit u salt) (L' y)) (After g G L L' y (.commit u salt)) := by
  simp only [Masked.step, stepR]
  refine le_ite (by rw [h.offer]) (fun c => ?_) fun _ => le_pure (.stay h)
  have new := (h.offered y u c.1).2.1
  let Q (b : (Fin ρ.K → Strings) × Seed) : PMF (Result (.commit u salt : Req ρ W)) :=
    if ∀ j, (gaussianSample (32 * ρ.V, 1) (ρ.V, 1) (b.1 j)).isSome then (offerR (mix g g')).map fun u' =>
      let a := tokR (mix g g') G y.1 n (fun j => (gaussianSample (32 * ρ.V, 1) (ρ.V, 1) (b.1 j)).getD 0) b.2
      (some (a.cm, a.sw, u'), ⟨u', some ((u, a), none)⟩, [.offer, .commit])
    else .pure (none, { L' y with offer := none }, [.commit])
  convert le_bind (Q := Q) (le_values h salt c.1) ?_ using 1
  · simp only [nonces, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Q]
    refine congrArg _ (funext fun X => ?_)
    rw [comp_apply]
    split_ifs
    · rfl
    · exact (PMF.bind_const _ _).symm
  rintro _ s₁ ⟨X, d⟩ - - ⟨rfl, h₁, cx, cd⟩
  refine le_ite Iff.rfl (fun v => ?_) fun _ => le_pure ⟨rfl, rfl, _, _, h₁⟩
  rw [PMF.map]
  refine le_bind (le_offer g' _) ?_
  rintro u' _ _ a₄ - ⟨rfl, r, rfl⟩
  have h₃ := h₁.other y (some ((u, salt), none))
    (some ((u, tokR (mix g g') G y.1 n (fun j => (gaussianSample (32 * ρ.V, 1) (ρ.V, 1) (X j)).getD 0) d), none)) (fun e => nomatch e) (by
      rintro _ _ _ ⟨⟩
      refine ⟨.inr ⟨rfl, rfl, rfl⟩, fun o => ?_, fun x' t c' o => ?_, _, rfl, fun j => ⟨X j, cx j, ?_⟩, cd, rfl⟩
      · obtain ⟨i, t, o⟩ := (h.gone u o).1; exact new i t o
      · have : (L x').other = some ((u, t), c') := by by_cases b : x' = y <;> simpa [b] using o
        exact (new _ t (h.live x' u t c' this).1).elim
      · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (v j)
        dsimp only at hz; simp only [tokR, hz, Option.getD_some])
  have h₄ := h₃.fresh y a₄
  simp only [update_idem, update_self] at h₄
  exact le_pure ⟨rfl, rfl, _, _, h₄⟩

theorem step_reveal (h : Fit g G used spent L L' s) (u S cms sealed ctx M) :
    Le g y.1 k (Masked.step G ⟨y.1, ks, E⟩ room (.reveal u S cms sealed ctx M) (L y)) s
    (stepR (mix g g') G y.1 E k room n (.reveal u S cms sealed ctx M) (L' y)) (After g G L L' y (.reveal u S cms sealed ctx M)) := by
  rcases e : (L y).other with _ | ⟨⟨u', salt⟩, c⟩
  · simp only [Masked.step, stepR, e, h.none y e]; exact le_pure (.stay h)
  obtain ⟨us, one, a, e', hold⟩ := h.live y u' salt c e
  cases c with
  | some c => simp only [Masked.step, stepR, e, e']; exact le_pure (.stay h)
  | none =>
    simp only [Masked.step, stepR, e, e']
    rw [apply_ite PMF.pure]
    refine le_ite Iff.rfl (fun c => ?_) fun _ => le_pure (.stay h)
    obtain rfl := c.1
    refine le_sure_bind (values_sure hold).1 (values_sure hold).2 fun K₁ _ g₁ => ?_
    rw [apply_ite PMF.pure]
    refine le_ite Iff.rfl (fun _ => ?_) fun _ => le_pure (.gone (h.same g₁ rfl))
    refine le_sure_bind (sure_digest _ _) (eval_mu g' _) fun K₂ _ g₂ => le_sure_bind (sure_H _) rfl fun K₃ _ g₃ => ?_
    have h₃ := h.same (g₁.trans (g₂.trans g₃)) rfl
    rw [apply_ite PMF.pure, apply_ite pure]
    refine le_ite Iff.rfl (fun _ => le_pure ⟨rfl, rfl, used, spent, h₃.other y _ _ (fun e => nomatch e) ?_⟩) fun _ => le_pure (.gone h₃)
    rintro _ _ _ ⟨⟩
    exact ⟨us, fun o => (h.gone _ o).2 y _ _ e, one, a, rfl, hold⟩
end Rime.Mldsa87.MaskedForm.Share.Draw
