import Rime.BoundSessions.Proof.Sessions.ShareDrawLeft
noncomputable section
namespace Rime.BoundSessions.Share.Draw
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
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
    exact le_pure ⟨rfl, rfl, used, spent, h.fresh y⟩
  · exact le_pure (.stay h)

theorem le_nonces {i : Fin ρ.n} {u salt} (h : Fit g G used spent L L' s) (new : ¬ used i u salt) (a : Calls.Apart s.1)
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
    obtain ⟨rfl, rfl⟩ := tau_inj a' (sub m) (sub (h.took i u' t b).2) this
    exact new b
  exact le_couple (unif Strings) (fun X => (gaussianSample (32 * ρ.V, 1) (ρ.V, 1) X, (.nonce τ j, lab j) :: s'.1,
    update s'.2 (i, .nonce (lab j)) (some X))) id
    ((ev_map ..).trans ((congrArg _ (ev_own (s := ((.nonce τ j, lab j) :: s'.1, s'.2)) e)).trans (PMF.map_comp ..))) (PMF.map_id _).symm fun X _ => ⟨w.draw e X, rfl, update_self ..⟩

theorem le_values (h : Fit g G used spent L L' s) {u} (salt : Salt ρ W) (new : ¬ used y.1 u salt)
    (hr : ∃ d, (.handle salt.2, d) ∈ s.1) :
    let τ := tauAt g G y.1 u salt
    Le g y.1 k (Masked.values G ⟨y.1, ks, E⟩ u salt) s ((unif (Fin ρ.K → Strings)).bind fun X => (unif Seed).bind fun d => .pure (X, d))
      fun v s' b => v = ⟨τ, fun j => gaussianSample (32 * ρ.V, 1) (ρ.V, 1) (b.1 j), b.2, (g (.s (.commit G.gid y.1 b.2))).1, (g (.s (.commit G.gid y.1 b.2))).2⟩ ∧
        Fit g G (fun i v t => used i v t ∨ i = y.1 ∧ u = v ∧ salt = t) spent L L' s' ∧
        (∀ j, s'.2 (y.1, .nonce (g (.s (.nonce τ j)))) = some (b.1 j)) ∧ s'.2 (y.1, .sd τ) = some b.2 := by
  intro τ
  unfold Masked.values
  refine le_det (ev_H _ _) fun a₀ => ?_
  set s₀ : LS ρ W := ((.token G.gid y.1 u salt, τ) :: s.1, s.2)
  have h₀ : Fit g G used spent L L' s₀ := h.same ⟨List.suffix_cons _ _, fun _ _ => id⟩ rfl
  have h₁ := h₀.take y.1 List.mem_cons_self (let ⟨d, m⟩ := hr; ⟨d, List.mem_cons_of_mem _ m⟩)
  refine le_bind (le_nonces h₀ new a₀ List.mem_cons_self) fun x s₁ X a₁ g₁ ⟨w, q⟩ => ?_
  obtain rfl : x = fun j => gaussianSample (32 * ρ.V, 1) (ρ.V, 1) (X j) := funext fun j => (q j).1
  have e : s₁.2 (y.1, .sd τ) = none := by
    by_contra o
    rcases w.2 _ (Option.isSome_iff_ne_none.2 o) with o | ⟨_, _, ⟨⟩, _⟩
    obtain ⟨u', t, b, d⟩ := h.sd _ _ o
    obtain ⟨rfl, rfl⟩ := tau_inj a₀ List.mem_cons_self (h₀.took _ u' t b).2 d
    exact new b
  have own : Le g y.1 k (Masked.own (.sd τ)) s₁ (unif Seed) fun d s' d' => d = d' ∧ s' = (s₁.1, update s₁.2 (y.1, .sd τ) (some d)) :=
    le_couple (unif Seed) _ id (ev_own e) (PMF.map_id _).symm fun _ _ => ⟨rfl, rfl⟩
  refine le_bind own ?_
  rintro d _ _ - g₂ ⟨rfl, rfl⟩
  have h₂ := h₁.grow (g₁.trans g₂) fun z o => by
    by_cases b : z = (y.1, .sd τ)
    · subst b; exact .inr (.inr (.inl ⟨u, salt, rfl, .inr ⟨rfl, rfl, rfl⟩⟩))
    · rcases w.2 z (by simpa only [update_of_ne b] using o) with o' | ⟨j, -, rfl, o'⟩
      · exact .inl o'
      · exact .inr (.inl ⟨u, salt, j, _, rfl, .inr ⟨rfl, rfl, rfl⟩, o'⟩)
  exact le_det (ev_H _ _) fun _ => le_pure ⟨rfl, h₂.same ⟨List.suffix_cons _ _, fun _ _ => id⟩ rfl,
    fun j => g₂.2 _ _ (q j).2, update_self ..⟩
theorem stepR_commit (t : Table ρ W) (u salt) (l : Link ρ W) (c : room.offer ∧ room.commit) :
    stepR t G y.1 E k room n (.commit u salt) l = (unif Seed).bind fun r => (nonces ρ).bind fun o =>
      o.elim (.pure (none, { l with offer := none }, [.commit])) fun x => (unif Seed).map fun sd =>
        let a := tokR t G y.1 n x sd; (some (a.cm, a.sw, t (.s (.handle r))), ⟨t (.s (.handle r)), some ((u, a), none)⟩, [.offer, .commit]) := by
  simp only [stepR, if_pos c, offerR]
  symm
  refine (PMF.bind_comm (unif Seed) (nonces ρ) _).trans (congrArg _ (funext fun o => ?_))
  cases o with
  | none => exact PMF.bind_const _ _
  | some x =>
    simp only [Option.elim, PMF.map_comp]
    simp only [PMF.map]
    exact PMF.bind_comm _ _ _
theorem step_commit (h : Fit g G used spent L L' s) (u salt) : Le g y.1 k (Masked.step G ⟨y.1, ks, E⟩ room (.commit u salt) (L y)) s
    (stepR (mix g g') G y.1 E k room n (.commit u salt) (L' y)) (After g G L L' y (.commit u salt)) := by
  by_cases c : room.offer ∧ room.commit
  swap
  · simp only [Masked.step, stepR, if_neg c]; exact le_pure (.stay h)
  simp only [Masked.step, if_pos c]
  rw [stepR_commit _ _ _ _ c]
  refine le_bind (le_couple (unif Seed) (fun r => (r, s)) id rfl (PMF.map_id _).symm fun r _ => ⟨rfl, rfl⟩)
    (Post := fun r s' r' => r = r' ∧ s' = s) ?_
  intro r s₁ r' _ _ e
  obtain ⟨e1, e2⟩ := e
  subst e1
  rw [e2]
  refine le_det (ev_H _ _) fun a₀ => ?_
  have new := h.unused a₀
  set s₀ : LS ρ W := ((.handle r, g (.s (.handle r))) :: s.1, s.2)
  have h₀ : Fit g G used spent L L' s₀ := h.same ⟨List.suffix_cons _ _, fun _ _ => id⟩ rfl
  let Q (b : (Fin ρ.K → Strings) × Seed) : PMF (Result (.commit u salt : Req ρ W)) :=
    if ∀ j, (gaussianSample (32 * ρ.V, 1) (ρ.V, 1) (b.1 j)).isSome then
      let a := tokR (mix g g') G y.1 n (fun j => (gaussianSample (32 * ρ.V, 1) (ρ.V, 1) (b.1 j)).getD 0) b.2
      .pure (some (a.cm, a.sw, g (.s (.handle r))), ⟨g (.s (.handle r)), some ((u, a), none)⟩, [.offer, .commit])
    else .pure (none, { L' y with offer := none }, [.commit])
  have eq : ((nonces ρ).bind fun o => o.elim (.pure (none, { L' y with offer := none }, [.commit])) fun x =>
      (unif Seed).map fun sd => let a := tokR (mix g g') G y.1 n x sd
        (some (a.cm, a.sw, mix g g' (.s (.handle r))), (⟨mix g g' (.s (.handle r)), some ((u, a), none)⟩ : Link ρ W),
          [Note.offer, Note.commit])) =
      ((unif (Fin ρ.K → Strings)).bind fun X => (unif Seed).bind fun d => .pure (X, d)).bind Q := by
    simp only [nonces, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Q]
    refine congrArg _ (funext fun X => ?_)
    rw [Function.comp_apply]
    split_ifs
    · simp only [Option.elim, PMF.map]; rfl
    · exact (PMF.bind_const _ _).symm
  rw [eq]
  refine le_bind (le_values h₀ (salt, r) (new _ _ _) ⟨_, List.mem_cons_self⟩) ?_
  rintro _ s₁ ⟨X, d⟩ - - ⟨rfl, h₁, cx, cd⟩
  simp only [Q]
  split_ifs with v
  · have h₃ := h₁.other y (some ((u, (salt, r)), none))
      (some ((u, tokR (mix g g') G y.1 n (fun j => (gaussianSample (32 * ρ.V, 1) (ρ.V, 1) (X j)).getD 0) d), none)) (fun e => nomatch e) (by
        rintro _ _ _ ⟨⟩
        refine ⟨.inr ⟨rfl, rfl, rfl⟩, fun o => ?_, fun x' c' o => ?_, _, rfl, fun j => ⟨X j, cx j, ?_⟩, cd, rfl⟩
        · obtain ⟨i, o⟩ := (h.gone u _ o).1; exact new i u salt o
        · exact (new _ _ _ (h.live x' u _ c' o).1).elim
        · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (v j)
          simp only [tokR, hz, Option.getD_some])
    have h₄ := h₃.offers y (some (g (.s (.handle r))))
    simp only [Function.update_idem, Function.update_self] at h₄
    exact le_pure ⟨rfl, rfl, _, _, h₄⟩
  · exact le_pure ⟨rfl, rfl, _, _, h₁.offers y none⟩

theorem step_reveal (h : Fit g G used spent L L' s) (u S cms sealed hds ctx M) :
    Le g y.1 k (Masked.step G ⟨y.1, ks, E⟩ room (.reveal u S cms sealed hds ctx M) (L y)) s
    (stepR (mix g g') G y.1 E k room n (.reveal u S cms sealed hds ctx M) (L' y)) (After g G L L' y (.reveal u S cms sealed hds ctx M)) := by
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
    exact ⟨us, fun o => (h.gone _ _ o).2 y _ e, one, a, rfl, hold⟩
end Rime.BoundSessions.Share.Draw
