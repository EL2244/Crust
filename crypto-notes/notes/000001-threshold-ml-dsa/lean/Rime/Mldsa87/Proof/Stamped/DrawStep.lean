import Rime.Mldsa87.Proof.Stamped.DrawFit
import Rime.Mldsa87.Proof.Stamped.DrawLeft
open Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Share.Draw
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Stamped (Req)
attribute [local irreducible] gaussianSample Row.draw
variable {ρ : Row} {W : World ρ.n} (L : Place ρ → Stamped.Link ρ W) (L' : Place ρ → Link ρ W) (y : Place ρ)
def After (x : Req ρ W) (a : Option x.Rep × Stamped.Link ρ W × List (Note (Gs ρ W))) (s : LS ρ W) (b : Result x) : Prop :=
  a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ ∃ used spent, Fit used spent (update L y a.2.1) (update L' y b.2.1) s
variable {L L' y} {g : Fix ρ W} {g' : Tbl ρ W} {G : Group (Gs ρ W)} {used spent} {s : LS ρ W} {k : Fin ρ.n → Key} {ks : Key}
  {E : PieceSet (Gs ρ W) → Pair} {room : Room} {n : ℕ}
theorem After.stay {x : Req ρ W} (h : Fit used spent L L' s) : After L L' y x (none, L y, []) s (none, L' y, []) :=
  ⟨rfl, rfl, used, spent, by rwa [update_eq_self, update_eq_self]⟩
theorem After.gone {x : Req ρ W} (h : Fit used spent L L' s) :
    After L L' y x (none, { L y with other := none }, []) s (none, { L' y with other := none }, []) :=
  ⟨rfl, rfl, used, spent, h.drop y⟩
theorem le_ite {α β : Type} {i : Fin ρ.n} {c c' : Prop} {d : Decidable c} {d' : Decidable c'} {p p' : Z ρ W α} {P P' : PMF β} {Post}
    (e : c ↔ c') (h : c → Le g i k p s P Post) (h' : ¬ c → Le g i k p' s P' Post) :
    Le g i k (@ite _ c d p p') s (@ite _ c' d' P P') Post := by
  by_cases x : c
  · rw [if_pos x, if_pos (e.1 x)]; exact h x
  · rw [if_neg x, if_neg fun z => x (e.2 z)]; exact h' x
theorem step_offer (h : Fit used spent L L' s) : Le g y.1 k (Stamped.step G ⟨y.1, ks, E⟩ room .offer (L y)) s
    (stepR (mix g g') G y.1 E k room n .offer (L' y)) (After L L' y .offer) := by
  simp only [Stamped.step, stepR]
  split_ifs
  · rw [PMF.map]
    refine le_bind (le_offer g' s) ?_
    rintro u _ _ a - ⟨rfl, r, rfl⟩
    exact le_pure ⟨rfl, rfl, used, spent, h.fresh y a⟩
  · exact le_pure (.stay h)
theorem le_nonces {i : Fin ρ.n} {τ} (h : Fit used spent L L' s) (new : ∀ u, ¬ used u τ) (a : Calls.Apart s.1) :
    Le g i k (each ρ.slots fun j => Stamped.H (.nonce τ j) >>= fun l => ρ.draw j <$> own (.nonce l)) s
      (unif (Fin ρ.slots → Strings)) fun x s' X =>
        New i (.nonce τ) (fun j => g (.s (.nonce τ j))) .nonce s ρ.slots s' ∧ ∀ j, x j = ρ.draw j (X j) := by
  rw [unif_each]
  have := le_each (g := g) (i := i) (k := k) (New i (.nonce τ) (fun j => g (.s (.nonce τ j))) .nonce s) ρ.slots 0
    (fun j => Stamped.H (.nonce τ j) >>= fun l => ρ.draw j <$> own (.nonce l)) (fun _ => unif Strings)
    (fun j x _ X => x = ρ.draw j X) (fun _ _ _ _ _ _ q => q) (fun j s' _ w => ?_) s a .start
  · simpa only [Nat.zero_add] using this
  rw [Nat.zero_add] at w ⊢
  refine le_det (ev_H _ _) fun a' => ?_
  have e := w.empty (fun _ _ q => (Point.nonce.inj q).2) (fun _ _ => Use.nonce.inj) a' fun o => by
    obtain ⟨u', τ', j', b, c⟩ := h.nonce i _ o
    obtain rfl := (Point.nonce.inj (a'.1 _ List.mem_cons_self _ (List.mem_cons_of_mem _ (w.1.mem c)) rfl)).1
    exact new u' b
  exact le_couple (unif Strings) (fun X => (ρ.draw j X, (.nonce τ j, g (.s (.nonce τ j))) :: s'.1,
    update s'.2 (i, .nonce (g (.s (.nonce τ j)))) (some X))) id
    ((ev_map ..).trans ((congrArg _ (ev_own (s := ((.nonce τ j, g (.s (.nonce τ j))) :: s'.1, s'.2)) e)).trans (PMF.map_comp ..)))
    (PMF.map_id _).symm fun X _ => ⟨w.draw e X, rfl⟩
theorem step_commit (h : Fit used spent L L' s) (hn : room.commit → n < W.qC) (u salt S) :
    Le g y.1 k (Stamped.step G ⟨y.1, ks, E⟩ room (.commit u salt S) (L y)) s
    (stepR (mix g g') G y.1 E k room n (.commit u salt S) (L' y)) (After L L' y (.commit u salt S)) := by
  simp only [Stamped.step, stepR]
  by_cases c : (L y).offer = some u ∧ y.1 ∈ S.1 ∧ room.offer ∧ room.commit
  swap
  · rw [if_neg c, dif_neg fun c' => c (by rw [← h.offer]; exact c'.2)]; exact le_pure (.stay h)
  rw [if_pos c, dif_pos ⟨hn c.2.2.2, by rw [h.offer]; exact c⟩]
  refine le_det (ev_H _ _) fun a₀ => ?_
  generalize e₀ : g (.s (.token G.gid y.1 u salt S)) = τ at a₀ ⊢
  set s₀ : LS ρ W := ((.token G.gid y.1 u salt S, τ) :: s.1, s.2)
  have h₀ : Fit used spent L L' s₀ := h.same ⟨List.suffix_cons _ _, fun _ _ => id⟩ rfl
  have new := h₀.newTau a₀ c.1 List.mem_cons_self
  have h₁ := h₀.take y c.1 List.mem_cons_self
  rw [Box.bodyLaw, PMF.bind_map]
  refine le_bind (le_nonces h₀ new a₀) fun x s₁ X a₁ g₁ ⟨w, q⟩ => ?_
  obtain rfl : x = fun j : Fin ρ.slots => ρ.draw j (X j) := funext q
  have h₂ := h₁.grow g₁ fun z o => (w.2 z o).imp_right fun ⟨j, _, e, o'⟩ => .inl ⟨u, τ, j, _, by rw [e], .inr ⟨rfl, rfl⟩, o'⟩
  rw [comp_apply]
  cases Body.of fun j : Fin ρ.slots => ρ.draw j (X j) with
  | none => exact le_pure ⟨rfl, rfl, _, _, h₂⟩
  | some b =>
    have e : s₁.2 (y.1, .seed τ) = none := by
      by_contra o
      rcases w.2 _ (Option.isSome_iff_ne_none.2 o) with o | ⟨_, _, ⟨⟩, _⟩
      obtain ⟨u', b⟩ := h.seed _ _ o
      exact new u' b
    simp only [Option.elim_some]
    rw [← PMF.map_id (unif Seed)]
    refine le_bind (le_own e id) ?_
    rintro _ _ d - g₂ ⟨rfl, rfl⟩
    have h₃ := h₂.grow g₂ fun z o => by
      by_cases b : z = (y.1, .seed τ)
      · subst b; exact .inr (.inr (.inl ⟨u, τ, rfl, .inr ⟨rfl, rfl⟩⟩))
      · exact .inl (by simpa only [update_of_ne b] using o)
    refine le_det (ev_H _ _) fun _ => ?_
    rw [PMF.map]
    refine le_bind (le_offer g' _) ?_
    rintro u' _ _ a₄ - ⟨rfl, r, rfl⟩
    let v := g (.s (.commit G.gid y.1 d))
    have h₄ := (h₃.same (s' := ((.commit G.gid y.1 d, v.1) :: s₁.1, _)) ⟨List.suffix_cons _ _, fun _ _ => id⟩ rfl).other y
      (some (⟨u, S, τ, d, v.1, b⟩, none)) (some (⟨⟨n, hn c.2.2.2⟩, u, S, b, d, v.1, v.2⟩, none)) (fun e => nomatch e) (by
        rintro _ _ ⟨⟩
        refine ⟨.inr ⟨rfl, rfl⟩, fun o => ?_, fun x' b' c' o t => ?_, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · obtain ⟨u', o⟩ := h.gone τ o; exact new u' o
        · have : (L x').other = some (b', c') := by by_cases b : x' = y <;> simpa [b] using o
          exact (new _ (t ▸ (h.live x' b' c' this).1)).elim)
    have h₅ := h₄.fresh y a₄
    simp only [update_idem, update_self] at h₅
    exact le_pure ⟨rfl, rfl, _, _, h₅⟩
theorem step_bind (h : Fit used spent L L' s) (u cms total) :
    Le g y.1 k (Stamped.step G ⟨y.1, ks, E⟩ room (.bind u cms total) (L y)) s
    (stepR (mix g g') G y.1 E k room n (.bind u cms total) (L' y)) (After L L' y (.bind u cms total)) := by
  rcases e : (L y).other with _ | ⟨b, c⟩
  · simp only [Stamped.step, stepR, e, h.none y e]; exact le_pure (.stay h)
  obtain ⟨us, live, one, a, e', m⟩ := h.live y b c e
  cases c with
  | some c => simp only [Stamped.step, stepR, e, e']; exact le_pure (.stay h)
  | none =>
    simp only [Stamped.step, stepR, e, e', m.1, m.2.2.2.2]
    refine le_pure ?_
    split_ifs
    · refine ⟨congrArg some m.2.2.2.1.symm, rfl, used, spent, h.other y _ _ (fun e => nomatch e) ?_⟩
      rintro _ _ ⟨⟩
      exact ⟨us, live, one, a, rfl, m⟩
    · exact .gone h
    · exact .stay h
end Rime.Mldsa87.Share.Draw
