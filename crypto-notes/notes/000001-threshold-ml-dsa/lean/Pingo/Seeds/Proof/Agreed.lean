import Pingo.Seeds.Proof.Toss

/-! # Lemma 5 (b): a `tr` that all honest signers hold is the true one -/
noncomputable section
namespace Pingo.Seeds.Proof.Toss
open Finset Function Classical Common Pingo Pingo.Seeds Pingo.Seeds.Toss

variable {N L E F : Type} {T f : ℕ} [Field F] {π : Places T F} {D : Names N T f} {t : L → F} {g : Log N L E F T f}

structure Sound (π : Places T F) (D : Names N T f) (t : L → F) (g : Log N L E F T f) : Prop where
  listed : Listed g
  honest : ∀ n j x, g.sent n j = some x → j ∉ D.corrupt n
  ready : ∀ n j ℓ e a, g.ready n j = some (ℓ, e, a) →
    g.sent n j = some (ℓ, e) ∧ Passes π a j (π.point (pieces D t g ℓ) j)
  opened : ∀ n j x, g.sent n j = some x → j ∉ (D.star n).1 → g.first n ≠ none
  first : ∀ n x, g.first n = some x → ∃ j ∉ (D.star n).1, g.sent n j = some x
  early : ∀ n, g.early n → ∃ j ℓ e a, g.ready n j = some (ℓ, e, a) ∧ (a = coeffs π (pieces D t g ℓ) → g.hit)

lemma Sound.step (h : Sound π D t g) (x : Call N L E F T f) : Sound π D t (step π D t g x).2 := by
  cases x with
  | list ℓ n p =>
    simp only [Toss.step]
    split_ifs with hl
    swap
    · exact h
    have e : ∀ n' j ℓ' e, g.sent n' j = some (ℓ', e) →
        pieces D t { g with list := update g.list ℓ (some (n, p)) } ℓ' = pieces D t g ℓ' := fun n' j ℓ' e m => by
      obtain ⟨q, hq⟩ := h.listed n' j ℓ' e m
      simp only [pieces, update_of_ne (show ℓ' ≠ ℓ by rintro rfl; simp [hl] at hq)]
    refine ⟨h.listed.list hl _, h.honest, fun n' j ℓ' e' a m => ?_, h.opened, h.first, fun n' m => ?_⟩
    · have := h.ready n' j ℓ' e' a m
      rwa [e n' j ℓ' e' this.1]
    · obtain ⟨j, ℓ', e', a, m, c⟩ := h.early n' m
      exact ⟨j, ℓ', e', a, m, by rwa [e n' j ℓ' e' (h.ready n' j ℓ' e' a m).1]⟩
  | send j ℓ e =>
    cases hl : g.list ℓ with
    | none => simpa only [Toss.step, hl, Option.elim_none] using h
    | some x =>
      obtain ⟨n, p⟩ := x
      by_cases ha : j ∉ D.corrupt n ∧ g.sent n j = none
      swap
      · simpa only [Toss.step, hl, Option.elim_some, if_neg ha] using h
      rw [step_send hl ha]
      have old : ∀ n' j' x, g.sent n' j' = some x → (sentBy D g n j ℓ e).sent n' j' = some x := fun n' j' x m =>
        sentBy_sent.trans ((if_neg (by rintro ⟨rfl, rfl⟩; simp [ha.2] at m)).trans m)
      refine ⟨h.listed.sentBy hl, fun n' j' x m => ?_, fun n' j' ℓ' e' a m => ?_, fun n' j' x m c => ?_, fun n' x m => ?_,
        h.early⟩
      · rw [sentBy_sent] at m
        split_ifs at m with c
        · exact c.1 ▸ c.2 ▸ ha.1
        · exact h.honest n' j' x m
      · exact ⟨old _ _ _ (h.ready n' j' ℓ' e' a m).1, (h.ready n' j' ℓ' e' a m).2⟩
      · rw [sentBy_sent] at m
        simp only [sentBy]
        by_cases q : n' = n
        · subst q
          split_ifs with d
          · simp
          · split_ifs at m with c'
            · exact fun q => d ⟨c'.2 ▸ c, q⟩
            · exact h.opened n' j' x m c
        · rw [if_neg fun c => q c.1] at m
          split_ifs
          · rw [update_of_ne q]; exact h.opened n' j' x m c
          · exact h.opened n' j' x m c
      · simp only [sentBy] at m
        split_ifs at m with d
        · by_cases q : n' = n
          · subst q
            rw [update_self] at m
            exact ⟨j, d.1, sentBy_sent.trans ((if_pos ⟨rfl, rfl⟩).trans m)⟩
          · rw [update_of_ne q] at m
            exact (h.first n' x m).imp fun j' c => ⟨c.1, old _ _ _ c.2⟩
        · exact (h.first n' x m).imp fun j' c => ⟨c.1, old _ _ _ c.2⟩
  | deliver j n a =>
    cases hs : g.sent n j with
    | none => simpa only [Toss.step, hs, Option.elim_none] using h
    | some x =>
      obtain ⟨ℓ, e⟩ := x
      simp only [Toss.step, hs, Option.elim_some]
      split_ifs with ha
      swap
      · exact h
      have new : ∀ n' j', update g.ready n (update (g.ready n) j (some (ℓ, e, a))) n' j' =
          if n' = n ∧ j' = j then some (ℓ, e, a) else g.ready n' j' := fun n' j' => by
        by_cases c : n' = n
        · subst c; simp [update_apply]
        · simp [c]
      refine ⟨h.listed, h.honest, fun n' j' ℓ' e' a' m => ?_, h.opened, h.first, fun n' m => ?_⟩
      · simp only [new] at m
        split_ifs at m with c
        · obtain ⟨rfl, rfl⟩ := c
          simp only [Option.some.injEq, Prod.mk.injEq] at m
          obtain ⟨rfl, rfl, rfl⟩ := m
          exact ⟨hs, ha.2⟩
        · exact h.ready n' j' ℓ' e' a' m
      · rcases m with m | ⟨rfl, m⟩
        · obtain ⟨j', ℓ', e', a', m, c⟩ := h.early n' m
          refine ⟨j', ℓ', e', a', (new _ _).trans ((if_neg ?_).trans m), fun q => .inl (c q)⟩
          rintro ⟨rfl, rfl⟩
          simp [ha.1] at m
        · obtain ⟨p, hp⟩ := h.listed n' j ℓ e hs
          refine ⟨j, ℓ, e, a, (new _ _).trans (if_pos ⟨rfl, rfl⟩), fun q => .inr ⟨?_, by simp [hp], q⟩⟩
          rintro ⟨n'', e', j', c, m'⟩
          obtain ⟨p', hp'⟩ := h.listed n'' j' ℓ e' m'
          obtain rfl : n' = n'' := (Prod.mk.inj (Option.some.inj (hp.symm.trans hp'))).1
          exact h.opened n' j' _ m' c m
  | turn ℓ a =>
    exact ⟨h.listed, h.honest, h.ready, h.opened, h.first, fun n m =>
      (h.early n m).imp fun _ => Exists.imp fun _ => Exists.imp fun _ => Exists.imp fun _ c => ⟨c.1, fun q => .inl (c.2 q)⟩⟩

theorem agreed : Agreed := by
  intro N L E F α T f _ π D t A hT g hg hit n ℓ e a all
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hg
  have h : Sound π D t r.2 := lawWith_inv (Inv := Sound π D t) (fun x s hs r hr => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact hs.step x) A (by constructor <;> simp [Listed, Log.empty]) r hr
  have hc : #(D.corrupt n) ≤ f := (card_le_card (D.hidden n)).trans (D.star n).2.le
  have tr : a = coeffs π (pieces D t r.2 ℓ) := (fixes T f F π _).2 (D.corrupt n)ᶜ a
    (by rw [card_compl, Fintype.card_fin]; omega) fun j hj => (h.ready n j ℓ e a (all j (mem_compl.1 hj))).2
  obtain ⟨j, -, hj⟩ := exists_mem_notMem_of_card_lt_card (s := (D.star n).1) (t := univ)
    (by rw [(D.star n).2, card_univ, Fintype.card_fin]; omega)
  have hs := (h.ready n j ℓ e a (all j fun c => hj (D.hidden n c))).1
  have ho := h.opened n j _ hs hj
  obtain ⟨p, hp⟩ := h.listed n j ℓ e hs
  refine ⟨⟨ho, fun c => hit ?_⟩, ?_, by simp [hp], tr⟩
  · obtain ⟨j', ℓ', e', a', m, c⟩ := h.early n c
    have := (all j' (h.honest n j' _ (h.ready n j' ℓ' e' a' m).1)).symm.trans m
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl, rfl⟩ := this
    exact c tr
  · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 ho
    obtain ⟨j', c, m⟩ := h.first n x hx
    rw [hx, ← m]
    exact (h.ready n j' ℓ e a (all j' fun q => c (D.hidden n q))).1

end Pingo.Seeds.Proof.Toss
