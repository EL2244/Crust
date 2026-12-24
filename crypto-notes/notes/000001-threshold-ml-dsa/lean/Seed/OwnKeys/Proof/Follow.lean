import Seed.OwnKeys.Proof.Map
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.OwnKeys
open Classical Common Finset Seed.Tree
open scoped ENNReal
variable {N : ℕ} {F V W L Lb Sd EK DK C : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
  (x : Fin N → F) (k : Kem Sd W EK DK C W)
  [Fintype V] [Fintype W] [Fintype L] [Fintype Lb] [Fintype Sd] [Fintype C] [Nonempty L] [Nonempty Sd]

variable {β : Bool} {c : Fin N → F} {ω : Draw N V W L Lb Sd C} {xs ys : List (Call N V W L Lb EK C)}
  {u : Call N V W L Lb EK C}

theorem view_congr {s : State N W Lb EK} {own own' : Fin N → EK × W} (h : ∀ j, s.Owns j → own j = own' j) :
    s.view own = s.view own' := by
  unfold State.view
  cases s.salt <;> cases e : s.table <;> try rfl
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Table.mk.injEq, true_and, and_true]
  funext j
  split <;> try rfl
  rw [h j ⟨_, e, by assumption⟩]
theorem view_some {s : State N W Lb EK} {own : Fin N → EK × W} {tb} (h : s.view own = some tb) :
    ∃ a ∈ s.salt, ∃ y ∈ s.table, tb.salt = a.1 ∧ tb.t = y.2 ∧ ∀ j, tb.entry j =
      match y.1 j with | .none => none | .own => some (own j) | .other e => some e := by
  unfold State.view at h
  cases e : s.salt <;> cases e' : s.table <;> simp [e, e'] at h
  subst h
  exact ⟨_, rfl, _, rfl, rfl, rfl, fun _ => rfl⟩
theorem entry_own {s : State N W Lb EK} {own : Fin N → EK × W} {tb} (h : s.view own = some tb) {j} (hj : s.Owns j) :
    tb.entry j = some (own j) := by
  obtain ⟨_, _, y, hy, _, _, e⟩ := view_some h
  obtain ⟨y', hy', hj⟩ := hj
  rw [e, Option.mem_unique hy hy', hj]
/-- Once the challenge is held, salt, table and challenge stay. -/
theorem same_of_held {s s' : State N W Lb EK} (hi : Inv s) (hb : Below s s') (h : s.held ≠ none) :
    s.salt = s'.salt ∧ s.table = s'.table ∧ s.held = s'.held := by
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨b, hb'⟩ := Option.ne_none_iff_exists'.1 (hi.held h)
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hi.salt (hi.held h))
  exact ⟨hd.trans (hb.salt d hd).symm, hb'.trans (hb.table b hb').symm, ha.trans (hb.held a ha).symm⟩
theorem slot_same {s s' : State N W Lb EK} (h1 : s.salt = s'.salt) (h2 : s.table = s'.table) (y : Fresh N V W L Lb Sd C) :
    slotOf k s y = slotOf k s' y := by
  obtain ⟨_, _, _, _⟩ := s
  obtain ⟨_, _, _, _⟩ := s'
  cases h1; cases h2; rfl

section Step
variable (s s' : State N W Lb EK) (hi : Inv s') (hb : Below s' s)
include hi hb
/-- The real table is the simulated one. -/
theorem view_eq : (s'.view fun j => ((k.keygen ((realH x k β s c ω).seed ((s'.salt.map (·.1)).getD 0, j, ω.2.r j))).1,
    (realH x k β s c ω).announce (j, ω.2.r j))) = simView ω.2 (ekOf k ω.2) s' := view_congr fun j ⟨y, hy, hj⟩ => by
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (hi.salt (by rw [Option.mem_def.1 hy]; simp))
  rw [ha, Option.map_some, Option.getD_some, realH_seed x k β s c ω (hb.salt a ha) (hi.own y hy a ha j hj), realH_announce]
  rfl
/-- The real challenge is the drawn one. -/
theorem sealed_eq : ((simView ω.2 (ekOf k ω.2) s').bind fun tb => s'.held.map fun h =>
    (h.1, sealWith x k (realH x k β s c ω) tb h.1 ω.1 (msg β h))) = simSealed k ω.2 (ekOf k ω.2) (ctOf k ω.2) s' := by
  unfold simSealed
  cases hh : s'.held with
  | none => simp
  | some h =>
    obtain ⟨e1, e2, e3⟩ := same_of_held hi hb (by simp [hh])
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (hi.held (by simp [hh]))
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (hi.salt (by simp [hy]))
    obtain ⟨tb, ht⟩ : ∃ tb, simView ω.2 (ekOf k ω.2) s' = some tb := by simp [simView, State.view, hy, ha]
    obtain ⟨_, _, y', hy', _, et, _⟩ := view_some ht
    simp only [ht, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and, sealWith,
      realH_expand' x k β s c ω (e3 ▸ hh), realH_mask' x k β s c ω (e3 ▸ hh), add_sub_cancel, and_true]
    funext j
    have hs : simSlot k ω.2 (ekOf k ω.2) (ctOf k ω.2) s' j = (tb.entry j).map fun e => k.encaps e.1 (ω.2.a.2 j) := by
      simp only [simSlot, ht, Option.bind_some]
      by_cases ho : s'.Owns j
      · rw [entry_own ht ho]; simp [ho, ctOf]
      · simp [ho]
    rw [hs]
    cases he : tb.entry j with
    | none => rfl
    | some e =>
      have : simHead ω.2 s = some (h.1, ω.2.wv.1, ω.2.wv.2) ∧ slotOf k s ω.2 j = some (k.encaps e.1 (ω.2.a.2 j)) :=
        ⟨by simp [simHead, ← e3, hh], by rw [← slot_same k e1 e2, slotOf, hs, he]; rfl⟩
      simp only [Option.map_some, realH_wrap, this, and_self, if_true, fW, ← e2, Option.mem_def.1 hy', Option.getD_some, et,
        add_sub_cancel]
omit hi in
theorem announce_eq (j : Fin N) (r : W) (h : r = ω.2.r j → j ∈ s'.opened) :
    (realH x k β s c ω).announce (j, r) = (simH x k ω.2 (ekOf k ω.2) (ctOf k ω.2) s').announce (j, r) := by
  by_cases e : r = ω.2.r j
  · simp [realH, plant, pA, simH, e, h e]
  · simp [realH, plant, pA, simH, e, Ne.symm e]
omit hi in
theorem seed_eq (p : W × Fin N × W) (h : p.2.2 = ω.2.r p.2.1 → p.2.1 ∈ s'.opened) :
    (realH x k β s c ω).seed p = (simH x k ω.2 (ekOf k ω.2) (ctOf k ω.2) s').seed p := by
  simp only [realH, plant, pS_iff, simH, id]
  refine if_congr ⟨fun ⟨e, a, ha, h1, h2⟩ => ⟨h e, e, a, ?_, h1, h2⟩, fun ⟨_, e, a, ha, h1⟩ => ⟨e, a, hb.salt a ha, h1⟩⟩ rfl rfl
  cases e' : s'.salt with
  | none => exact absurd (hb.early e' a ha (h e)) h2
  | some b => rw [Option.mem_unique ha (hb.salt b e')]; rfl
theorem wrap_other_real (p : (Lb × W × L) × Fin N × C × W) (h : simHead ω.2 s ≠ some p.1) :
    (realH x k β s c ω).wrap p = (simH x k ω.2 (ekOf k ω.2) (ctOf k ω.2) s').wrap p := by
  have : simHead ω.2 s' ≠ some p.1 := fun e => by
    have hh : s'.held ≠ none := fun e' => by simp [simHead, e'] at e
    exact h (by rw [← e]; simp only [simHead, (same_of_held hi hb hh).2.2])
  simp [realH_wrap, simH, h, this]
theorem wrap_tag (p : (Lb × W × L) × Fin N × C × W) (hh : s'.held ≠ none) :
    ((realH x k β s c ω).wrap p).2 = ((simH x k ω.2 (ekOf k ω.2) (ctOf k ω.2) s').wrap p).2 := by
  obtain ⟨e1, e2, e3⟩ := same_of_held hi hb hh
  have : simHead ω.2 s' = simHead ω.2 s := by simp only [simHead, e3]
  have h2 : simSlot k ω.2 (ekOf k ω.2) (ctOf k ω.2) s' = slotOf k s ω.2 := slot_same k e1 e2 _
  simp only [realH_wrap, simH, h2, this]
  split_ifs <;> rfl
theorem keys_eq {tb} (ht : simView ω.2 (ekOf k ω.2) s' = some tb) (b : Sealed N V W L C) (S : Finset (Fin N))
    (g : Fin N → Option W) (hg : ∀ j, g j = some (ω.2.r j) → j ∈ s'.opened) :
    keyFrom k (realH x k β s c ω) tb b (fun j => if j ∈ S ∧ s'.Owns j then some (ω.2.r j) else g j) =
      simKeys x k ω.2 (ekOf k ω.2) (ctOf k ω.2) (decOf k ω.2) s' tb b S g := by
  funext j
  unfold simKeys keyFrom
  beta_reduce
  split_ifs with h
  · obtain ⟨a, ha, y, hy, es, _⟩ := view_some ht
    obtain ⟨y', hy', hj⟩ := h.2
    have := realH_seed x k β s c ω (hb.salt a ha) (hi.own y' hy' a ha j hj)
    have hp : Passes k (realH x k β s c ω) tb j (ω.2.r j) := by
      rw [Passes, entry_own ht h.2, es, this, realH_announce]; rfl
    simp only [Option.bind_some, hp, if_true, es, this]; rfl
  · cases e : g j with
    | none => rfl
    | some r =>
      have h1 := announce_eq x k (β := β) (c := c) s s' hb j r fun e' => hg j (e' ▸ e)
      have h2 := seed_eq x k (β := β) (c := c) (ω := ω) s s' hb (tb.salt, j, r) fun e' => hg j (e' ▸ e)
      have h3 : Passes k (realH x k β s c ω) tb j r ↔ Passes k (simH x k ω.2 (ekOf k ω.2) (ctOf k ω.2) s') tb j r := by
        simp only [Passes, h1, h2]
      simp only [Option.bind_some, h3, h2]
end Step

section Path
variable (hu : u :: ys <:+ xs) (hg : good x k ω xs)
include hu hg
/-- A call that names the last head comes after the challenge. -/
theorem held_of_named {p : Lb × W × L} (h : simHead ω.2 (st xs) = some p) (hn : u.names = some p.2.2) :
    (st (u :: ys)).held ≠ none := fun e => by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨zs, h1, h2, h3, h4⟩ := exists_challenge hu e ha
  exact hg.2.2.1 ⟨_, zs, h1, h3, h4, .inr ⟨u, h2.subset List.mem_cons_self, hn⟩⟩
omit hu in
theorem mask_ne {a} (ha : (st xs).held = some a) (σ : V) : (ω.2.H.mask (a.1, σ)).2 ≠ ω.2.wv.2 := fun e => by
  obtain ⟨zs, h1, _, h3, h4⟩ := exists_challenge List.nil_suffix rfl ha
  exact hg.2.2.1 ⟨_, zs, h1, h3, h4, .inl ⟨σ, e⟩⟩
end Path

theorem verdict_eq {l b S g d} (hu : Call.verdict l b S g d :: ys <:+ xs) (hg : good x k ω xs) :
    real x k β (toReal x k β (st xs) c ω) ys (.verdict l b S g d) = ideal x k ω ys (.verdict l b S g d) := by
  have hi := inv_st (Call.verdict l b S g d :: ys)
  have hb := below_st hu
  unfold ideal
  rw [simulate_verdict]
  show (if ((State.view _ _).bind _) = _ then _ else Option.map _ (State.view _ _)) = _
  have e1 := view_eq x k (β := β) (c := c) (ω := ω) _ _ hi hb
  have e2 := sealed_eq x k (β := β) (c := c) (ω := ω) _ _ hi hb
  erw [e1, e2]
  split_ifs with hs
  · rfl
  cases ht : simView ω.2 (ekOf k ω.2) (st (Call.verdict l b S g d :: ys)) with
  | none => rfl
  | some tb =>
    simp only [Option.map_some, Option.some.injEq]
    unfold read
    have ek := keys_eq x k (β := β) (c := c) _ _ hi hb ht b S g fun j e => by
      by_contra h; exact hg.1 ⟨_, ys, hu, j, h, e⟩
    erw [ek]
    by_cases hh : simHead ω.2 (st xs) = some (l, b.2)
    · have h1 := held_of_named x k hu hg hh rfl
      obtain ⟨_, _, e3⟩ := same_of_held hi hb h1
      have h2 : simHead ω.2 (st (Call.verdict l b S g d :: ys)) = some (l, b.2) := by rw [← hh]; simp only [simHead, e3]
      obtain ⟨a, ha, e4⟩ := Option.map_eq_some_iff.1 hh
      obtain ⟨rfl, e5⟩ := Prod.mk.inj e4
      have no : ∀ σ, sealWith x k (realH x k β (st xs) c ω) tb a.1 σ
          (b.2.1 - ((realH x k β (st xs) c ω).mask (a.1, σ)).1) ≠ b := fun σ e => by
        by_cases hσ : σ = ω.1
        · rw [hσ, realH_mask' x k β _ c ω ha, ← e5, sub_sub_cancel] at e
          refine hs (e2.symm.trans ?_)
          rw [ht, e3, ha, ← e]; rfl
        · have : ((realH x k β (st xs) c ω).mask (a.1, σ)).2 = b.2.2 := by rw [← e]; rfl
          rw [realH_mask x k β _ c ω hσ, ← e5] at this
          exact mask_ne x k hg ha σ this
      exact judge_eq x _ _ tb _ b _ d _ _ (share_some _ _ _ _ fun j z => wrap_tag x k _ _ hi hb _ h1)
        ⟨fun h => absurd h (no _), fun h => absurd h2 h.1⟩ fun h => absurd h (no _)
    · have hw := fun j z => wrap_other_real x k (β := β) (c := c) _ _ hi hb ((l, b.2), j, z) hh
      have hf : ∀ κ, found x (realH x k β (st xs) c ω) tb l b κ = found x (simH x k ω.2 (ekOf k ω.2) (ctOf k ω.2)
          (st (Call.verdict l b S g d :: ys))) tb l b κ := fun κ => by unfold found; rw [share_congr _ _ l b hw]
      have hσ : found x (simH x k ω.2 (ekOf k ω.2) (ctOf k ω.2) (st (Call.verdict l b S g d :: ys))) tb l b
          (simKeys x k ω.2 (ekOf k ω.2) (ctOf k ω.2) (decOf k ω.2) (st (Call.verdict l b S g d :: ys)) tb b S g) ≠ ω.1 :=
        fun e => hg.2.1 ⟨_, ys, hu, tb, ht, e⟩
      have h2 : simHead ω.2 (st (Call.verdict l b S g d :: ys)) ≠ some (l, b.2) := fun e => by
        have h1 : (st (Call.verdict l b S g d :: ys)).held ≠ none := fun e' => by simp [simHead, e'] at e
        exact hh (by rw [← e]; simp only [simHead, (same_of_held hi hb h1).2.2])
      have hm : ∀ σ, σ ≠ ω.1 → (realH x k β (st xs) c ω).mask (l, σ) = (simH x k ω.2 (ekOf k ω.2) (ctOf k ω.2)
          (st (Call.verdict l b S g d :: ys))).mask (l, σ) := fun σ h => realH_mask x k β _ c ω (p := (l, σ)) h
      have he : ∀ σ, σ ≠ ω.1 → (realH x k β (st xs) c ω).expand σ = (simH x k ω.2 (ekOf k ω.2) (ctOf k ω.2)
          (st (Call.verdict l b S g d :: ys))).expand σ := fun σ h => realH_expand x k β _ c ω h
      refine judge_eq x (realH x k β (st xs) c ω) _ tb l b _ d (fun σ M => sealWith x k (realH x k β (st xs) c ω) tb l σ M = b) _
        (fun j z => by rw [share_congr _ _ l b hw]) ?_ fun _ => ?_
      · rw [hf, hm _ hσ]
        exact ⟨fun h => ⟨h2, seal_congr x k _ _ tb l b _ _ (he _ hσ) (hm _ hσ) hw h⟩,
          fun h => seal_congr x k _ _ tb l b _ _ (he _ hσ).symm (hm _ hσ).symm (fun j z => (hw j z).symm) h.2⟩
      · rw [hf, hm _ hσ]

theorem follows (h0 : ∀ j, x j ≠ 0) (β : Bool) :
    Follows (real (L := L) (V := V) (Lb := Lb) x k β) (ideal x k) (good x k) := by
  intro xs
  obtain ⟨c, hc⟩ : ∃ c : Fin N → F, ∀ y ∈ (st xs).table, ∀ j ∈ (st xs).opened, y.1 j ≠ .none →
      1 + ∑ i : Fin N with i.val + 1 < y.2, x j ^ (i.val + 1) * c i = 0 := by
    cases e : (st xs).table with
    | none => exact ⟨0, by simp⟩
    | some y =>
      obtain ⟨c, hc⟩ := exists_coef x h0 _ y.2 ((inv_st xs).few y e)
      exact ⟨c, by rintro _ ⟨⟩ j h1 h2; exact hc j (mem_filter.2 ⟨h1, h2⟩)⟩
  refine ⟨toReal x k β (st xs) c, toReal_inj x k β _ c, fun ω hg u ys hu => ?_⟩
  have hi := inv_st (u :: ys)
  have hb := below_st hu
  cases u with
  | digests => exact funext fun j => realH_announce x k β _ c ω j
  | keys a =>
    funext j
    by_cases h : ∀ a' ∈ (st (Call.keys a :: ys)).salt, j ∉ a'.2
    swap
    · exact (if_neg h).trans (if_neg h).symm
    refine (if_pos h).trans (.trans ?_ (if_pos h).symm)
    obtain ⟨a', ha⟩ : ∃ a', (st (Call.keys a :: ys)).salt = some a' := by
      rw [st_cons, Call.step]; split_ifs with h'
      exacts [⟨_, rfl⟩, Option.ne_none_iff_exists'.1 h']
    show some (k.keygen ((realH x k β _ c ω).seed (_, j, ω.2.r j))).1 = _
    rw [ha, Option.map_some, Option.getD_some, realH_seed x k β _ c ω (hb.salt _ ha) (h _ ha)]; rfl
  | corrupt j => rfl
  | fix tb t => rfl
  | challenge l M₀ M₁ =>
    show Option.map _ ((State.view _ _).bind _) = Option.map _ _
    erw [view_eq x k (β := β) (c := c) (ω := ω) _ _ hi hb, sealed_eq x k (β := β) (c := c) (ω := ω) _ _ hi hb]; rfl
  | verdict l b S g d => exact verdict_eq x k hu hg
  | announce p => exact announce_eq x k _ _ hb p.1 p.2 fun e => by by_contra h; exact hg.1 ⟨_, ys, hu, h, e⟩
  | seed p => exact seed_eq x k _ _ hb p fun e => by by_contra h; exact hg.1 ⟨_, ys, hu, h, e⟩
  | expand p => exact realH_expand x k β _ c ω fun e => hg.2.1 ⟨_, ys, hu, e⟩
  | mask p => exact realH_mask x k β _ c ω fun e => hg.2.1 ⟨_, ys, hu, e⟩
  | wrap p =>
    by_cases hh : simHead ω.2 (st xs) = some p.1
    swap
    · exact wrap_other_real x k _ _ hi hb p hh
    have h1 := held_of_named x k hu hg hh rfl
    refine Prod.ext ?_ (wrap_tag x k _ _ hi hb p h1)
    obtain ⟨e1, e2, e3⟩ := same_of_held hi hb h1
    have h2 : simSlot k ω.2 (ekOf k ω.2) (ctOf k ω.2) (st (.wrap p :: ys)) = slotOf k (st xs) ω.2 := slot_same k e1 e2 _
    have h3 : simHead ω.2 (st (.wrap p :: ys)) = some p.1 := by rw [← hh]; simp only [simHead, e3]
    show ((realH x k β _ c ω).wrap p).1 = ((simH x k ω.2 _ _ _).wrap p).1
    simp only [realH_wrap, simH, h2, h3, hh, true_and]
    split_ifs with hs
    swap
    · rfl
    rw [← h2] at hs
    obtain ⟨tb, ht, hs⟩ := Option.bind_eq_some_iff.1 hs
    obtain ⟨e, he, hs⟩ := Option.map_eq_some_iff.1 hs
    obtain ⟨_, _, y, hy, _, _, hy2⟩ := view_some ht
    have hne : y.1 p.2.1 ≠ .none := fun e' => by rw [hy2, e'] at he; cases he
    have ho : p.2.1 ∈ (st (.wrap p :: ys)).opened := by
      cases e' : y.1 p.2.1 with
      | none => exact absurd e' hne
      | other e => exact hi.other y hy _ _ e'
      | own =>
        rw [if_pos ⟨y, hy, e'⟩] at hs
        by_contra h; exact hg.2.2.2 p.2.1 ⟨_, ys, hu, Prod.ext rfl hs.symm, h⟩
    simp only [fW, ← e2, Option.mem_def.1 hy, Option.map_some, Option.getD_some]
    rw [poly_shift _ _ _ _ _ (hc y (hb.table y hy) _ (hb.opened ho) hne)]
end Seed.OwnKeys
