import ExactSeeds.SlotBatch.Proof.Joined.KeysGoodAct
/-! # Many keys: the ideal step only grows -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Keys
open Classical Finset Function Common Suite Acts
open SlotRuns (Engine)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G}

/-- Keys, the list of names, the table, inputs, first passes and spoils stay. -/
structure Grows (d d' : Desk S × Tape S) : Prop where
  keys : ∀ rid κ, d.1.1.2 rid = some κ → d'.1.1.2 rid = some κ
  order : d.1.2 <+: d'.1.2
  table : ∀ z v, d.2 z = some v → d'.2 z = some v
  records : ∀ rid R, d.1.1.1.records rid = some R → ∃ R', d'.1.1.1.records rid = some R' ∧ R'.x = R.x ∧ R'.req = R.req ∧
    (∀ y, R.first = some y → R'.first = some y) ∧ (R.spoiled → R'.spoiled)
namespace Grows
theorem refl (d : Desk S × Tape S) : Grows d d :=
  ⟨fun _ _ h => h, List.prefix_rfl, fun _ _ h => h, fun _ R h => ⟨R, h, rfl, rfl, fun _ e => e, id⟩⟩
theorem trans {a b c : Desk S × Tape S} (h : Grows a b) (h' : Grows b c) : Grows a c :=
  ⟨fun _ _ e => h'.keys _ _ (h.keys _ _ e), h.order.trans h'.order, fun _ _ e => h'.table _ _ (h.table _ _ e), fun rid R e => by
    obtain ⟨R₁, e₁, x₁, q₁, f₁, s₁⟩ := h.records rid R e
    obtain ⟨R₂, e₂, x₂, q₂, f₂, s₂⟩ := h'.records rid R₁ e₁
    exact ⟨R₂, e₂, x₂.trans x₁, q₂.trans q₁, fun y z => f₂ y (f₁ y z), fun z => s₂ (s₁ z)⟩⟩
theorem named {d d' : Desk S × Tape S} (h : Grows d d') {rid y} (e : namedOn d.1 rid = some y) : namedOn d'.1 rid = some y := by
  unfold namedOn at e ⊢
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨R, hR, hf⟩ := Option.bind_eq_some_iff.1 hz
  obtain ⟨R', e', -, -, f, -⟩ := h.records rid R hR
  rw [e', Option.bind_some, f z hf]; rfl
theorem planted {d d' : Desk S × Tape S} (h : Grows d d') {k : ℕ} {rid} (e : d.1.2[k]? = some rid) : d'.1.2[k]? = some rid := by
  obtain ⟨t, ht⟩ := h.order
  rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
theorem passed {d d' : Desk S × Tape S} (h : Grows d d') {j rid out} (p : Passed d.1 j rid out) : Passed d'.1 j rid out := by
  obtain ⟨R, y, κ, hR, hf, hv, sh, pts⟩ := p
  obtain ⟨R', e', -, q, f, -⟩ := h.records rid R hR
  exact ⟨R', y, κ, e', f _ hf, h.keys _ _ hv, q ▸ sh, q ▸ pts⟩
end Grows

theorem kept_update {β : Type} {f : S.E.Dg → Option β} {rid} {b : β} {P : β → β → Prop} (same : ∀ a, P a a)
    (new : ∀ a, f rid = some a → P a b) : ∀ r a, f r = some a → ∃ a', update f rid (some b) r = some a' ∧ P a a' := fun r a e => by
  by_cases c : r = rid
  · subst c; exact ⟨b, update_self .., new a e⟩
  · exact ⟨a, by rwa [update_of_ne c], same a⟩
theorem Acts.Act.grows {d d' : Desk S × Tape S} (a : Act d d') : Grows d d' := by
  have same (R : S.E.Record) : R.x = R.x ∧ R.req = R.req ∧ (∀ y, R.first = some y → R.first = some y) ∧ (R.spoiled → R.spoiled) :=
    ⟨rfl, rfl, fun _ e => e, id⟩
  have keys {v : S.E.Dg → Option (Rho × Pair)} {rid y} (h : ∀ y' ∈ v rid, y = y') (r κ) (e : v r = some κ) :
      update v rid (some y) r = some κ := by
    obtain ⟨_, e', rfl⟩ := kept_update (P := fun a b => b = a) (fun _ => rfl) h r κ e
    exact e'
  cases a with
  | soft hr _ _ _ _ hT => exact ⟨fun _ _ h => h, List.prefix_rfl, hT, fun _ R h => ⟨R, hr ▸ h, same R⟩⟩
  | draw rid y _ hv => exact ⟨keys (by simp [hv]), List.prefix_append _ _, fun _ _ h => h, fun _ R h => ⟨R, h, same R⟩⟩
  | spoil rid R y hR _ hv =>
    exact ⟨keys hv, List.prefix_rfl, fun _ _ h => h, kept_update same fun a e => by
      obtain rfl := Option.some.inj (hR.symm.trans e); exact ⟨rfl, rfl, fun _ e => e, fun _ => trivial⟩⟩
  | pass i n rid r R κ y f out _ hR _ _ _ hf hr =>
    refine ⟨fun _ _ h => h, List.prefix_rfl, fun _ _ h => h, ?_⟩
    dsimp only
    rw [hr]
    refine kept_update same fun a e => ?_
    obtain rfl := Option.some.inj (hR.symm.trans e)
    exact ⟨rfl, rfl, fun z hz => hf.elim (fun c => by simp [c.1] at hz) fun c => c.symm.trans hz, id⟩
/-- Each call of the ideal step lets it grow. -/
theorem base_grows {o k} (c : Ask S) (d : Desk S × Tape S) : ∀ r ∈ (base o k c d).support, Grows d r.2 := by
  intro r hr
  by_cases q : loud c = false
  · exact (act_base q r hr).grows
  rcases c with c | c
  swap
  · exact absurd rfl q
  cases c with
  | store | give | peek => exact absurd rfl q
  | result i n => rw [base_result, PMF.mem_support_pure_iff] at hr; subst hr; exact .refl _
  | draw i =>
    obtain ⟨-, e⟩ | ⟨g, -, e⟩ := base_draw i r hr <;> rw [e]
    exacts [.refl _, ⟨fun _ _ h => h, List.prefix_rfl, fun _ _ h => h, (Grows.refl d).records⟩]
  | start i x p =>
    obtain ⟨⟨⟨s, v⟩, l⟩, T⟩ := d
    obtain ⟨-, T', hT, e | e⟩ | ⟨rid, R, T', -, hT, -, -, -, old, e⟩ := base_start i x p r hr <;> rw [e]
    · exact ⟨fun _ _ h => h, List.prefix_rfl, hT, (Grows.refl (((s, v), l), T)).records⟩
    · exact ⟨fun _ _ h => h, List.prefix_rfl, hT, (Grows.refl (((s, v), l), T)).records⟩
    · refine ⟨fun _ _ h => h, List.prefix_rfl, hT, kept_update (fun _ => ⟨rfl, rfl, fun _ e => e, id⟩) fun a e => ?_⟩
      obtain rfl : R = a := old.elim (fun c => Option.some.inj (c.symm.trans e)) fun c => by simp [c.1] at e
      exact ⟨rfl, rfl, fun _ e => e, id⟩
theorem run_grows {o k} {α : Type} (p : Prog (Ask S) (Told S) α) (d : Desk S × Tape S) :
    ∀ r ∈ (lawWith (base o k) p d).support, Grows d r.2 :=
  lawWith_inv (Inv := Grows d) (fun c s h r hr => h.trans (base_grows c s r hr)) p (.refl d)
end ExactSeeds.SlotBatch.Joined.Proof.Keys
