import ExactSeeds.Robust.Proof.Join.TidyCore
/-! # Each call of the preparation keeps the facts, or sets a mark -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Tidying
open Classical Finset Function Common Setup
open RobustTools (Extra)
open SlotBatch.Joined.Proof (Safe put_self put_ne)
open SeedEngine.Setting (User put user adversary)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound} {S : Finset J.E.Dg} {s s' : J.E.Func}
  {v : J.E.Dg → Option (Held (J.ρ h) × (Part → ℕ → Prop))} {T : J.Table} {o : J.E.Dg → Option (J.Offer h)}
  {w : J.E.Dg → Option J.E.Dg} {c : J.extra.Call} {ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop}

/-- Offers are made for names that all have joined. -/
def EndsOk (ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop) (d : J.Desk h) : Prop :=
  ∀ T r g e y, ends T r g e y → ∃ B ∈ d.state.1.records y.rid, B.Joined
def NotStart (c : J.extra.Call) : Prop := ∀ i x p, c ≠ .inr (.start i x p)
/-- The step from `d` to `d'` keeps the facts. -/
def Fine (c : J.extra.Call) (d d' : J.Desk h) (S : Finset J.E.Dg) : Prop := Core d' S ∧ Grow d d' ∧ (NotStart c → Mv c d d')
/-- A new answer of the oracle meets an old value. -/
def Meets (d : J.Desk h) (T : J.Table) : Prop :=
  ∃ z v g, d.table z = none ∧ T z = some v ∧ outOf z v = some g ∧ (Used d g ∨ fieldOf z = some g)

theorem fine_of (t : Core (h := h) ⟨(s', v), T, o, w⟩ S) {d : J.Desk h} (m : Mv c d ⟨(s', v), T, o, w⟩) :
    Fine c d ⟨(s', v), T, o, w⟩ S := ⟨t, moves_grow m.moves, fun _ => m⟩
theorem fine_same (t : Core (h := h) ⟨(s, v), T, o, w⟩ S) (hr : s'.records = s.records) (hk : s'.known = s.known)
    (hs : s'.salt = s.salt) (hc : s'.count = s.count) (hm : s'.made = s.made) (hi : s'.stand = s.stand) :
    Fine (h := h) c ⟨(s, v), T, o, w⟩ ⟨(s', v), T, o, w⟩ S :=
  fine_of (core_quiet t hr (by rw [hk]; exact id) hs hc hm fun _ _ e => by rwa [hi]) (Mv.of_quiet (fun _ => by rw [show _ = _ from hr])
    (fun _ _ e => e) (fun _ _ => Or.inl (by rw [show _ = _ from hi])) (fun j _ => ⟨congrFun hc j, congrFun hs j⟩) fun _ => hk)
theorem fine_stand (t : Core (h := h) ⟨(s, v), T, o, w⟩ S) {i n y} (hr : s'.records = s.records) (hk : s'.known = s.known)
    (hs : s'.salt = s.salt) (hc : s'.count = s.count) (hm : s'.made = s.made) (hi : s'.stand = put s.stand i n y)
    (ha : runOf c = some (i, n)) {rid} (old : s.stand i n = .joined rid ∨ ∃ r, s.stand i n = .going rid r)
    (new : y = .over ∨ ∃ r, y = .going rid r ∧ ∀ j m y, c ≠ .inr (.ready j m y)) :
    Fine (h := h) c ⟨(s, v), T, o, w⟩ ⟨(s', v), T, o, w⟩ S := by
  refine fine_of (core_quiet t hr (by rw [hk]; exact id) hs hc hm fun j m e => ?_) (Mv.of_quiet (fun _ => by rw [show _ = _ from hr])
    (fun _ _ e => e) (fun j m => ?_) (fun j _ => ⟨congrFun hc j, congrFun hs j⟩) fun _ => hk)
  · rw [hi, put_ne _ _ ?_, e]
    intro k; cases k
    rcases old with k | ⟨r, k⟩ <;> rw [k] at e <;> cases e
  · dsimp only
    by_cases k : (j, m) = (i, n)
    · cases k
      refine Or.inr ⟨ha, fun a e => (by rcases old with k | ⟨r, k⟩ <;> rw [k] at e <;> cases e), ?_⟩
      rw [hi, put_self]
      exact new.imp id fun ⟨r, a, b⟩ => ⟨rid, r, a, b, old⟩
    · exact Or.inl (by rw [hi, put_ne _ _ k])

/-- What a call of the oracle does. -/
theorem safe_answers (t : Core (h := h) ⟨(s, v), T, o, w⟩ S) (e : EndsOk (h := h) ends ⟨(s, v), T, o, w⟩) (z : J.E.Hash) :
    Safe (fun _ => True) (fun r => r.2.1 z = some r.1 ∧ (T z = some r.1 → r.2 = (T, o)) ∧
      (Meets (h := h) ⟨(s, v), T, o, w⟩ r.2.1 ∨ Core (h := h) ⟨(s, v), r.2.1, r.2.2, w⟩ S)) (answers (truth J h) ends z (T, o)) := by
  unfold answers
  split
  · rename_i a k; exact ⟨k, fun _ => rfl, Or.inr t⟩
  · rename_i k
    have fin (a : SeedEngine.Setting.Hash.Ans J.E z) (o') (ho : o' = o ∨ ∃ g y, outOf z a = some g ∧ o' = update o g (some y) ∧
        ∃ B ∈ s.records y.rid, B.Joined) : update T z (some a) z = some a ∧ (T z = some a → (update T z (some a), o') = (T, o)) ∧
        (Meets (h := h) ⟨(s, v), T, o, w⟩ (update T z (some a)) ∨ Core (h := h) ⟨(s, v), update T z (some a), o', w⟩ S) := by
      refine ⟨by simp, fun q => (by rw [show T z = none from k] at q; cases q), ?_⟩
      by_cases q : ∃ g, outOf z a = some g ∧ Used (h := h) ⟨(s, v), T, o, w⟩ g
      · obtain ⟨g, q, q'⟩ := q; exact Or.inl ⟨z, a, g, k, by simp, q, Or.inl q'⟩
      · exact Or.inr (core_hash t k (fun g a b => q ⟨g, a, b⟩) ho)
    refine Safe.map ?_
    cases z with
    | chain r g x =>
      rw [fresh]
      split
      · rename_i q; exact fun g' _ c _ => fin _ _ (Or.inr ⟨g', _, rfl, rfl, e _ _ _ _ _ q.choose_spec⟩)
      · exact fun a _ => fin _ _ (Or.inl rfl)
    | _ => exact fun a _ => fin _ _ (Or.inl rfl)

theorem mv_table {T' o'} : Mv (h := h) c ⟨(s, v), T, o, w⟩ ⟨(s, v), T', o', w⟩ :=
  Mv.of_quiet (fun _ => rfl) (fun _ _ e => e) (fun _ _ => Or.inl rfl) (fun _ _ => ⟨rfl, rfl⟩) fun _ => rfl

theorem fine_pass (t : Core (h := h) ⟨(s, v), T, o, w⟩ S) {i n rid r g shown B held} (y : J.E.Outs) (hc : ∃ y, c = .inr (.ready i n y))
    (hs : s.stand i n = .going rid r) (hB : s.records rid = some B) (hv : v rid = some (held, J.π.reading.gives B.req.prog shown))
    (h₁ : ¬ B.spoiled) (h₂ : B.first.elim (s.made g = none) fun a => a.1 = g) (hw : w rid = some g) {out : J.E.Result} {f}
    (ho : out.digest = g ∧ out.shown = shown ∧ ∀ s x, out.held s x = (B.req.prog.out s x).map fun u =>
      ⟨u.tag.map (⟨rid, ·, u.wire.slot, u.knows⟩), (J.E.kind s).pts.fill ((J.E.kind s).slot u.wire.slot) J.E.plus.1
        (valueOf B held (J.π.reading.gives B.req.prog shown) s x) ((B.first.map (·.2)).getD y s x) i, none⟩)
    (hf : ∀ s x, f s x = (B.req.prog.out s x).map fun u =>
      (u.tag.map (⟨rid, ·, u.wire.slot, u.knows⟩), valueOf B held (J.π.reading.gives B.req.prog shown) s x))
    (e₁ : s'.records = update s.records rid (some { B with first := some (g, (B.first.map (·.2)).getD y) }))
    (e₂ : s'.known = s.known) (e₃ : s'.salt = s.salt) (e₄ : s'.count = s.count) (e₅ : s'.stand = put s.stand i n (.passed out))
    (e₆ : s'.made = update s.made g (some f)) : Fine (h := h) c ⟨(s, v), T, o, w⟩ ⟨(s', v), T, o, w⟩ S := by
  have same : B.first = none ∨ some (g, (B.first.map (·.2)).getD y) = B.first := by
    cases k : B.first with
    | none => exact Or.inl rfl
    | some a => rw [k] at h₂; obtain rfl : a.1 = g := h₂; exact Or.inr rfl
  have ne {j m} (k : s.stand j m ≠ .going rid r) : s'.stand j m = s.stand j m := by
    rw [e₅, put_ne _ _ fun e => by cases e; exact k hs]
  have here : s'.stand i n = .passed out := by rw [e₅, put_self]
  have kept : Kept (h := h) ⟨(s, v), T, o, w⟩ ⟨(s', v), T, o, w⟩ := ⟨fun r C k => by
    by_cases q : r = rid
    · subst q; dsimp only at k; rw [hB] at k; cases k
      exact ⟨{ B with first := some (g, (B.first.map (·.2)).getD y) }, by dsimp only; rw [e₁, update_self], rfl,
        fun q => same.resolve_left q⟩
    · exact ⟨C, by dsimp only; rwa [e₁, update_of_ne q], rfl, fun _ => rfl⟩, fun _ _ e => e⟩
  have split (j m) : (j = i ∧ m = n) ∨ s'.stand j m = s.stand j m := by
    by_cases k : (j, m) = (i, n)
    · cases k; exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (by rw [e₅, put_ne _ _ k])
  obtain ⟨y₀, rfl⟩ := hc
  refine fine_of (core_record t hB e₁ ⟨rfl, rfl, rfl⟩ e₂ e₃ e₄ (fun j m e => by rw [ne (by simp [e]), e]) (fun g' k => ?_)
    ⟨fun k => (h₁ k).elim, fun g' y' k => ?_⟩ fun g' f' k => ?_) ⟨⟨fun r => ?_, fun _ _ e => e, fun r C C' k k' => ?_, fun j m k => ?_,
    fun j m r' p => ?_, fun j m out' k => ?_, fun j _ => ⟨congrFun e₄ j, congrFun e₃ j⟩, fun _ => e₂⟩, fun _ j m r' n' k => ?_,
    fun j m out' k => ?_⟩
  · rw [e₆]; by_cases q : g' = g
    · subst q; simp
    · rwa [update_of_ne q]
  · cases k; exact ⟨hw, by simp [e₆]⟩
  · rw [e₆] at k
    by_cases q : g' = g
    · subst q; rw [update_self] at k; cases k; exact Or.inr ⟨held, _, _, hv, rfl, hf⟩
    · rw [update_of_ne q] at k; exact Or.inl ⟨k, same.symm⟩
  · dsimp only; rw [e₁]
    by_cases q : r = rid
    · subst q; rw [update_self, hB]; rfl
    · rw [update_of_ne q]
  · dsimp only at k k' ⊢; rw [e₁] at k'
    by_cases q : r = rid
    · subst q; rw [update_self] at k'; rw [hB] at k; cases k; cases k'
      exact same.symm.imp id fun a => ⟨a, i, n, y₀, _, out, rfl, hs, here⟩
    · rw [update_of_ne q, k] at k'; cases k'; exact Or.inl rfl
  · exact (split j m).resolve_left fun ⟨a, b⟩ => k (by rw [a, b]; rfl)
  · rcases split j m with ⟨rfl, rfl⟩ | e
    · have : rid = r' := by simpa only [RunsOn, hs] using p
      subst this
      simp only [RunsOn, here]
      exact ⟨{ B with first := some (g, (B.first.map (·.2)).getD y) }, held, _, by dsimp only; rw [e₁, update_self],
        by rw [ho.2.1]; exact hv, by rw [ho.1], by rw [ho.2.1]; exact ho.2.2⟩
    · exact runsOn_mono kept e p
  · exact (split j m).symm.imp (fun e => e.symm.trans k) fun ⟨a, b⟩ => ⟨y₀, by rw [a, b]⟩
  · rcases split j m with ⟨rfl, rfl⟩ | e
    · dsimp only at k; rw [here] at k; cases k
    · exact e.symm.trans k
  · exact (ne (by rw [show s.stand j m = _ from k]; simp)).trans k

theorem fine_spoil (t : Core (h := h) ⟨(s, v), T, o, w⟩ S) {rid B} (hB : s.records rid = some B) (hv : v rid ≠ none)
    (hf : B.first = none) : Fine (h := h) c ⟨(s, v), T, o, w⟩ ⟨(s.note rid { B with spoiled := True }, v), T, o, w⟩ S := by
  refine fine_of (core_record (s' := s.note rid { B with spoiled := True }) t hB rfl ⟨rfl, rfl, rfl⟩ rfl rfl rfl (fun _ _ e => e) (fun _ e => e)
    ⟨fun _ => ⟨hv, hf⟩, fun g y k => by rw [show _ = _ from hf] at k; cases k⟩ fun g f k => Or.inl ⟨k, Or.inl rfl⟩)
    (Mv.of_quiet (fun r => ?_) (fun _ _ e => e) (fun _ _ => Or.inl rfl) (fun _ _ => ⟨rfl, rfl⟩) fun _ => rfl)
  show (update s.records rid _ r).map _ = (s.records r).map _
  by_cases q : r = rid
  · subst q; rw [update_self, hB]; rfl
  · rw [update_of_ne q]
end ExactSeeds.Robust.Join.Proof.Tidying
