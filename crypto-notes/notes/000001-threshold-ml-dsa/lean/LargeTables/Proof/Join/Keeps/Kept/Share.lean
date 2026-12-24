import LargeTables.Proof.Join.Keeps.Kept.Mono

/-! # A deal, a collected batch and a stored key keep the memory true -/
noncomputable section
namespace LargeTables.Run.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open LargeTables.Wire (keyPoints still)
open MoulinTables (Shares KeyTest)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {M : Mode F} {k₀ : Option Public}
variable {s : F.Home} {f : F.setting.Func} {j : p.Party}

theorem store_fold (y : Entry → p.Party → F.short.P) (fit : ∀ e, (F.setting.kind .short).Fits univ (F.setting.f + #(F.setting.storedAt .short e) - 1) (y e))
    (l : List Entry) (t : F.setting.Store) (h : ∀ e, t .short e = none ∨ t .short e = some (y e)) :
    ∀ e, (e ∈ l ∨ t .short e = some (y e) → l.foldl (fun t e => t.put .short e (y e)) t .short e = some (y e)) := by
  induction l generalizing t with
  | nil => simp
  | cons a l ih =>
    have one (e) : t.put .short a (y a) .short e = if e = a then some (y a) else t .short e := by
      unfold Store.put
      rcases h a with u | u
      · rw [if_pos ⟨u, fit a⟩, update_self]; split_ifs with c
        · subst c; simp
        · simp [c]
      · rw [if_neg fun c => by simp [u] at c]; split_ifs with c
        · subst c; exact u
        · rfl
    intro e he
    refine ih _ (fun e => ?_) e ?_
    · beta_reduce; rw [one]; split_ifs with c
      · subst c; exact .inr rfl
      · exact h e
    · beta_reduce; rw [one]; by_cases c : e = a
      · subst c; simp
      · simpa [c] using he

theorem Kept.share (hc : #C' = p.f) (i₀ : p.Party) (h : Kept C' M k₀ s f) {key} (y : p.Party → Wire.KeyPoints F.rings) (ring : Entry → p.Party → F.short.P) (hd : M.dealt = some key)
    (old : ∀ j kid, s.stage j ≠ .stored kid) : Kept C' M k₀
    { s with stage := fun _ => .stored none, desk := { s.desk with mine := fun j => { s.desk.mine j with key := keyPoints C' key.2 y j } } }
    { f with store := (univ : Finset Entry).toList.foldl (fun t e =>
      t.put .short e (F.short.fill univ C' (fun _ => (coefficient key.2 e : ℤ)) (ring e))) f.store } := by
  obtain ⟨a, b, c, d, u⟩ := h.dealt key hd
  have j₀ := u.resolve_right fun u => old _ _ (u.1 i₀)
  have free (j n) : orderOf f j n = none := by have := h.stage j; rw [j₀.1 j] at this; simp [orderOf, this n]
  refine ⟨h.salts, h.runs, fun _ => .inr (by simp [hd]), h.firsts, h.seconds, h.carries, fun j n kid m e => ?_, h.seeded, fun e => by simp [hd] at e,
    fun key' e => ?_⟩
  · have : orderOf f j n = some (.attempts kid m) ∨ orderOf f j n = some (.kits kid m) := e
    simp [free] at this
  · obtain rfl : key = key' := Option.some.inj (hd.symm.trans e)
    refine ⟨a, b, c, d, .inr ⟨fun _ => rfl, ⟨y, fun _ => rfl⟩, ring, fun e => store_fold _ (fun e => ?_) _ _ (fun e => .inl (j₀.2 ..)) e (.inl (by simp))⟩⟩
    obtain ⟨_, -, w⟩ := Ring.has_fill (k := F.short.toRing) univ C' (fun _ => ((coefficient key.2 e : ℤ) : F.short.P)) (ring e) univ
    rw [hc] at w; exact w.fits

theorem hold_key (B : Book p) (y) : (still C N B (.hold j y)).key = B.key := by
  unfold still Book.step
  cases e : B.key with
  | none => exact e
  | some k => simp only [Book.act]; show Book.key (ite _ _ _) = _; split_ifs <;> exact e
theorem holds_key (l : List MoulinTables.Item) (B : Book p) : (l.foldl (fun B y => still C N B (.hold j y)) B).key = B.key := by
  induction l generalizing B with
  | nil => rfl
  | cons a l ih => exact (ih _).trans (hold_key ..)
theorem learned_key (m : Wire.Mine F.rings) (g out) (o : F.Order) : (learn m g out o).key = m.key := by cases o <;> rfl

theorem Kept.stores (hw : Rewrites C' M.change) (t : Tidy C C' X M f) (h : Kept C' M k₀ s f) {l o₁ o₂ own} (st : s.stage j = .listed l o₁ o₂ own)
    (n₁ : l.number ≠ 1) (n₂ : l.number ≠ 2) (k : Public) : Kept C' M k₀ (storedAt s j l.first k (keyOf o₁ o₂)) f := by
  set s' := storedAt s j l.first k (keyOf o₁ o₂)
  have sj := h.stage j
  rw [st] at sj
  obtain ⟨hd, r₁, r₂, r₃, -, r⟩ := sj
  rw [if_neg n₁] at r
  obtain ⟨g, v, -, -, r₄, r₅, -, -, -, r₆, -⟩ := r
  have stj : s'.stage j = .stored (some l.first) := update_self ..
  have sti {i} (e : i ≠ j) : s'.stage i = s.stage i := update_of_ne e ..
  have key : s'.desk.book.key ≠ none := Option.some_ne_none _
  refine ⟨h.salts, h.runs, fun i => ?_, h.firsts, h.seconds, h.carries, fun i n kid m a => ?_, h.seeded, fun e => ?_, fun key e => by simp [hd] at e⟩
  · by_cases e : i = j
    · subst e; rw [stj]; exact .inl key
    · rw [sti e]; exact StageOk.later (s := s) (s' := s') hw t (.refl i f) id (fun _ _ => key) (h.stage i)
  · have := h.items i n kid m a
    by_cases e : i = j
    · subst e; simp [st] at this
    · rwa [sti e]
  · obtain ⟨a, -, c⟩ := h.made e
    refine ⟨a, fun _ => ⟨j, _, stj⟩, fun i kid u => ?_⟩
    by_cases e : i = j
    · subst e
      refine ⟨r₆ (by omega), l.first, _, g, by simpa [stj] using u.symm, r₁, r₄, ?_⟩
      rw [← r₂, ← r₅]; simp [s', storedAt]
    · have : s'.desk.mine i = s.desk.mine i := update_of_ne e ..
      rw [this]; exact c i kid (sti e ▸ u)

end LargeTables.Run.Over
