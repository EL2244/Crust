import Sylvanite.Spec.Code.BridgeDefs
/-! The table of objects. -/
open Aeneas Aeneas.Std sylvanite_bridge Result

namespace Sylvanite.Impl.Bridge
variable {T : Type}

theorem first_free_spec (s : Slice (Option T)) : handles.first_free s ⦃ i =>
    i.val ≤ s.length ∧ (∀ x ∈ s.val.take i.val, x.isSome) ∧ (s.val[i.val]?).join = none ⦄ := by
  unfold handles.first_free handles.first_free_loop
  apply loop.spec_decr_nat (fun (i : Usize) => s.length - i.val)
    (fun i => i.val ≤ s.length ∧ ∀ x ∈ s.val.take i.val, x.isSome)
  · rintro i ⟨h1, h2⟩
    unfold handles.first_free_loop.body
    dsimp only
    split
    · have hi : i.val < s.val.length := by scalar_tac
      step as ⟨o, ho⟩
      by_cases hs : o.isSome = true
      · erw [if_pos hs]
        step as ⟨j, hj⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hj, List.take_succ_eq_append_getElem hi]
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact h2 x hx
        · rw [List.mem_singleton.1 hx, ← ho]; simpa using hs
      · erw [if_neg hs]
        simp only [WP.spec_ok]
        refine ⟨h1, h2, ?_⟩
        rw [List.getElem?_eq_getElem hi, ← ho]
        cases o <;> simp_all
    · simp only [WP.spec_ok]
      refine ⟨h1, h2, ?_⟩
      rw [List.getElem?_eq_none (by scalar_tac)]; rfl
  · simp

theorem slot_spec (t : handles.Table T) (h : U64) : t.slot h ⦃ r => match r with
    | some i => i.val = h.val % 2 ^ 16 ∧ t.numbers.val[h.val % 2 ^ 16]? = some h
    | none => t.numbers.val[h.val % 2 ^ 16]? ≠ some h ⦄ := by
  unfold handles.Table.slot handles.SLOTS
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have e : j.val = h.val % 2 ^ 16 := by
    have : i.val < 65536 := by omega
    rw [hj, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]; omega
  split
  · have hl : j.val < t.numbers.val.length := by scalar_tac
    step as ⟨x, hx⟩
    split
    · rename_i c
      simp only [WP.spec_ok]
      refine ⟨e, ?_⟩
      rw [← e, List.getElem?_eq_getElem hl, ← hx, c]
    · rename_i c
      simp only [WP.spec_ok]
      rw [← e, List.getElem?_eq_getElem hl, ← hx]; exact fun q => c (Option.some.inj q)
  · simp only [WP.spec_ok]
    rw [List.getElem?_eq_none (by scalar_tac)]; simp

theorem get_spec (t : handles.Table T) (h : U64) (w : WF t) : t.get h ⦃ r => r = look t h ⦄ := by
  unfold handles.Table.get look
  step with slot_spec as ⟨o, ho⟩
  cases o with
  | none => simp only [WP.spec_ok]; rw [if_neg ho]
  | some i =>
    have hl : i.val < t.items.val.length := by
      have := (List.getElem?_eq_some_iff.1 ho.2).1
      have := w.len; scalar_tac
    dsimp only
    step as ⟨x, hx⟩
    rw [if_pos ho.2, ← ho.1, List.getElem?_eq_getElem hl, ← hx]
    cases x <;> simp

theorem take_spec (t : handles.Table T) (h : U64) (w : WF t) :
    t.take h ⦃ r t' => r = look t h ∧ Took t h t' ⦄ := by
  unfold handles.Table.take
  step with slot_spec as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [WP.spec_ok]
    refine ⟨by rw [look, if_neg ho], w, rfl, fun g => ?_⟩
    split
    · subst g; rw [look, if_neg ho]
    · rfl
  | some i =>
    have hl : i.val < t.items.val.length := by
      have := (List.getElem?_eq_some_iff.1 ho.2).1
      have := w.len; scalar_tac
    dsimp only
    step as ⟨x, back, hx, hb⟩
    subst hb
    refine ⟨by rw [look, if_pos ho.2, ← ho.1, List.getElem?_eq_getElem hl, hx]; rfl,
      ⟨by simpa using w.len, by simpa using w.slots, w.old⟩, rfl, fun g => ?_⟩
    simp only [look, alloc.vec.Vec.set_val_eq]
    split
    · rename_i hg
      by_cases e : g = h
      · subst e; rw [if_pos rfl, ← ho.1, List.getElem?_set_self hl]; rfl
      · have : i.val ≠ g.val % 2 ^ 16 := by
          intro c; rw [← c, ho.1, ho.2] at hg; exact e (Option.some.inj hg).symm
        rw [if_neg e, List.getElem?_set_ne this]
    · simp

theorem add_spec (t : handles.Table T) (x : T) (w : WF t) : t.add x ⦃ r t' => match r with
    | some h => Added t h x t'
    | none => t' = t ∧ Full t ⦄ := by
  have hlen := w.len
  have hsl := w.slots
  unfold handles.Table.add handles.SLOTS handles.SERIALS
  dsimp only
  step with first_free_spec as ⟨s, s1, s2, s3⟩
  simp only [alloc.vec.Vec.deref, Slice.from_val, Slice.length] at s1 s2 s3
  step as ⟨i, hi⟩
  have ei : i.val = s.val := by scalar_tac
  split
  · simp only [WP.spec_ok]
    have : s.val = t.items.val.length := by scalar_tac
    refine ⟨rfl, .inl ⟨by scalar_tac, ?_⟩⟩
    rwa [this, List.take_length] at s2
  split
  · simp only [WP.spec_ok]
    exact ⟨rfl, .inr (by scalar_tac)⟩
  step as ⟨a, ha⟩
  step as ⟨i2, hi2⟩
  have ei2 : i2.val = s.val := by scalar_tac
  step as ⟨h, hh⟩
  step as ⟨n, hn⟩
  have hm : h.val % 2 ^ 16 = s.val := by scalar_tac
  have old : ∀ g : U64, Old t g → g ≠ h := by rintro g o rfl; unfold Old at o; scalar_tac
  have fin : ∀ (nu : alloc.vec.Vec U64) (it : alloc.vec.Vec (Option T)), nu.length = it.length →
      it.length ≤ 2 ^ 16 → (∀ g ∈ nu.val, g ∈ t.numbers.val ∨ g = h) →
      nu.val[s.val]? = some h → it.val[s.val]? = some (some x) →
      (∀ j, j ≠ s.val → nu.val[j]? = t.numbers.val[j]? ∧ it.val[j]? = t.items.val[j]?) →
      Added t h x ⟨n, nu, it⟩ := by
    intro nu it a1 a2 a3 a4 a5 a6
    refine ⟨⟨a1, a2, fun g hg => ?_⟩, ⟨fun o => old h o rfl, ?_, by scalar_tac⟩, fun g o => ?_, fun g => ?_⟩
    · rcases a3 g hg with c | rfl
      · have := w.old g c; unfold Old at *; dsimp only; scalar_tac
      · unfold Old; dsimp only; scalar_tac
    · unfold Old; dsimp only; scalar_tac
    · unfold Old at *; dsimp only; scalar_tac
    · simp only [look]
      by_cases e : g = h
      · subst e; rw [hm, if_pos a4, if_pos rfl, a5]; rfl
      · rw [if_neg e]
        by_cases c : g.val % 2 ^ 16 = s.val
        · rw [c, a4, s3, if_neg (fun q => e (Option.some.inj q).symm)]; simp
        · rw [(a6 _ c).1, (a6 _ c).2]
  split
  · have e : s.val = t.items.val.length := by scalar_tac
    have e' : s.val = t.numbers.val.length := by scalar_tac
    step as ⟨v, hv⟩
    step as ⟨v1, hv1⟩
    refine fin _ _ (by simp [hv, hv1, ← e, ← e']) (by simp [hv1]; scalar_tac) (by simp [hv])
      (by rw [hv, e']; simp) (by rw [hv1, e]; simp) fun j hj => ?_
    rw [hv, hv1]
    rcases Nat.lt_or_gt_of_ne hj with c | c
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]; simp
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega),
        List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]; simp
  · have e : s.val < t.items.val.length := by scalar_tac
    have e' : s.val < t.numbers.val.length := by scalar_tac
    step as ⟨_, b, _, hb⟩
    step as ⟨_, b1, _, hb1⟩
    subst hb hb1
    refine fin _ _ (by simpa using hlen) (by simpa using hsl) (fun g hg => ?_) (by simp [e']) (by simp [e])
      fun j hj => by simp [List.getElem?_set_ne hj.symm]
    simp only [alloc.vec.Vec.set_val_eq] at hg
    exact List.mem_or_eq_of_mem_set hg

theorem look_old {t : handles.Table T} (w : WF t) {h x} (e : look t h = some x) : Old t h := by
  unfold look at e
  split at e
  · rename_i c; exact w.old h (List.mem_of_getElem? c)
  · cases e

theorem Step.keep {t t' : handles.Table T} (s : Step t t') {h} (o : Old t h) :
    Old t' h ∧ (look t' h = look t h ∨ look t' h = none) := by
  rcases s with rfl | ⟨g, x, a⟩ | ⟨g, a⟩
  · exact ⟨o, .inl rfl⟩
  · refine ⟨a.grows h o, .inl ?_⟩
    rw [a.look, if_neg]; rintro rfl; exact a.new.1 o
  · refine ⟨by unfold Old at *; rwa [a.serial], ?_⟩
    rw [a.look]; split <;> simp

theorem steps_keep {t t' : handles.Table T} (s : Relation.ReflTransGen Step t t') {h} (o : Old t h) :
    Old t' h ∧ (look t' h = look t h ∨ look t' h = none) := by
  induction s with
  | refl => exact ⟨o, .inl rfl⟩
  | tail _ s ih =>
    obtain ⟨a, b⟩ := s.keep ih.1
    refine ⟨a, ?_⟩
    rcases b with b | b
    · rw [b]; exact ih.2
    · exact .inr b

theorem handles_ok (T : Type) : Handles T where
  new := by
    unfold handles.Table.new
    simp only [WP.spec_ok]
    exact ⟨⟨by simp, by simp, by simp⟩, fun h => by simp [look]⟩
  add := add_spec
  get := get_spec
  take := take_spec
  dead t t' h s o e := by rcases (steps_keep s o).2 with c | c <;> simp [c, e]
  stable t t' h x y s w e e' := by
    rcases (steps_keep s (look_old w e)).2 with c | c <;> simp_all

end Sylvanite.Impl.Bridge
