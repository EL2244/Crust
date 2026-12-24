import Model.Stmt
namespace E2E.PG
open MM Fields Classical Skel Skel.Dist
attribute [local irreducible] unifT Par.send Par.out Par.conv Par.test Par.Form Par.Own Par.k Par.outAt Par.fresh

def passCs : RunOut → Option (List Common)
  | .pass _ cs _ => some cs
  | _ => none

structure RI (R : Par) (t : RunSt) : Prop where
  tag : ∀ g ∈ t.tags, (t.join g.i).isSome
  place : ∀ i, (t.join i).isSome → i ∈ R.places
  all : ∀ i, (t.join i).isSome → ¬ (R.pk ∧ i ∉ R.S) → 2 ≤ (t.tr i).length → ∀ j ∈ R.hon R.places, (t.join j).isSome

structure StepOk (R : Par) (t t' : RunSt) (x : RunIn) (c : Option (List Common)) : Prop where
  inv : RI R t'
  mono : ∀ j, (t.join j).isSome → (t'.join j).isSome ∧ (t.tr j).length ≤ (t'.tr j).length
  new : ∀ j, (t'.join j).isSome → (t.join j).isSome ∨ ∃ J, x = .join j J
  pass : ∀ cs, c = some cs → ∃ i y, x = .reply i y ∧ cs.length = R.stop i ∧ R.keeps i ∧ (t.tr i).length < R.stop i ∧
    (t'.join i).isSome ∧ R.stop i ≤ (t'.tr i).length ∧ ∀ j ∈ R.hon R.places, (t.join j).isSome

theorem RI.init (R : Par) : RI R .init := ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩

theorem stop_ge (R : Par) (i : Id) : 4 ≤ R.stop i := by
  unfold Par.stop; split
  · split <;> omega
  · split <;> omega

theorem upd_self {α β : Type} [DecidableEq α] (g : α → β) (a : α) (b : β) : upd g a b a = b := if_pos rfl
theorem upd_ne {α β : Type} [DecidableEq α] (g : α → β) {a x : α} (b : β) (h : x ≠ a) : upd g a b x = g x := if_neg h

theorem newTags_from {R : Par} {J : Join} {i : Id} {tr : List Reply} {m : Msg} {g : Tag} (h : g ∈ R.newTags J i tr m) :
    g.i = i := by
  unfold Par.newTags at h
  split at h
  · split at h
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 h; rfl
    · cases h
  · cases h

theorem StepOk.same {R : Par} {t t' : RunSt} (h : RI R t) (x : RunIn) (e1 : t'.join = t.join) (e2 : t'.tr = t.tr)
    (e3 : t'.tags = t.tags) : StepOk R t t' x none :=
  ⟨⟨by rw [e1, e3]; exact h.tag, by rw [e1]; exact h.place, by rw [e1, e2]; exact h.all⟩,
   fun j hj => by rw [e1, e2]; exact ⟨hj, Nat.le_refl _⟩, fun j hj => Or.inl (e1 ▸ hj), fun _ e => nomatch e⟩

theorem emit_spec (R : Par) (ω : Om) (s : RunSt) (J : Join) (i : Id) (tr : List Reply) :
    (R.emit ω s J i tr).2.join = s.join ∧ (R.emit ω s J i tr).2.tr = upd s.tr i tr ∧
    (∀ g ∈ (R.emit ω s J i tr).2.tags, g ∈ s.tags ∨ g.i = i) ∧
    ∀ cs, passCs (R.emit ω s J i tr).1 = some cs → cs.length = tr.length ∧ tr.length = R.stop i ∧ R.keeps i := by
  unfold Par.emit
  simp only []
  split
  · rename_i h
    refine ⟨rfl, rfl, fun g hg => Or.inl hg, fun cs e => ?_⟩
    cases e; exact ⟨List.length_map _, h⟩
  · refine ⟨rfl, rfl, fun g hg => ?_, fun cs e => nomatch e⟩
    rcases List.mem_append.1 hg with a | a
    · exact Or.inr (newTags_from a)
    · exact Or.inl a

theorem dealt_joined {R : Par} {t : RunSt} (h : RI R t) {J : Join} {i : Id} {x : Reply} (hi : (t.join i).isSome)
    (nh : ¬ (R.pk ∧ i ∉ R.S)) (h1 : (t.tr i).length = 1) (hf : R.falseTags t.tags J i (t.tr i) x = []) : ∀ j ∈ R.hon R.places, (t.join j).isSome := by
  intro j hj
  obtain ⟨hp, hc⟩ := List.mem_filter.1 hj
  by_cases e : j = i
  · exact e ▸ hi
  · have hf' : (R.places.filter fun j => j ≠ i ∧ ¬ R.Valid t.tags J i (t.tr i) x .dealt j) = [] := by
      by_cases p : R.pk
      · have hS : i ∈ R.S := Classical.byContradiction fun c => nh ⟨p, c⟩
        simpa only [Par.falseTags, h1, Par.lst, Par.lstP, if_pos p, if_true, if_pos hS] using hf
      · simpa only [Par.falseTags, h1, Par.lst, if_neg p, if_true, if_pos (h.place i hi)] using hf
    have := List.filter_eq_nil_iff.1 hf' j hp
    simp only [decide_eq_true_eq, not_and, Classical.not_not] at this
    rcases (this e).2 with a | a
    · rw [a] at hc; cases hc
    · exact h.tag _ a.2

theorem step_ok (R : Par) (ω : Om) {t : RunSt} (h : RI R t) (x : RunIn) :
    StepOk R t (R.step ω t x).2 x (passCs (R.step ω t x).1) := by
  cases x with
  | fin i =>
    simp only [Par.step]
    split
    · exact .same h _ rfl rfl rfl
    · split <;> exact .same h _ rfl rfl rfl
  | peek i J => simp only [Par.step]; split <;> exact .same h _ rfl rfl rfl
  | join i J =>
    simp only [Par.step]
    split
    · rename_i c
      obtain ⟨e1, e2, e3, e4⟩ := emit_spec R ω { t with join := upd t.join i (some J) } J i []
      have n0 : ∀ j, (t.join j).isSome → j ≠ i := fun j hj e => by
        rw [e] at hj; have := c.2.2; cases hh : t.join i <;> simp [hh] at hj this
      have up : ∀ j, (t.join j).isSome → (upd t.join i (some J) j).isSome := fun j hj => by rw [upd_ne _ _ (n0 j hj)]; exact hj
      have dn : ∀ j, (upd t.join i (some J) j).isSome → (t.join j).isSome ∨ j = i := fun j hj => by
        by_cases e : j = i
        · exact Or.inr e
        · rw [upd_ne _ _ e] at hj; exact Or.inl hj
      refine ⟨⟨fun g hg => ?_, fun j hj => ?_, fun j hj nh hl k hk => ?_⟩, fun j hj => ?_, fun j hj => ?_, fun cs e => ?_⟩
      · rw [e1]
        rcases e3 g hg with a | a
        · exact up _ (h.tag g a)
        · rw [a]; show (upd t.join i (some J) i).isSome; rw [upd_self]; rfl
      · rw [e1] at hj
        rcases dn j hj with a | a
        · exact h.place j a
        · exact a ▸ c.1
      · rw [e1] at hj ⊢; rw [e2] at hl
        rcases dn j hj with a | a
        · rw [upd_ne _ _ (n0 j a)] at hl; exact up _ (h.all j a nh hl k hk)
        · rw [a, upd_self] at hl; simp at hl
      · rw [e1, e2, upd_ne _ _ (n0 j hj)]; exact ⟨up j hj, Nat.le_refl _⟩
      · rw [e1] at hj
        rcases dn j hj with a | a
        · exact Or.inl a
        · exact Or.inr ⟨J, a ▸ rfl⟩
      · have := (e4 cs e).2.1; have := stop_ge R i; simp at *; omega
    · exact .same h _ rfl rfl rfl
  | reply i y =>
    simp only [Par.step]
    split
    · exact .same h _ rfl rfl rfl
    · rename_i J hJ
      have hi : (t.join i).isSome := by rw [hJ]; rfl
      split
      · exact .same h _ rfl rfl rfl
      · rename_i c
        split
        · exact .same h _ rfl rfl rfl
        · split
          · split <;> exact .same h _ rfl rfl rfl
          · rename_i hf
            split
            · obtain ⟨e1, e2, e3, e4⟩ := emit_spec R ω t J i (t.tr i ++ [y])
              have len : ∀ j, (t.tr j).length ≤ (upd t.tr i (t.tr i ++ [y]) j).length := fun j => by
                by_cases e : j = i
                · rw [e, upd_self]; simp
                · rw [upd_ne _ _ e]; exact Nat.le_refl _
              refine ⟨⟨fun g hg => ?_, fun j hj => h.place j (e1 ▸ hj), fun j hj nh hl => ?_⟩,
                fun j hj => ⟨e1 ▸ hj, e2 ▸ len j⟩, fun j hj => Or.inl (e1 ▸ hj), fun cs e => ?_⟩
              · rw [e1]
                rcases e3 g hg with a | a
                · exact h.tag g a
                · exact a ▸ hi
              · rw [e1] at hj ⊢; rw [e2] at hl
                by_cases e : j = i
                · rw [e, upd_self, List.length_append, List.length_singleton] at hl
                  by_cases o : (t.tr i).length = 1
                  · exact dealt_joined h hi (e ▸ nh) o hf
                  · exact h.all i hi (e ▸ nh) (by omega)
                · rw [upd_ne _ _ e] at hl; exact h.all j hj nh hl
              · obtain ⟨a, b, d⟩ := e4 cs e
                have := stop_ge R i
                rw [List.length_append, List.length_singleton] at a b
                refine ⟨i, y, rfl, by omega, d, by omega, e1 ▸ hi, ?_, h.all i hi d.2 (by omega)⟩
                rw [e2, upd_self, List.length_append, List.length_singleton]; omega
            · exact .same h _ rfl rfl rfl

theorem rekey_isSome (t : RunSt) (g : Id → Vec) (j : Id) : ((Par.rekey t g).join j).isSome = (t.join j).isSome := by
  simp [Par.rekey]
theorem RI.rekey {R : Par} {t : RunSt} (h : RI R t) (g : Id → Vec) : RI R (Par.rekey t g) :=
  ⟨fun x hx => (rekey_isSome ..).trans (h.tag x hx), fun i hi => h.place i ((rekey_isSome ..).symm.trans hi),
   fun i hi nh hl j hj => (rekey_isSome ..).trans (h.all i ((rekey_isSome ..).symm.trans hi) nh hl j hj)⟩
theorem StepOk.rekey {R : Par} {t u : RunSt} {x : RunIn} {c} {z : Id → Vec} (h : StepOk R (Par.rekey t z) u x c)
    (g : Id → Vec) : StepOk R t (Par.rekey u g) x c :=
  ⟨h.inv.rekey g, fun j hj => by rw [rekey_isSome]; exact h.mono j ((rekey_isSome ..).trans hj),
   fun j hj => by have := h.new j ((rekey_isSome ..).symm.trans hj); rwa [rekey_isSome] at this,
   fun cs e => by
    obtain ⟨i, y, a1, a2, a3, a4, a5, a6, a7⟩ := h.pass cs e
    exact ⟨i, y, a1, a2, a3, a4, (rekey_isSome ..).trans a5, a6, fun j hj => (rekey_isSome ..).symm.trans (a7 j hj)⟩⟩

theorem not_supp_zero {α : Type} {x : α} (h : (Dist.zero : Dist α).Supp x) : False := by
  obtain ⟨_, hw, _⟩ := h; cases hw

theorem stepKB_ok (R : Par) (ω : Om) (t : RunSt) (law) (fx : Option Fix) (x : RunIn) {r}
    (h : (R.stepKB ω t law fx x).Supp r) : r.2.1 = (R.step ω t x).2 ∧ passCs r.1 = passCs (R.step ω t x).1 := by
  unfold Par.stepKB at h
  simp only [] at h
  split at h
  · rename_i e
    split at h
    · obtain ⟨d, -, rfl⟩ := supp_map h; rw [e]; exact ⟨rfl, rfl⟩
    · exact (not_supp_zero h).elim
  · rename_i e
    split at h
    · rw [supp_pure h, e]; exact ⟨rfl, rfl⟩
    · exact (not_supp_zero h).elim
  · rw [supp_pure h]; exact ⟨rfl, rfl⟩

theorem stepR_ok (R : Par) (ω : Om) {t : RunSt} (hi : RI R t) (x : RunIn) {r} (h : (R.stepR ω t x).Supp r) :
    StepOk R t r.2 x (passCs r.1) := by
  unfold Par.stepR at h
  simp only [] at h
  have k := step_ok R ω (hi.rekey fun j => ((Par.keyAt t j).sub ((R.kappa t).at R.cOld j)).vec) x
  split at h
  · rename_i e
    split at h
    · rw [supp_pure h]; rw [e] at k; simp only [passCs] at k ⊢; exact k.rekey _
    · exact (not_supp_zero h).elim
  · rw [supp_pure h]; exact k.rekey _

theorem engI_act {R : Par} {ω : Om} {t : RunSt} {fx : Option Fix} (hi : RI R t) (x : RunIn) {r}
    (h : (engI.step (some (R, ω, t, fx)) (.act x)).Supp r) :
    ∃ t' fx', r.2 = some (R, ω, t', fx') ∧ StepOk R t t' x (passCs r.1) := by
  simp only [engI] at h
  split at h
  · obtain ⟨y, hy, rfl⟩ := supp_map h
    exact ⟨_, _, rfl, stepR_ok R ω hi x hy⟩
  · obtain ⟨y, hy, rfl⟩ := supp_map h
    obtain ⟨a, b⟩ := stepKB_ok R ω t _ fx x hy
    refine ⟨y.2.1, y.2.2, rfl, ?_⟩
    show StepOk R t y.2.1 x (passCs y.1)
    rw [a, b]; exact step_ok R ω hi x

theorem engI_init {st : engI.σ} {R : Par} {r} (h : (engI.step st (.init R)).Supp r) :
    r.1 = .quiet ∧ ∃ ω, r.2 = some (R, ω, .init, none) := by
  cases st with
  | none =>
    simp only [engI] at h
    split at h
    · obtain ⟨ω, -, rfl⟩ := supp_map h; exact ⟨rfl, ω, rfl⟩
    · exact (not_supp_zero h).elim
  | some s => exact (not_supp_zero h).elim

end E2E.PG
