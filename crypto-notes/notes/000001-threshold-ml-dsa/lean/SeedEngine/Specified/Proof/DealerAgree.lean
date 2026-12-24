import SeedEngine.Specified.Proof.DealerIdeal
/-! Each call keeps both worlds in step, and a deal fails to do so only if its name is not new. -/
noncomputable section
namespace SeedEngine.Specified.Proof.Deals
open Finset Classical Common
open Function hiding eval
open Setup Setup.Setting Setup.Proof Dealing Promise
open scoped ENNReal
attribute [-instance] instDecidableEqSum instDecidableEqProd

variable {P : Setup.Setting} {D : Dealing P} {d n : ℕ} {s s' : St P} {T T' : Tab (Hash.Ans D)} {f : P.Func} {N : Names P}

theorem Agree.waits (i : Agree D d n (s, T) (((s', T'), f), N)) (m j τ) :
    Agree D d n (waited m j τ s, T) (((waited m j τ s', T'), next (.inl (.start m j τ)) f), N) := by
  obtain ⟨K, a, b⟩ := i.fit
  have e : s.2 m = .unused ↔ s'.2 m = .unused := by rw [show s.2 m = _ from i.runs m]; exact filled_unused
  have e' : f.opened m = none ↔ s'.2 m = .unused := by
    have := a m
    dsimp only at this
    cases c : s'.2 m <;> rw [c] at this
    exacts [by simp [this.1], by simp [this.1], by simp [this.1.opened], by simp [this.1.opened]]
  have le := le_next (.inl (.start m j τ)) f
  simp only [waited, Promise.next, e, e'] at le ⊢
  split_ifs at le ⊢ with c
  · refine ⟨i.tab, fun m' => ?_, ⟨K, fun m' => ?_, b⟩, i.size⟩ <;> dsimp only <;> by_cases k : m' = m
    · subst k; rw [update_self, update_self]; rfl
    · rw [update_of_ne k, update_of_ne k]; exact i.runs m'
    · subst k
      have := a m'
      dsimp only at this
      rw [c.1] at this
      rw [update_self]; exact ⟨update_self m' _ f.opened, this.2⟩
    · rw [update_of_ne k]; exact (a m').mono le (update_of_ne k ..) rfl .rfl fun _ _ => ⟨rfl, rfl⟩
  · exact i

theorem Agree.ready (i : Agree D d n (s, T) (((s', T'), f), N)) {τ runs} : Ready τ runs s ↔ Ready τ runs s' :=
  forall₂_congr fun j _ => by rw [show s.2 (runs j) = _ from i.runs _]; exact filled_waiting
theorem Agree.taken (i : Agree D d n (s, T) (((s', T'), f), N)) {h} : Taken s h ↔ Taken s' h :=
  exists₂_congr fun m h' => by rw [exists_and_right, exists_and_right, show s.2 m = _ from i.runs _, filled_stored]

theorem Agree.takes (i : Agree D d n (s, T) (((s', T'), f), N)) {m h k} (e : s'.2 m = .sent h k) :
    Agree D d n ((s.1, update s.2 m (filled N (.stored h k))), T)
      ((((s'.1, update s'.2 m (.stored h k)), T'), next (.inr (.store m (values D h.name k).1 (values D h.name k).2)) f), N) := by
  obtain ⟨K, a, b⟩ := i.fit
  have j : Fit f N K m (.sent h k) := e ▸ a m
  have le := le_next (.inr (.store m (values D h.name k).1 (values D h.name k).2)) f
  simp only [Promise.next, j.1.opened, j.1.name, if_pos j.1.all] at le ⊢
  refine ⟨i.tab, fun m' => ?_, ⟨K, fun m' => ?_, fun x w c => ?_⟩, i.size⟩ <;> dsimp only at *
  · by_cases c : m' = m
    · subst c; rw [update_self, update_self]
    · rw [update_of_ne c, update_of_ne c]; exact i.runs m'
  · by_cases c : m' = m
    · subst c; rw [update_self]; exact ⟨j.1.mono le rfl rfl, by simp, by simp⟩
    · rw [update_of_ne c]; exact (a m').mono le rfl rfl (by simp [c]) fun _ _ => ⟨rfl, rfl⟩
  · by_cases z : x = h.name
    · subst z
      rw [update_self] at c
      refine ⟨?_, j.1.table⟩
      cases g : f.named h.name with
      | none => rw [g] at c; exact (Option.some.inj c).symm.trans (by rw [j.1.keys]; rfl)
      | some v => rw [g] at c; exact (Option.some.inj c).symm.trans (b _ _ g).1
    · exact b x w ((update_of_ne z ..).symm.trans c)

theorem Agree.deals (i : Agree D d n (s, T) (((s', T'), f), N)) (l : 1 ≤ n) {τ runs} (h : Ready τ runs s') {x} (new : N x = none) (k t) :
    Agree D d (n - 1) (after τ runs (x, merge τ k t) s, T)
      (((after τ runs (x, k) s', T'), joins runs x (P.holders τ \ P.corrupt).toList f), update N x (some t)) := by
  obtain ⟨K, a, b⟩ := i.fit
  have w (j) (hj : j ∈ P.holders τ \ P.corrupt) : Fit f N K (runs j) (.waiting j τ) := h j hj ▸ a (runs j)
  have off {y} (c : N y ≠ none) : y ≠ x := fun e => c (e ▸ new)
  rw [joins_eq (nodup_toList _) (fun j hj => ⟨(w j (mem_toList.1 hj)).1, (w j (mem_toList.1 hj)).2.1⟩)
    fun m c => absurd new ((a m).named c)]
  simp only [mem_toList]
  refine ⟨i.tab, fun m => ?_, ⟨update K x k, fun m => ?_, fun y v c => ?_⟩, ?_⟩ <;> dsimp only [after]
  · split
    · simp only [filled, update_self, Option.getD_some]
    · exact (i.runs m).trans ((a m).filled fun y c => update_of_ne (off c) ..).symm
  · split
    · rename_i c
      obtain ⟨e, g⟩ := c.choose_spec
      have z := w _ e
      rw [g] at z
      exact ⟨⟨z.1, if_pos c, by simp, (update_self x k K).symm, (mem_sdiff.1 e).2, (mem_sdiff.1 e).1, fun j p q =>
        ⟨runs j, (w j (mem_sdiff.2 ⟨p, q⟩)).1, if_pos ⟨j, mem_sdiff.2 ⟨p, q⟩, rfl⟩⟩⟩, z.2.2⟩
    · rename_i c
      refine (a m).mono ⟨fun _ _ => id, fun m' v e => ?_, fun _ => id, fun _ _ => id⟩ rfl (if_neg c) .rfl
        fun y c => ⟨update_of_ne (off c) .., update_of_ne (off c) ..⟩
      refine (if_neg ?_).trans e
      rintro ⟨j, hj, rfl⟩
      exact absurd ((w j hj).2.1.symm.trans e) nofun
  · rw [update_of_ne (off (b y v c).2), update_of_ne (off (b y v c).2)]; exact b y v c
  · refine le_trans ?_ i.size
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' l
    rw [Nat.add_sub_cancel, Nat.cast_succ, add_comm (n : ℕ∞), ← add_assoc]
    exact add_le_add (Tab.size_update_le ..) le_rfl

theorem Agree.looks (i : Agree D d n (s, T) (((s', T'), f), N)) (c : P.Look) :
    far D (.inr c) (((s', T'), f), N) = .pure (shows D s.2 c, ((s', T'), f), N) := by
  obtain ⟨K, a, b⟩ := i.fit
  have kept (m) : (∃ h k, s'.2 m = .stored h k) ∨ f.kept m = none ∧ ∀ h k, s.2 m ≠ .stored h k := by
    refine or_iff_not_imp_left.2 fun c => ⟨?_, fun h k e => c ⟨h, filled_stored.1 ⟨k, (i.runs m).symm.trans e⟩⟩⟩
    refine Option.eq_none_iff_forall_ne_some.2 fun v e => ?_
    have z := a m
    have := (kept_iff.1 (show f.kept m = some (v.1, v.2) from e)).2.2.2
    dsimp only at z
    cases g : s'.2 m <;> rw [g] at z
    exacts [z.2.2 this, z.2.2 this, z.2 this, c ⟨_, _, g⟩]
  have full {m h k} (e : s'.2 m = .stored h k) : ∃ t, N h.name = some t ∧ s.2 m = .stored h (merge h.terms k t) ∧
      f.kept m = some (h, values D h.name k) ∧ h.party ∉ P.corrupt ∧ h.party ∈ P.holders h.terms := by
    have j : Fit f N K m (.stored h k) := e ▸ a m
    obtain ⟨t, g⟩ := Option.ne_none_iff_exists'.1 j.1.table
    obtain ⟨v, q⟩ := Option.ne_none_iff_exists'.1 j.2.2
    refine ⟨t, g, (i.runs m).trans (by simp only [e, filled, g, Option.getD_some]),
      kept_iff.2 ⟨j.1.opened, j.1.name, ?_, j.2.1⟩, j.1.honest, j.1.holds⟩
    rw [q, (b _ _ q).1, j.1.keys]
  rcases c with m | ⟨m, l, y⟩ <;> rcases kept m with ⟨h, k, e⟩ | ⟨e, g⟩
  · obtain ⟨t, p, q, r, -⟩ := full e
    rw [far_some D (z := .inl h.name) (g := made h (values D h.name k).1 ∘ id |> fun g v => some (g v)) (by simp only [step, r]; rfl) p]
    simp only [shows, q, made, comp_def, value, values, merge, Shown, id]
    congr! 6 with U
    by_cases z : Hidden h.terms U <;> simp [z]
  · rw [far_none D (a := (none, f)) (by simp only [step, e])]
    simp only [shows]
  · obtain ⟨t, p, q, r, u, v⟩ := full e
    simp only [shows, q]
    by_cases c : l ∈ (P.holders h.terms).erase h.party
    · by_cases z : l ∈ P.corrupt
      · rw [far_none D (a := (some ((values D h.name k).2 h.party l y), f)) (by simp only [step, r, if_pos c, if_pos z]), if_pos c, merge,
          if_pos]
        · rfl
        · refine ⟨fun e => ne_of_mem_erase c (Sym2.mk_isDiag_iff.1 e).symm, fun j hj => ?_, fun e => e l (Sym2.mem_mk_right ..) z⟩
          rcases Sym2.mem_iff.1 hj with rfl | rfl
          exacts [v, mem_of_mem_erase c]
      · rw [far_some D (z := .inr (h.name, s(h.party, l), y)) (g := some) (by simp only [step, r, if_pos c, if_neg z]) p, if_pos c, merge,
          if_neg]
        · rfl
        · refine fun e => e.2.2 fun j hj => ?_
          rcases Sym2.mem_iff.1 hj with rfl | rfl
          exacts [u, z]
    · rw [far_none D (a := (none, f)) (by simp only [step, r, if_neg c]), if_neg c]
  · rw [far_none D (a := (none, f)) (by simp only [step, e])]
    simp only [shows]

end SeedEngine.Specified.Proof.Deals
