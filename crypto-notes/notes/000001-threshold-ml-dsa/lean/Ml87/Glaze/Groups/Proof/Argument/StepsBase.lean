import Ml87.Glaze.Groups.Proof.Argument.Paths
-- A copy of `Ml87.Glaze.Joined.Proof.Argument.StepsBase` for keys on small groups.
/-! # Rules for runs with no unlucky draw -/
noncomputable section
namespace Glaze.Game.Joined.Argument
open Common hiding Vec
open Common.Threshold Polynomial Function Classical
open Finset hiding image
open scoped ENNReal
open Glaze.Game.Argument (Tied Costs Leads Single anyOf_spec anyOf_none anyOf_some anyOf_eq bind_same walk_stays lawWith_each_still ind_exists_le mean_union ro_keeps mean_seed mean_some mean_given)
variable {Γ : Setting} {α β : Type} {κ : Kind} {C : Finset (Party Γ.ρ)} {s s' s'' : Lab Γ}

/-! ## The flag never falls -/
theorem mem_prim {z : Ora₃ Γ} {r : z.Ans × Lab Γ} : r ∈ (prim z s).support ↔
    s.full z = some r.1 ∧ r.2 = s ∨ s.full z = none ∧ r.1 ∈ z.law.support ∧ r.2 = s.put z r.1 := by
  obtain ⟨a, t⟩ := r
  unfold prim; rcases h : s.full z with _ | v
  · simp only [Option.elim, PMF.mem_support_map_iff, Prod.mk.injEq, reduceCtorEq, false_and, false_or, true_and]
    exact ⟨fun ⟨v, hv, e, e'⟩ => by subst e; exact ⟨hv, e'.symm⟩, fun ⟨hv, e⟩ => ⟨a, hv, rfl, e.symm⟩⟩
  · simp only [Option.elim, PMF.mem_support_pure_iff, Prod.mk.injEq, reduceCtorEq, false_and, or_false, Option.some.injEq]
    exact ⟨fun ⟨e, e'⟩ => ⟨e.symm, e'⟩, fun ⟨e, e'⟩ => ⟨e.symm, e'⟩⟩
theorem Lab.put_bad (z : Ora₃ Γ) (v : z.Ans) (h : s.bad) : (s.put z v).bad := by
  unfold Lab.put; split_ifs <;> exact .inl h
theorem prim_bad (z : Ora₃ Γ) (s : Lab Γ) (h : s.bad) : ∀ r ∈ (prim z s).support, r.2.bad := fun r hr => by
  rcases mem_prim.1 hr with ⟨-, e⟩ | ⟨-, -, e⟩ <;> rw [e]
  exacts [h, Lab.put_bad z _ h]
theorem lab_bad (x : Low Γ) (s : Lab Γ) (h : s.bad) : ∀ r ∈ (lab x s).support, r.2.bad := fun r hr => by
  cases x with
  | read z => exact lawWith_inv (Inv := Lab.bad) prim_bad _ h r hr
  | write z v => rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h
  | mark u => rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h
  | look => obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact h
  | _ => obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact .inl h
/-- After an unlucky draw each later state holds the flag. -/
theorem bad_stays (p : Work Γ α) (h : s.bad) : ∀ r ∈ (lawWith lab p s).support, r.2.bad :=
  lawWith_inv (Inv := Lab.bad) lab_bad p h

/-! ## Runs -/
theorem goes_pure {a b : α} : Goes s (pure a) b s' ↔ b = a ∧ s' = s ∧ ¬ s.bad := by
  simp only [Goes, mem_lawWith_pure, Prod.mk.injEq]
  exact ⟨fun ⟨⟨e, e'⟩, h⟩ => ⟨e, e', e' ▸ h⟩, fun ⟨e, e', h⟩ => ⟨⟨e, e'⟩, e' ▸ h⟩⟩
theorem goes_bind {p : Work Γ α} {f : α → Work Γ β} {b} : Goes s (p >>= f) b s'' ↔ ∃ a s', Goes s p a s' ∧ Goes s' (f a) b s'' := by
  simp only [Goes, mem_lawWith_seq]
  exact ⟨fun ⟨⟨x, hx, hr⟩, h⟩ => ⟨x.1, x.2, ⟨hx, fun b => h (bad_stays _ b _ hr)⟩, hr, h⟩, fun ⟨a, t, h, h'⟩ => ⟨⟨(a, t), h.1, h'.1⟩, h'.2⟩⟩
theorem goes_map {p : Work Γ α} {f : α → β} {b} : Goes s (f <$> p) b s' ↔ ∃ a, Goes s p a s' ∧ b = f a := by
  simp only [Goes, mem_lawWith_map, Prod.mk.injEq]
  exact ⟨fun ⟨⟨x, hx, e, e'⟩, h⟩ => ⟨x.1, ⟨e' ▸ hx, h⟩, e.symm⟩, fun ⟨a, h, e⟩ => ⟨⟨(a, s'), h.1, e.symm, rfl⟩, h.2⟩⟩
theorem goes_sample {l : PMF α} {a} : Goes s (sample l) a s' ↔ a ∈ l.support ∧ s' = s ∧ ¬ s.bad := by
  simp only [Goes, mem_lawWith_sample]
  exact ⟨fun ⟨⟨e, e'⟩, h⟩ => ⟨e, e', e' ▸ h⟩, fun ⟨e, e', h⟩ => ⟨⟨e, e'⟩, e' ▸ h⟩⟩
theorem goes_draw {l : PMF α} {f : α → Work Γ β} {b} : Goes s (sample l >>= f) b s' ↔ ∃ a ∈ l.support, Goes s (f a) b s' := by
  simp only [Goes, lawWith_sample_seq, PMF.mem_support_bind_iff]
  exact ⟨fun ⟨⟨a, ha, hr⟩, h⟩ => ⟨a, ha, hr, h⟩, fun ⟨a, ha, hr, h⟩ => ⟨⟨a, ha, hr⟩, h⟩⟩
/-- A loop: `I` holds between the passes, `Rel` relates the states, and `P i` says what pass `i` leaves. -/
theorem goes_each {n : ℕ} {f : Fin n → Work Γ α} {I : Lab Γ → Prop} {Rel : Lab Γ → Lab Γ → Prop} {P : Fin n → α → Lab Γ → Prop}
    (refl : ∀ t, Rel t t) (trans : ∀ t u w, Rel t u → Rel u w → Rel t w) (keep : ∀ i a t u, I t → Rel t u → P i a t → P i a u)
    (step : ∀ i t a u, I t → Goes t (f i) a u → I u ∧ Rel t u ∧ P i a u) {v} (hs : I s) (h : Goes s (each n f) v s') :
    I s' ∧ Rel s s' ∧ ∀ i, P i (v i) s' := by
  induction n generalizing s with
  | zero => obtain ⟨-, rfl, -⟩ := goes_pure.1 h; exact ⟨hs, refl _, fun i => i.elim0⟩
  | succ n ih =>
    rw [each_succ] at h
    obtain ⟨a, t, h₁, h⟩ := goes_bind.1 h; obtain ⟨w, u, h₂, h⟩ := goes_bind.1 h; obtain ⟨rfl, rfl, -⟩ := goes_pure.1 h
    obtain ⟨it, rt, pt⟩ := step 0 _ _ _ hs h₁
    obtain ⟨iu, ru, pu⟩ := ih (P := fun i => P i.succ) (fun i => keep i.succ) (fun i => step i.succ) it h₂
    exact ⟨iu, trans _ _ _ rt ru, Fin.cases (keep 0 a _ _ it ru pt) pu⟩
theorem goes_low {x : Low Γ} {a} : Goes s (low x) a s' ↔ (a, s') ∈ (lab x s).support ∧ ¬ s'.bad := by rw [Goes, low, lawWith_call]
theorem goes_read {z : Ora₃ Γ} {a} : Goes s (low (.read z)) a s' ↔ (a, s') ∈ (lawWith prim (ahead z) s).support ∧ ¬ s'.bad := goes_low
theorem goes_write {z : Ora₃ Γ} {v : z.Ans} {a} : Goes s (low (.write z v)) a s' ↔
    s' = { s with table := update s.table z (some v), known := insert (key z v) (s.known ∪ holds z) } ∧ ¬ s.bad := by
  rw [goes_low, lab, PMF.mem_support_pure_iff, Prod.mk.injEq]
  exact ⟨fun ⟨⟨_, e⟩, h⟩ => ⟨e, by subst e; exact h⟩, fun ⟨e, h⟩ => ⟨⟨rfl, e⟩, by subst e; exact h⟩⟩
theorem goes_mark {u : Seed} {a} : Goes s (low (.mark u)) a s' ↔ s' = { s with known := insert u s.known } ∧ ¬ s.bad := by
  rw [goes_low, lab, PMF.mem_support_pure_iff, Prod.mk.injEq]
  exact ⟨fun ⟨⟨_, e⟩, h⟩ => ⟨e, by subst e; exact h⟩, fun ⟨e, h⟩ => ⟨⟨rfl, e⟩, by subst e; exact h⟩⟩
theorem goes_fresh {u : Seed} : Goes s (low .fresh) u s' ↔
    s' = { s with known := insert u s.known, bad := s.bad ∨ u ∈ s.known } ∧ ¬ s.bad ∧ u ∉ s.known := by
  rw [goes_low, lab, PMF.mem_support_map_iff]
  exact ⟨fun ⟨⟨_, _, e⟩, h⟩ => by cases e; exact ⟨rfl, not_or.1 h⟩,
    fun ⟨e, h⟩ => ⟨⟨u, PMF.mem_support_uniformOfFintype _, by rw [e]⟩, by subst e; exact not_or.2 h⟩⟩
theorem goes_top {y : Roof Γ} {x : Seed} : Goes s (low (.top y)) x s' ↔ s' = { s with
      table := update s.table y.point (some (y.value x)), known := insert x (s.known ∪ holds y.point), bad := s.bad ∨ x ∈ s.known ∪ holds y.point } ∧
      ¬ s.bad ∧ x ∉ s.known ∪ holds y.point := by
  rw [goes_low, lab, PMF.mem_support_map_iff]
  exact ⟨fun ⟨⟨_, _, e⟩, h⟩ => by cases e; exact ⟨rfl, not_or.1 h⟩,
    fun ⟨e, h⟩ => ⟨⟨x, PMF.mem_support_uniformOfFintype _, by rw [e]⟩, by subst e; exact not_or.2 h⟩⟩
theorem goes_look {id l K x e} : Goes s (low (.look id l K x)) e s' ↔
    ∃ T, (e, T) ∈ (lawWith (ro Ora₃.law) (s.table.extract id l K x) s.chal).support ∧ s' = { s with chal := T } ∧ ¬ s.bad := by
  rw [goes_low, lab, PMF.mem_support_map_iff]
  exact ⟨fun ⟨⟨y, hy, e⟩, h⟩ => by cases e; exact ⟨y.2, hy, rfl, h⟩, fun ⟨T, hT, e, h⟩ => ⟨⟨_, hT, by rw [e]⟩, by subst e; exact h⟩⟩
theorem goes_toil {t : Start Γ κ} {γ a} : Goes s (low (.toil κ t γ)) a s' ↔
    ∃ T, (a, T) ∈ (lawWith (ro Ora₃.law) (labour t γ) s.chal).support ∧ s' = { s with
      chal := T, done := update s.done (κ, t.name) (some (label t.said, a.2.2.2.2)), bad := s.bad ∨ s.done (κ, t.name) = none ∧ s.Clash κ t.name a.2.2.2.2 } ∧
      ¬ s.bad ∧ ¬ (s.done (κ, t.name) = none ∧ s.Clash κ t.name a.2.2.2.2) := by
  rw [goes_low, lab, PMF.mem_support_map_iff]
  exact ⟨fun ⟨⟨y, hy, e⟩, h⟩ => by cases e; exact ⟨y.2, hy, rfl, not_or.1 h⟩,
    fun ⟨T, hT, e, h⟩ => ⟨⟨_, hT, by rw [e]⟩, by subst e; exact not_or.2 h⟩⟩

/-! ## What stays while the state grows -/
theorem Written.mono {z : Ora₃ Γ} (h : ∀ b x, s.done b = some x → s'.done b = some x) (w : Written C s z) : Written C s' z := by
  cases z with
  | leaf κ b p x => obtain ⟨c, y, hy, hp⟩ := w; exact ⟨c, y, h _ _ hy, hp⟩
  | _ => exact w
theorem Written.not_drawn {z : Ora₃ Γ} (w : Written C s z) : ¬ Drawn C z := by
  cases z with
  | leaf κ b p x => exact w.1
  | entries b k x salt => exact w
  | matrix => exact id
  | _ => exact w.elim
theorem Written.not_foul {z : Ora₃ Γ} (w : Written C s z) : ¬ Foul C z := by
  cases z with
  | matrix => exact w
  | leaf | entries => exact id
  | _ => exact w.elim
theorem Written.not_challenge {z : Ora₃ Γ} (w : Written C s z) : ¬ IsChallenge z := by cases z <;> first | exact id | exact w.elim
namespace Extends
theorem refl (s : Lab Γ) : Extends C s s := ⟨Subset.rfl, fun _ _ => id, fun _ _ => id, fun _ _ _ => id, fun _ _ _ => .inl⟩
theorem trans (h : Extends C s s') (h' : Extends C s' s'') : Extends C s s'' :=
  ⟨h.known.trans h'.known, fun z w e => h'.chal z w (h.chal z w e), fun b x e => h'.done b x (h.done b x e),
    fun z v d e => h'.kept z v d (h.kept z v d e), fun z v d e => by
      rcases h'.new z v d e with e | k | w
      · exact (h.new z v d e).imp_right (Or.imp_right (Written.mono h'.done))
      · exact .inr (.inl fun m => k (h.known m))
      · exact .inr (.inr w)⟩
variable (h : Extends C s s')
include h
/-- A known string gets no new preimage at a point that is never written over. -/
theorem old {z : Ora₃ Γ} {v} (d : Drawn C z) (k : key z v ∈ s.known) : s'.table z = some v ↔ s.table z = some v :=
  ⟨fun e => (h.new z v d.digest e).elim id fun o => o.elim (absurd k) fun w => absurd d w.not_drawn, h.kept z v d⟩
theorem chal_eq {z : Ora₃ Γ} (o : s.chal z ≠ none) : s'.chal z = s.chal z := by
  obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.1 o; rw [h.chal z w e, e]
theorem chal_ne {z : Ora₃ Γ} (o : s.chal z ≠ none) : s'.chal z ≠ none := h.chal_eq o ▸ o
theorem shut {b : Name Γ} {p u} (w : Shut s κ b p u) : Shut s' κ b p u := ⟨h.known w.1, fun x e => by
  rcases h.new (.leaf κ b p x) _ trivial e with e | k | ⟨-, y⟩
  · obtain ⟨y, hy, hp⟩ := w.2 x e; exact ⟨y, h.done _ _ hy, hp⟩
  · exact absurd w.1 k
  · exact y⟩
theorem ready {z : Ora₃ Γ} (r : Ready s z) : Ready s' z := by
  cases z with
  | digest | matrix | mix => exact h.chal_ne r
  | points => exact ⟨h.chal_ne r.1, h.chal_ne r.2⟩
  | finish => exact ⟨h.chal_ne r.1, h.chal_ne r.2.1, h.chal_ne r.2.2⟩
  | _ => trivial
theorem forks (l r x : Seed) : Forks s.table l r x → Forks s'.table l r x := h.kept (.fork l r) x trivial
theorem planted {b : Name Γ} {y : Blank κ} {d} (w : Planted s b y d) : Planted s' b y d :=
  ⟨h.kept _ _ trivial w.1, fun p => ⟨(w.2 p).1.mono h.forks, h.shut (w.2 p).2⟩⟩
theorem stands {id i m} (w : Stands s id i m) : Stands s' id i m := ⟨h.planted w.1, fun b u hb => by
  obtain ⟨y, hy, d, p, l⟩ := w.2 b u hb; exact ⟨y, hy, d, h.planted p, h.kept (.node ..) _ trivial l⟩⟩
end Extends

end Glaze.Game.Joined.Argument
