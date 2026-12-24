import Ml87.Glaze.Centred.Proof.Plants.SeedsCode
import Ml87.Glaze.Centred.Proof.Plants.LocksTools
-- A copy of `Glaze.Centred.Proof.Plants.SeedsKeep` at the constants of ML-DSA-87.
/-! # Hidden seeds: what level 4 keeps -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Seeding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {ρ : Row} {Γ : Setting} {π : Primitives} {R₀ : ℕ} {α β : Type}
variable {C : Finset (Party Γ.ρ)} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {b b' : Notes π Γ.ρ} {T T' : Tb π Γ R₀}

/-! ## Tables -/
theorem grows (p : OnLow π Γ R₀ α) {r} (hr : r ∈ (lawWith (ro Low.law) p T).support) (y) (h : T y ≠ none) : r.2 y ≠ none :=
  lawWith_inv (Inv := fun T => T y ≠ none) (fun _ _ h r hr => (mem_ro _ hr).1 ▸ ne_none_update h) p h r hr
def outside (P : Name Γ.ρ → Prop) : Low π Γ R₀ → Bool | .root n => decide (¬ P n) | _ => false
/-- All names that the program reads meet `P`. -/
abbrev Only (P : Name Γ.ρ → Prop) (p : OnLow π Γ R₀ α) : Prop := p.Calls (outside P) 0
variable {P : Name Γ.ρ → Prop}
theorem Only.run {p : OnLow π Γ R₀ α} (h : Only P p) {r} (hr : r ∈ (lawWith (ro Low.law) p T).support) (n) (a : r.2 (.root n) ≠ none) : T (.root n) ≠ none ∨ P n := by
  induction p generalizing T with
  | ret a => cases (PMF.mem_support_pure_iff ..).1 hr; exact .inl a
  | draw l k ih => obtain ⟨x, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih x (h x) hx
  | ask y k ih =>
    obtain ⟨x, hx, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    refine (ih x.1 (by simpa using h.2 x.1) hr).elim (fun c => ?_) .inr
    rw [(mem_ro _ hx).1] at c
    by_cases e : y = .root n
    · subst e; exact .inr (by simpa [outside] using h.1)
    · exact .inl (by rwa [update_of_ne (Ne.symm e)] at c)
theorem Only.seq {p : OnLow π Γ R₀ α} {f : α → OnLow π Γ R₀ β} (h : Only P p) (hf : ∀ a, Only P (f a)) : Only P (p >>= f) := Prog.Calls.bind h hf
theorem only_closed (c : Prog Empty Nil α) : Only P (closed c : OnLow π Γ R₀ α) := by
  induction c with
  | ret a => trivial
  | draw l f ih => exact ih
  | ask x => exact x.elim
theorem only_beside {i d} {f : Party Γ.ρ → OnLow π Γ R₀ β} (h : ∀ j, Only P (f j)) : Only P (beside i d f) :=
  Prog.Calls.each (a := 0) fun j => Prog.Calls.ite (h j) trivial
theorem only_pad {i j cm e} : Only P (padAt C 4 z u i j cm e) := by unfold padAt; cases linkOf C z j e.1 <;> exact Prog.Calls.call_zero rfl _
theorem only_tag {i j cm e x} : Only P (tagAt C 4 z u i j cm e x) := by unfold tagAt; cases linkOf C z j e.1 <;> exact Prog.Calls.call_zero rfl _
theorem only_same {sid i j e x} : Only P (sameAt C 4 z u sid i j e x) := by unfold sameAt; cases linkOf C z i e.1 <;> exact Prog.Calls.call_zero rfl _
theorem only_root {s : Sec π Γ.ρ} {sid G} (h : (s.name sid G).Hidden → P (s.name sid G)) : Only P (rootAt (R₀ := R₀) 4 s sid G) := by
  unfold rootAt; split
  · next c => exact Prog.Calls.call_zero (by simp [outside, h c.2]) _
  · exact Prog.Calls.call_zero rfl _
theorem Filled.mono {s : Sec π Γ.ρ} {sid G} (h : Filled T s sid G) (g : ∀ y, ¬ Plain y → T y ≠ none → T' y ≠ none) : Filled T' s sid G := by
  unfold Filled at h ⊢; split <;> simp only [*, if_true, if_false] at h <;> exact g _ id h
theorem root_fills {s : Sec π Γ.ρ} {sid G r} (hr : r ∈ (lawWith (ro Low.law) (rootAt 4 s sid G) T).support) : Filled r.2 s sid G := by
  unfold Filled; unfold rootAt at hr
  split <;> simp only [*, le_refl, and_self, and_false, if_true, if_false, low, lawWith_call] at hr <;> simp [(mem_ro _ hr).1]
theorem each_fills {n} {f : Fin n → OnLow π Γ R₀ α} {W : Fin n → Tb π Γ R₀ → Prop} (mono : ∀ j T T', (∀ y, T y ≠ none → T' y ≠ none) → W j T → W j T')
    (h : ∀ j T r, r ∈ (lawWith (ro Low.law) (f j) T).support → W j r.2) {r} (hr : r ∈ (lawWith (ro Low.law) (each n f) T).support) (j) : W j r.2 := by
  induction n generalizing T with
  | zero => exact j.elim0
  | succ n ih =>
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    cases j using Fin.cases with
    | zero => exact mono _ _ _ (grows _ hr) (h _ _ _ hx)
    | succ j =>
      obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
      rw [mem_lawWith_pure.1 hr]
      exact ih (fun j => mono j.succ) (fun j => h j.succ) hy j

/-! ## Notes -/
/-- What a later state of a run keeps. -/
def Later (s s' : Sec π ρ) : Prop :=
  (s.sid ≠ none → s'.sid = s.sid ∧ s'.seeds = s.seeds ∧ s'.origin = s.origin) ∧ (s.stage = 4 → s'.stage = 4) ∧ (s.stage ≠ 0 → s'.stage ≠ 0)
theorem Later.name {s s' : Sec π ρ} (h : Later s s') (a : s.sid ≠ none) : s'.name = s.name := by
  funext sid G; simp only [Sec.name, h.1 a]
/-- The name of a run at one of its groups. -/
def Own (b : Notes π Γ.ρ) (n : Name Γ.ρ) : Prop :=
  n.Hidden ∧ ∃ x, (b.sec x).sid = some n.1 ∧ x.1 ∈ n.2.1 ∧ n = (b.sec x).name n.1 n.2.1 ∧ (#n.2.1 ≤ 2 ∨ (b.sec x).stage = 4)
theorem Keep.table (k : Keep C b T) (grow : ∀ y, ¬ Plain y → T y ≠ none → T' y ≠ none) (names : ∀ n, T' (.root n) ≠ none → T (.root n) ≠ none ∨ Own b n) : Keep C b T' :=
  { k with names := fun n h => (names n h).elim (k.names n) id, read := fun x sid h j => (k.read x sid h j).mono grow }
theorem Keep.update (k : Keep C b T) {x s o m d} (fine : Notes.Fine C 4 ⟨update b.sec x s, o, m, d⟩) (later : Later (b.sec x) s)
    (grow : ∀ y, T y ≠ none → T' y ≠ none) (names : ∀ n, T' (.root n) ≠ none → T (.root n) ≠ none ∨ Own ⟨update b.sec x s, o, m, d⟩ n)
    (read : ∀ sid, s.sid = some sid → (b.sec x).sid = none → ∀ j, Filled T' s sid {x.1, j})
    (active : ∀ U cm j, s.origin U = some cm → Deals j U → (b.sec x).origin U = some cm ∨ (b.sec (j, cm)).stage ≠ 0 ∨ (j, cm) = x ∧ s.stage ≠ 0)
    (mail : ∀ j cm i, m (j, cm, i) ≠ none → b.mail (j, cm, i) ≠ none ∨ (j, cm) = x ∧ s.stage ≠ 0) (first : ∀ U, s.stage = 1 → s.seeds U ≠ none → Deals x.1 U) :
    Keep C ⟨update b.sec x s, o, m, d⟩ T' := by
  have all (y) : Later (b.sec y) (Function.update b.sec x s y) := by
    by_cases e : y = x
    · subst e; rwa [update_self]
    · rw [update_of_ne e]; exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, id, id⟩
  have now {y} (h : y = x ∧ s.stage ≠ 0) : (Function.update b.sec x s y).stage ≠ 0 := by rw [h.1, update_self]; exact h.2
  refine ⟨fine, fun n h => (names n h).elim (fun h => ?_) id, fun y sid h j => ?_, fun y U cm j h e => ?_, fun j cm i h => ?_, fun y U h e => ?_⟩
  · obtain ⟨a, y, c, e, f, g⟩ := k.names n h
    have ne : (b.sec y).sid ≠ none := by simp [c]
    exact ⟨a, y, ((all y).1 ne).1.trans c, e, by rwa [(all y).name ne], g.imp_right (all y).2.1⟩
  · by_cases a : (b.sec y).sid = none
    · by_cases e : y = x
      · subst e; simp only [update_self] at h ⊢; exact read sid h a j
      · simp only [update_of_ne e, a] at h; cases h
    · have := (k.read y sid (((all y).1 a).1.symm.trans h) j).mono fun y _ => grow y
      unfold Filled at this ⊢
      rwa [(all y).name a, ((all y).1 a).2.1]
  · by_cases a : y = x
    · subst a; simp only [update_self] at h
      exact (active U cm j h e).elim (fun c => (all _).2.2 (k.active _ U cm j c e)) fun c => c.elim (all _).2.2 now
    · simp only [update_of_ne a] at h; exact (all _).2.2 (k.active _ U cm j h e)
  · exact (mail j cm i h).elim (fun c => (all _).2.2 (k.mail j cm i c)) now
  · by_cases a : y = x
    · subst a; simp only [update_self] at h e; exact first U h e
    · simp only [update_of_ne a] at h e; exact k.first y U h e
theorem leaves_last {p : OnLow π Γ R₀ α} {f : α → β} {r} (hr : r ∈ (lawWith (ro Low.law) (p >>= fun a => pure (f a)) T).support) :
    ∃ a, r.1 = f a ∧ (a, r.2) ∈ (lawWith (ro Low.law) p T).support := by
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  cases mem_lawWith_pure.1 hr
  exact ⟨x.1, rfl, hx⟩
theorem Keep.step (k : Keep C b T) {y} (o : b.Open C R₀ y) : ∀ r ∈ (step C 4 z u y (b, T)).support, Keep C r.2.1 r.2.2 := fun r hr => by
  have fine := Notes.Fine.step (b := (b, T)) k.fine o r hr
  by_cases c : Locking.Coded y
  swap
  · cases y with
    | peek => cases (PMF.mem_support_pure_iff ..).1 hr; exact k
    | put n w =>
      cases (PMF.mem_support_pure_iff ..).1 hr
      refine k.table (fun y _ h => ?_) fun _ => .inl
      cases y with
      | pub y => cases e : w y <;> simp [written, e, h]
      | _ => exact h
    | _ => exact (c trivial).elim
  rw [Locking.step_code c, PMF.mem_support_map_iff] at hr
  obtain ⟨r, hr, rfl⟩ := hr
  have grow := grows _ hr
  have still (e : r.1.2 = b) (h : Only (Own b) (code C 4 z u y b)) : Keep C r.1.2 r.2 := e ▸ k.table (fun y _ => grow y) (h.run hr)
  cases y with
  | peek | put => exact c.elim
  | pub y => exact still (by obtain ⟨_, e, -⟩ := leaves_last hr; rw [e]) (Prog.Calls.map (Prog.Calls.call_zero rfl _))
  | root i cm G => exact still (by obtain ⟨_, e, -⟩ := leaves_last hr; rw [e]) (Prog.Calls.map (Prog.Calls.call_zero rfl _))
  | use i cm y =>
    obtain ⟨sid, hs⟩ := Option.ne_none_iff_exists'.1 ((k.fine.stage i cm).2.2 (.inr o.2.1))
    refine still (by obtain ⟨_, e, -⟩ := leaves_last hr; rw [e]) (Prog.Calls.map ?_)
    simp only [Nat.reduceLeDiff, if_false, hs, Option.getD_some]
    exact (only_root fun h => ⟨h, (i, cm), hs, o.2.2.1, rfl, .inr o.2.1⟩).seq fun _ => by cases y <;> exact Prog.Calls.call_zero rfl _
  | deal i cm count keys =>
    have only : Only (fun _ => False) (code C 4 z u (.deal i cm count keys) b) := by
      refine Prog.Calls.sample_bind fun s => (only_beside fun j => ?_).seq fun _ => trivial
      have tail (e : Capsule π) (x) : Only (fun _ => False) (if 2 ≤ 4 ∧ j ∉ C then sample (Common.unif B32) >>= fun t => pure (some (e, (⟨e.1, x, t⟩ : Parcel π Γ.ρ)))
          else tagAt C 4 z u i j cm e x >>= fun t => pure (some (e, ⟨e.1, x, t⟩))) := Prog.Calls.ite (fun _ => trivial) (only_tag.seq fun _ => trivial)
      dsimp only; split
      · exact Prog.Calls.ite (fun _ => tail ..) (only_pad.seq fun _ => tail ..)
      · exact (only_closed _).seq fun _ => Prog.Calls.ite (fun _ => tail ..) (only_pad.seq fun _ => tail ..)
    obtain ⟨x, -, hr'⟩ := mem_lawWith_seq.1 hr
    obtain ⟨e, h, -⟩ := leaves_last hr'
    simp only [h] at fine ⊢
    refine k.update fine ⟨fun a => absurd (k.fine.early (by simp [o.2.1])) a, by simp [o.2.1], by simp⟩ grow (fun n a => (only.run hr n a).imp_right False.elim)
      (by simp) (fun U cm' j a d => ?_) (fun j cm' l a => ?_) fun U _ a => by_contra fun d => a (if_neg d)
    · dsimp only at a; split at a <;> cases a
      next c => exact .inr (.inr ⟨by rw [Keys.deals_unique d c.2], one_ne_zero⟩)
    · dsimp only at a; split at a
      · next c => exact .inr ⟨Prod.ext c.1 c.2.1, one_ne_zero⟩
      · exact .inl a
  | take i cm cms parcels =>
    have only : Only (fun _ => False) (code C 4 z u (.take i cm cms parcels) b) :=
      (only_beside fun j => Prog.Calls.ite (.pure _ _) (only_tag.seq fun _ => Prog.Calls.ite only_pad.map (.pure _ _))).seq fun _ => trivial
    obtain ⟨g, h, hg⟩ := leaves_last hr
    have sent (j) : j ≠ i → linkOf C z i (parcels j).ct ≠ none → g j ≠ none → b.mail (j, cms j, i) ≠ none := by
      refine lawWith_leaves (lv_each (P := fun j x => j ≠ i → linkOf C z i (parcels j).ct ≠ none → x ≠ none → b.mail (j, cms j, i) ≠ none) fun j => ?_) _ _ hg j
      split
      · dsimp only; split
        · intro _ _ a c; simp [c] at a
        · next a => exact lv_all _ fun _ _ c => (a ⟨by omega, c⟩).elim
      · exact fun _ _ a => absurd rfl a
    simp only [h] at fine ⊢
    refine k.update fine ⟨fun a => absurd (k.fine.early (by simp [o.2.1])) a, by simp [o.2.1], fun _ => by split <;> simp⟩ grow
      (fun n a => (only.run hr n a).imp_right False.elim) (fun sid a c => by split at a <;> simp [c] at a) (fun U cm' j a d => ?_) (fun _ _ _ => .inl)
      fun U a => by split at a <;> cases a
    split at a
    · next ok =>
      dsimp only at a; split at a
      · cases a
      rcases e : (b.sec (i, cm)).origin U with _ | c
      · simp only [e, Keys.anyOf_deals d, Option.bind_some, HOrElse.hOrElse, OrElse.orElse, Option.orElse] at a
        split at a <;> cases a
        next f => exact .inr (.inl (k.mail j _ i (sent j f.2.1 f.2.2 (ok j f.2.1))))
      · exact .inl (by simpa [e] using a)
    · exact .inl a
  | greet i cm sid =>
    obtain ⟨x, hx, hr'⟩ := mem_lawWith_seq.1 hr
    obtain ⟨e, h, he⟩ := leaves_last hr'
    have only : Only (fun n => n.Hidden ∧ ∃ j, n = (b.sec (i, cm)).name sid {i, j}) (code C 4 z u (.greet i cm sid) b) := by
      refine Only.seq (Prog.Calls.each (a := 0) fun j => only_root fun h => ⟨h, j, rfl⟩) fun _ => (only_beside fun j => ?_).seq fun _ => trivial
      cases (b.sec (i, cm)).got j <;> [trivial; exact Prog.Calls.ite (fun _ => trivial) only_same]
    simp only [h] at fine ⊢
    refine k.update fine ⟨fun a => absurd (k.fine.early (by simp [o.2.1])) a, by simp [o.2.1], by simp⟩ grow (fun n a => (only.run hr n a).imp_right ?_)
      (fun sid' a _ j => ?_) (fun _ _ _ a _ => .inl a) (fun _ _ _ => .inl) (by simp)
    · rintro ⟨a, j, rfl⟩
      exact ⟨a, (i, cm), by simp [Sec.name], mem_insert_self .., by simp only [update_self]; rfl, .inl card_le_two⟩
    · cases a
      exact Filled.mono (each_fills (W := fun j T => Filled T (b.sec (i, cm)) sid {i, j}) (fun _ _ _ g f => f.mono fun y _ => g y) (fun _ _ _ => root_fills) hx j)
        fun y _ => grows _ he y
  | meet i cm same =>
    obtain ⟨sid, hs⟩ := Option.ne_none_iff_exists'.1 ((k.fine.stage i cm).2.2 (.inl o.2))
    obtain ⟨e, h, -⟩ := leaves_last hr
    have only : Only (fun n => n.Hidden ∧ ∃ j, n = (b.sec (i, cm)).name sid {i, j}) (code C 4 z u (.meet i cm same) b) := by
      refine (only_beside fun l => Prog.Calls.ite ?_ ?_).seq fun _ => trivial
      · cases b.owner _ <;> trivial
      · cases (b.sec (i, cm)).sent l
        · trivial
        · exact (only_root fun h => ⟨h, l, by rw [hs]; rfl⟩).seq fun _ => only_same.seq fun _ => trivial
    simp only [h] at fine ⊢
    refine k.update fine ⟨fun _ => ⟨rfl, rfl, rfl⟩, by simp [o.2], fun _ => by dsimp only; split <;> simp⟩ grow (fun n a => (only.run hr n a).imp_right ?_)
      (fun _ _ a => by simp [hs] at a) (fun _ _ _ a _ => .inl a) (fun _ _ _ => .inl) fun U a => by dsimp only at a; split at a <;> cases a
    rintro ⟨a, j, rfl⟩
    exact ⟨a, (i, cm), by simp [Sec.name, hs], mem_insert_self .., by simp only [update_self]; rfl, .inl card_le_two⟩

/-! ## At most two names at a group -/
theorem Keep.formed (k : Keep C b T) (n) (h : T (.root n) ≠ none) : Formed n := by
  obtain ⟨a, x, -, -, e, -⟩ := k.names n h
  refine ⟨a, fun U c => ?_⟩
  rw [e] at c ⊢
  exact if_neg fun d => c (by simp [Sec.name, d])
theorem Keep.two (k : Keep C b T) (sid G) : (Seeding.names T sid G).encard ≤ (2 : ℕ) := by
  by_cases few : #G ≤ 2
  · refine (Set.encard_le_encard (t := (fun i => (b.sec (i, (b.owner (sid, i)).getD 0)).name sid G) '' G) ?_).trans ((Set.encard_image_le ..).trans (by simpa using few))
    rintro n ⟨h, rfl, rfl⟩
    obtain ⟨-, x, c, d, e, -⟩ := k.names n h
    exact ⟨x.1, d, by dsimp only; rw [(k.fine.owner _ x.1 x.2).2 c]; exact e.symm⟩
  · refine le_trans (Set.encard_le_one_iff.2 ?_) (by norm_num)
    rintro n n' ⟨h, rfl, rfl⟩ ⟨h', a, a'⟩
    obtain ⟨-, x, c, d, e, f⟩ := k.names n h
    obtain ⟨-, x', c', d', e', -⟩ := k.names n' h'
    rw [a, a'] at e'; rw [a] at c'; rw [a'] at d'
    exact e.trans ((k.fine.name le_rfl (f.resolve_left few) c c' d d').trans e'.symm)

end Glaze.Game.Generated.Plants.Seeding
