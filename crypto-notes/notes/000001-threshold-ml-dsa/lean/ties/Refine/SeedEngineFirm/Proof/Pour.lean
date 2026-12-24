import Refine.SeedEngineFirm.Statement.Filling
import Refine.SeedEngineFirm.Proof.Party.Hand
/-! # Filling an audit -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open seed_engine.program.audit (Taken)
open Refine.SeedEngine.Batch.Build (vec)

/-- The code and the memory go through the pairs alike. -/
theorem poured_cells {n : ℕ} {R : ℕ → store.Data → Vec → Prop} {src : List store.Data} {y : ℕ → Vec} {g g' : Prop} (e : g ↔ g')
    (none : ∀ i, R i .None .none) (pairs : List (Usize × Usize)) (all : ∀ a ∈ pairs, R a.2.val (src.getD a.1.val .None) (y a.1.val))
    {l : List store.Data} {m : ℕ → Vec} (h : l.length = n ∧ ∀ i (h : i < l.length), R i l[i] (m i)) :
    let l' := poured g (pairs.map fun x => (x.1.val, x.2.val)) src l
    l'.length = n ∧ ∀ i (h : i < l'.length), R i l'[i] (pouredOn g' pairs y m i) := by
  induction pairs generalizing l m with
  | nil => exact h
  | cons a t ih =>
    refine ih (fun c hc => all c (by simp [hc])) (isVec_set h ?_)
    by_cases c : g
    · rw [if_pos c, if_pos (e.1 c)]; exact all a (by simp)
    · rw [if_neg c, if_neg (e.not.1 c)]; exact none _
theorem poured_each {g : Prop} {pairs : List (Usize × Usize)} {y : ℕ → Vec} {p : ℕ → Vec → Prop} (none : ∀ i, p i .none)
    (all : ∀ a ∈ pairs, p a.2.val (y a.1.val)) (s : ℕ → Vec) (h : ∀ i, p i (s i)) : ∀ i, p i (pouredOn g pairs y s i) := by
  induction pairs generalizing s with
  | nil => exact h
  | cons a t ih =>
    refine ih (fun c hc => all c (by simp [hc])) _ fun i => ?_
    dsimp only
    by_cases e : i = a.2.val
    · subst e; rw [update_self]; split; exacts [all a (by simp), none _]
    · rw [update_of_ne e]; exact h i

theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h
theorem vec_whole {α : Type} {l : List α} (h : l.length ≤ Usize.max) : (vec l).val = l := by rw [Build.vec, dif_pos h, alloc.vec.Vec.from_val]
theorem pour_stands {P Q s u m y} {t : Taken} (S : Stands P s m) (U : Stands Q u y) (A : Alike Q P t) :
    let wires := t.wires.val.map fun x => (x.1.val, x.2.val); let shown := t.publics.val.map fun x => (x.1.val, x.2.val)
    let good : Prop := (∀ a ∈ wires, u.points.val.getD a.1 .None ≠ .None) ∧ ∀ a ∈ shown, u.publics.val.getD a.1 .None ≠ .None
    (good ↔ AllThere t y) ∧ Stands P { s with points := vec (poured good wires u.points.val s.points.val)
                                              publics := vec (poured good shown u.publics.val s.publics.val) } (pourInto t y m) := by
  intro wires shown' good
  have w (a) (h : a ∈ t.wires.val) : IsVec (deg Q) (deg Q) (node Q a.1.val).ring (node Q a.1.val).count.val (u.points.val.getD a.1.val .None)
      (y.points a.1.val) := by
    have lt := U.points.1 ▸ (A.wires a h).1
    simpa [lt] using U.points.2 _ lt
  have p (a) (h : a ∈ t.publics.val) : IsPublic (deg Q) (shown Q a.1.val) (u.publics.val.getD a.1.val .None) (y.publics a.1.val) := by
    have lt := U.publics.1 ▸ (A.publics a h).1
    simpa [lt] using U.publics.2 _ lt
  have e : good ↔ AllThere t y := by
    simp only [good, wires, shown', List.forall_mem_map, AllThere]
    exact and_congr (forall₂_congr fun a h => (w a h).there) (forall₂_congr fun a h => (p a h).there)
  have a2 := poured_cells (R := fun w => IsVec (deg P) (deg P) (node P w).ring (node P w).count.val) e (fun _ => isVec_none.2 rfl) t.wires.val
    (fun c hc => by obtain ⟨-, ⟨-, w2, w3⟩, -⟩ := A.wires c hc; rw [w2, w3, A.degree]; exact w c hc) S.points
  have b2 := poured_cells (R := fun p => IsPublic (deg P) (shown P p)) e (fun _ => isPublic_none.2 rfl) t.publics.val
    (fun c hc => (A.publics c hc).2.2 _ _ (p c hc)) S.publics
  refine ⟨e, by rw [vec_whole (a2.1 ▸ P.nodes.property)]; exact a2, S.values, by rw [vec_whole (b2.1 ▸ P.publics.property)]; exact b2,
    S.handed, S.stars, ?_⟩
  exact poured_each (p := fun w v => w < P.nodes.val.length → ∀ h l, v = .two h l → h = heldBits P w) (fun _ _ => nofun)
    (fun c hc _ => by rw [(A.wires c hc).2.2]; exact U.held _ (A.wires c hc).1) _ S.held

theorem closedRun_iff {u : run.Run} {y : Member} (U : Acts u y) : ClosedRun u ↔ y.plan.run ∧ ¬ IsAudit y.plan ∧ y.now = .Closed := by
  obtain ⟨⟨s, e, S⟩, -⟩ := U.firm
  simp only [ClosedRun, e, Option.mem_def, Option.some.injEq, exists_eq_left', Member.now, U.view.2.1, U.fixed.1, S.fixed.2.1]
  split <;> simp [*]
theorem pours (H : Audits) : Pours := by
  intro W X A i t e
  have fill {P Q s u m y r s'} (S : Stands P s m) (U : Stands Q u y) (K : Alike Q P t) (l : P.nodes.val.length = A.plan.nodes.val.length)
      (l' : A.plan.publics.val.length ≤ P.publics.val.length) (F : Filled A i.val s u r s') :
      r = (if AllThere t y then .Ok () else .Err .Order) ∧ Stands P s' (pourInto t y m) := by
    simp only [Filled, e, S.points.1, S.publics.1, l, l', Option.filter_some, and_self, decide_true, if_true] at F
    obtain ⟨h1, h2⟩ := pour_stands S U K
    exact ⟨by rw [F.1]; by_cases c : AllThere t y; exacts [by rw [if_pos c, if_pos (h1.2 c)], by rw [if_neg c, if_neg (h1.not.2 c)]], F.2 ▸ h2⟩
  refine ⟨fun r x u y K R U p F Al => spec_mono ((H W X A).2.2.1 i r u F) ?_,
    fun M g u h R U p c F K => spec_mono ((H W X A).2.2.2 i M u F) ?_⟩
  · rintro ⟨o, r'⟩ q
    have stop {r : run.Run} {x : Member} (R : Acts r x) (e : run.Run.stop r = .ok r') : Acts r' x.stop := by
      obtain ⟨_, e', A⟩ := spec_imp_exists (stop_spec R.remains)
      obtain rfl := ok_inj (e'.symm.trans e)
      exact A
    have same : ((r.stage = .Ready ∨ r.stage = .Prepared) ∧ r.done.val = 0 ∧ IsAudit r.plan ∧ r.me = u.me ∧ r.setup = u.setup ∧ ClosedRun u) ↔
        (x.Until 0 ∧ IsAudit x.plan ∧ x.me = y.me) ∧ y.plan.run ∧ ¬ IsAudit y.plan ∧ y.setup = x.setup ∧ y.now = .Closed := by
      have su : r.setup = u.setup ↔ y.setup = x.setup := by
        rw [← R.fixed.2.2.1, ← U.fixed.2.2.1]; exact ⟨fun e => by rw [e], fun e => Std.Array.ext _ _ (bytes_injective e.symm)⟩
      rw [R.view.2.1, R.view.2.2.1, R.fixed.1, ← R.fixed.2.1, ← U.fixed.2.1, closedRun_iff U, su]
      simp only [Party.Until, and_assoc, nums, Nat.le_zero]
      tauto
    simp only [uncurry'] at q ⊢
    unfold Member.pourFrom Member.pour
    by_cases c : (x.Until 0 ∧ IsAudit x.plan ∧ x.me = y.me) ∧ y.plan.run ∧ ¬ IsAudit y.plan ∧ y.setup = x.setup ∧ y.now = .Closed
    · rw [if_pos (same.2 c)] at q
      rw [if_pos c.2, if_pos c.1]
      obtain ⟨s, f, q⟩ := q
      obtain ⟨rfl, S⟩ := fill R.store U.store Al (by rw [p]) (by rw [p]) f
      by_cases d : AllThere t y.mem <;> simp only [d, if_true, if_false, reduceCtorEq, Member.ends] at q ⊢
      exacts [⟨trivial, q ▸ R.put S⟩, ⟨rfl, stop (R.put S) q⟩]
    · rw [if_neg (same.not.2 c)] at q
      rw [← ite_and, if_neg fun z => c ⟨z.2, z.1⟩, q.1]
      exact ⟨rfl, stop R q.2⟩
  · rintro ⟨o, _⟩ q
    have k : M.shadow = u.shadow ↔ g.shadow = h.shadow := by rw [R.plan.2, U.plan.2]
    simp only [uncurry'] at q ⊢
    by_cases d : g.shadow = h.shadow
    swap
    · rw [if_neg (k.not.2 d)] at q
      rw [if_neg d, if_neg fun z => d z.1, q.2]
      exact ⟨q.1, R⟩
    rw [if_pos (k.2 d)] at q
    obtain ⟨s, rfl, f⟩ := q
    rw [if_pos d, if_congr (and_iff_right d) rfl rfl]
    have := A.plan.nodes.property; have := cap_eq; have um := umax W
    have l : g.bent.nodes.val.length = A.plan.nodes.val.length ∧ A.plan.publics.val.length ≤ g.bent.publics.val.length := by
      unfold Glass.bent bent
      split
      · simp [p, vec_whole (l := A.plan.nodes.val.map _) (by simpa)]
      · simp [p, vec_whole (l := A.plan.nodes.val.map _) (by simpa), vec_whole (l := A.plan.publics.val ++ A.plan.publics.val.map _) (by simp; omega)]
    obtain ⟨h1, S⟩ := fill R.store U.store K l.1 l.2 f
    exact ⟨h1, R.plan, R.kept, S⟩

end Refine.SeedEngineFirm.Proof
