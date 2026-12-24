import Refine.SeedEngine.Proof.After.Base
import Refine.SeedEngine.Proof.After.Serves
/-! # A run after the message: the list of claims, and loops that follow a fold which may halt -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.After
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof

theorem halts_take {σ α : Type} {f : σ → α → Halts σ} {l : List α} {y a : σ} (e : l.foldlM f y = .ok a) {i : ℕ} (hi : i < l.length) {z : σ}
    (hz : (l.take i).foldlM f y = .ok z) : ∃ z', f z l[i] = .ok z' ∧ (l.take (i + 1)).foldlM f y = .ok z' := by
  rw [← List.take_append_drop i l, List.foldlM_append, hz, List.drop_eq_getElem_cons hi] at e
  obtain ⟨_, c, e⟩ := halts_bind.1 e
  cases c
  rw [List.foldlM_cons] at e
  obtain ⟨z', hz', -⟩ := halts_bind.1 e
  refine ⟨z', hz', ?_⟩
  rw [List.take_succ_eq_append_getElem hi, List.foldlM_append, hz]
  exact halts_bind.2 ⟨_, rfl, by rw [List.foldlM_cons]; exact halts_bind.2 ⟨_, hz', rfl⟩⟩

/-- A loop that runs g on each number follows a fold over a list. -/
theorem run_loop {σ α : Type} (body : Span × run.Run → Result (ControlFlow (Span × run.Run) run.Run)) (g : run.Run → Usize → Result run.Run)
    (hb : ∀ it r, body (it, r) = do
      let (o, it') ← core.iter.range.IteratorRange.next core.iter.range.StepUsize it
      match o with
      | none => ok (.done r)
      | some i => do
        let u ← g r i
        ok (.cont (it', u))) (l : List α) (f : σ → α → Halts σ) (Rel : run.Run → σ → Prop) (n : Usize) (hn : n.val = l.length)
    (step : ∀ r y (i : Usize) (h : i.val < l.length) y', Rel r y → f y l[i.val] = .ok y' → g r i ⦃ r' => Rel r' y' ⦄)
    {r y y'} (R : Rel r y) (e : l.foldlM f y = .ok y') : loop body (⟨0#usize, n⟩, r) ⦃ r' => Rel r' y' ⦄ := by
  refine index_loop _ (fun i u => ∃ z, (l.take i).foldlM f y = .ok z ∧ Rel u z) _ _ _ _ (by simp) ⟨y, rfl, R⟩ ?_ ?_
  · rintro i it it' u hi e' ⟨z, I0, I1⟩
    obtain ⟨z', h1, h2⟩ := halts_take e (hn ▸ hi) I0
    simp only [hb, e', bind_tc_ok]
    exact spec_bind (step u z i _ z' I1 h1) fun u' hu => (spec_ok _).2 ⟨_, rfl, z', h2, hu⟩
  · rintro it it' u e' ⟨z, I0, I1⟩
    simp only [hb, e', bind_tc_ok]
    rw [hn, List.take_length, e] at I0
    cases I0
    exact (spec_ok _).2 ⟨_, rfl, I1⟩

theorem forall₂_at {α β : Type} {R : α → β → Prop} : ∀ {a : List β} {l : List α} {c : β} {b : List β}, List.Forall₂ R l (a ++ c :: b) →
    ∃ h : a.length < l.length, R l[a.length] c ∧ ∀ u c', R u c' → List.Forall₂ R (l.set a.length u) (a ++ c' :: b)
  | [], _, _, _, .cons h t => ⟨by simp, h, fun _ _ h' => .cons h' t⟩
  | _ :: _, _, _, _, .cons h t =>
    let ⟨p, q, s⟩ := forall₂_at t
    ⟨Nat.succ_lt_succ p, q, fun u c' h' => .cons h (s u c' h')⟩

theorem forall₂_filter {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool} (h : ∀ a b, R a b → p a = q b) {l : List α} {m : List β}
    (H : List.Forall₂ R l m) : List.Forall₂ R (l.filter p) (m.filter q) := by
  induction H with
  | nil => exact .nil
  | cons r _ ih =>
    rw [List.filter_cons, List.filter_cons, h _ _ r]
    split
    · exact .cons r ih
    · exact ih

/-- The item of the code holds the claim. -/
def Item (P : Plan) (u : run.after.Active) (v : Pending) : Prop := u.check.val = v.check ∧ u.ring.val = v.ring ∧
  v.check < P.checks.val.length ∧ v.ring < (checkOf P v.check).folds.val.length ∧ Check.Claims P (v.folds P) v.level u.claim v.claim
def Earlier (n u : run.after.Active) : Prop := u.check.val < n.check.val ∨ (u.check.val = n.check.val ∧ u.ring.val < n.ring.val)

theorem precedes_spec (n u : run.after.Active) : run.after.Active.precedes u n.check n.ring ⦃ b => (b = true ↔ Earlier n u) ⦄ := by
  unfold run.after.Active.precedes Earlier
  split
  · rename_i c; simpa using .inl c
  · rename_i c
    have c : ¬ u.check.val < n.check.val := c
    split
    · rename_i d; simp [d]
    · rename_i d
      have d : ¬ u.check.val = n.check.val := fun e => d (UScalar.eq_of_val_eq e)
      simp [c, d]

theorem enter_raw (v : alloc.vec.Vec run.after.Active) (n : run.after.Active) (hl : v.val.length < Usize.max)
    (hs : v.val.Pairwise fun u w => Earlier n w → Earlier n u) :
    run.after.enter v n ⦃ v' => v'.val = v.val.filter (Earlier n ·) ++ n :: v.val.filter (¬ Earlier n ·) ⦄ := by
  have fin (A B : List run.after.Active) (e : v.val = A ++ B) (hA : ∀ u ∈ A, Earlier n u) (hB : ∀ u ∈ B, ¬ Earlier n u) :
      A ++ n :: B = v.val.filter (Earlier n ·) ++ n :: v.val.filter (¬ Earlier n ·) := by
    rw [e, List.filter_append, List.filter_append, List.filter_eq_self.2 (by simpa using hA), List.filter_eq_nil_iff.2 (by simpa using hB),
      List.filter_eq_nil_iff.2 (by simpa using hA), List.filter_eq_self.2 (by simpa using hB)]
    simp
  unfold run.after.enter run.after.enter_loop
  step as ⟨v1, h1⟩
  refine loop.spec_decr_nat (fun y => y.2.val) (fun y => ∃ A B, v.val = A ++ B ∧ y.1.val = A ++ n :: B ∧ A.length = y.2.val ∧
    ∀ u ∈ B, ¬ Earlier n u) _ _ _ ?_ ⟨v.val, [], by simp, h1, by simp, by simp⟩
  rintro ⟨w, a⟩ ⟨A, B, e1, e2, e3, e4⟩
  dsimp only at e2 e3
  unfold run.after.enter_loop.body
  dsimp only
  rcases List.eq_nil_or_concat A with rfl | ⟨A, z, rfl⟩
  · rw [if_neg (by simp at e3; simp [← e3])]
    exact (spec_ok _).2 (e2.trans (fin _ _ e1 (by simp) e4))
  simp only [List.concat_eq_append, List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at e1 e2 e3
  rw [if_pos (by simp; omega)]
  have len : w.val.length = A.length + 2 + B.length := by rw [e2]; simp; omega
  step as ⟨i, hi⟩
  have hi : i.val = A.length := by omega
  step as ⟨u, hu⟩
  have hu : u = z := by simp [hu, e2, hi]
  subst hu
  step with precedes_spec n u as ⟨b, hb⟩
  split
  · rename_i c
    refine (spec_ok _).2 (e2.trans ?_)
    have := fin (A ++ [u]) B (by simpa using e1) (fun y hy => ?_) e4
    · simpa using this
    · rcases List.mem_append.1 hy with d | d
      · rw [e1] at hs
        exact (List.pairwise_append.1 hs).2.2 y d u (by simp) (hb.1 c)
      · rw [List.mem_singleton.1 d]; exact hb.1 c
  · rename_i c
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, core.slice.Slice.swap, bind_assoc_eq]
    have sl : w.slice.val = w.val := rfl
    step as ⟨j, hj⟩
    have hj : j.val = A.length := by omega
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    step as ⟨s1, hs1⟩
    step as ⟨s2, hs2⟩
    step as ⟨k, hk⟩
    refine ⟨⟨A, u :: B, e1, ?_, by omega, List.forall_mem_cons.2 ⟨fun d => c (hb.2 d), e4⟩⟩, by omega⟩
    show s2.val = _
    simp [hs2, hs1, hp, hq, sl, e2, hj, ← e3]

/-- A new claim takes its place in the order. -/
theorem enter_spec {P : Plan} {v : alloc.vec.Vec run.after.Active} {l : List Pending} (h : Pends P v.val l) (hl : v.val.length < Usize.max)
    {n : run.after.Active} {a : Pending} (ha : Item P n a) :
    run.after.enter v n ⦃ v' => Pends P v'.val (l.filter (·.Before a) ++ a :: l.filter (¬ ·.Before a)) ⦄ := by
  have H : List.Forall₂ (Item P) v.val l := h.2
  have iff (u w) (c : Item P u w) : Earlier n u ↔ w.Before a := by rw [Earlier, Pending.Before, c.1, c.2.1, ha.1, ha.2.1]
  have hs : v.val.Pairwise fun u w => Earlier n w → Earlier n u := by
    have s := h.1
    clear h hl
    generalize v.val = m at H
    induction H with
    | nil => exact .nil
    | @cons u w m l r t ih =>
      rw [List.pairwise_cons] at s ⊢
      refine ⟨fun y hy => ?_, ih s.2⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      have hi' : i < l.length := t.length_eq ▸ hi
      have := s.1 _ (List.getElem_mem hi')
      rw [iff _ _ r, iff m[i] l[i] (t.get hi hi')]
      simp only [Pending.Before] at this ⊢
      omega
  refine spec_mono (enter_raw v n hl hs) fun v' e => ⟨?_, ?_⟩
  · refine List.pairwise_append.2 ⟨h.1.filter _, List.pairwise_cons.2 ⟨fun w hw => by simpa using (List.mem_filter.1 hw).2, h.1.filter _⟩,
      fun u hu w hw => ?_⟩
    have hu : u.Before a := by simpa using (List.mem_filter.1 hu).2
    rcases List.mem_cons.1 hw with rfl | hw
    · simp only [Pending.Before] at hu ⊢; omega
    · have hw : ¬ w.Before a := by simpa using (List.mem_filter.1 hw).2
      simp only [Pending.Before] at hu hw ⊢; omega
  · rw [e]
    exact List.rel_append (forall₂_filter (fun u w c => by simp [iff u w c]) H) (.cons ha (forall₂_filter (fun u w c => by simp [iff u w c]) H))

end Refine.SeedEngine.Batch.Proof.After
