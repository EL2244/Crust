import Moulin.Proof.Gauss.Live.Base
import MoulinUnaided.Proof.Box.Base
import MoulinUnaided.Proof.Box.WitSpec
noncomputable section
namespace MoulinUnaided.Box.Wit
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
open Shared.Gauss.Live (mem_bind mem_pure mem_map mem_lazy)
variable {G : Setup} {α β : Type} {O : Table} {s s' s'' : State G}

theorem serve_call (x : Call G) (s : State G) : (call x).serve answer s = answer x s := bind_pure (answer x s)
theorem serve_then (A : Hub G α) (f : α → Hub G β) (s : State G) : (A >>= f).run.serve answer s =
    A.run.serve answer s >>= fun r => (r.1.elim (pure none) fun a => (f a).run).serve answer r.2 := by
  show (A.run >>= fun | some a => (f a).run | none => pure none).serve answer s = _
  rw [serve_bind]
  exact bind_congr fun ⟨o, _⟩ => by cases o <;> rfl
theorem Runs.bind {A : Hub G α} {f : α → Hub G β} {a b} (h : Runs O A s (some a) s') (h' : Runs O (f a) s' b s'') :
    Runs O (A >>= f) s b s'' := by
  unfold Runs; rw [serve_then]; exact mem_bind h h'
theorem Runs.pure (a : α) (s : State G) : Runs O (Pure.pure a) s (some a) s := mem_pure O _
theorem Runs.discard {A : Hub G α} {a} (h : Runs O A s (some a) s') : Runs O (Functor.discard A) s (some ()) s' :=
  Runs.bind (f := fun _ => Pure.pure ()) h (.pure _ _)
theorem table_mem (O : Table) (z : Ora) : O z ∈ z.law.support := by cases z <;> exact PMF.mem_support_uniformOfFintype _

variable {r c : ℕ} {j : Party G} {u : Run G}
theorem tried_eq {p : X (Option (Msg × State G))} {o} (h : fixed O p = PMF.pure o) :
    fixed O (s.tried p) = PMF.pure (o.map (·.1), o.elim s (·.2)) := by rw [fixed_tried, h, PMF.pure_map]
theorem net_eq {x o} (hu : s.runs[r]? = some u) (h : fixed O (s.step r j u x) = PMF.pure o) :
    fixed O ((net r x j).run.serve answer s) = PMF.pure (o.map (·.1), o.elim s (·.2)) := by
  refine (congrArg (fixed O) (serve_call (.net r j x) s)).trans ?_
  rw [answer, State.inRun, hu]; exact tried_eq h
theorem runs_net {x m} (hu : s.runs[r]? = some u) (h : fixed O (s.step r j u x) = PMF.pure (some (m, s'))) :
    Runs O (net r x j) s (some m) s' := by unfold Runs; rw [net_eq hu h]; exact (PMF.mem_support_pure_iff ..).2 rfl

theorem runs_each : ∀ (n : ℕ) (f : Fin n → Hub G α) (v : Fin n → α) (I : ℕ → State G → Prop) (s : State G), I 0 s →
    (∀ i : Fin n, ∀ s, I i s → ∃ s', Runs O (f i) s (some (v i)) s' ∧ I (i + 1) s') →
    ∃ s', Runs O (each n f) s (some v) s' ∧ I n s'
  | 0, _, v, _, s, h, _ => ⟨s, by rw [show v = Fin.elim0 from Subsingleton.elim _ _]; exact .pure _ _, h⟩
  | n + 1, f, v, I, s, h, step => by
    obtain ⟨s₁, a, h₁⟩ := step 0 s h
    obtain ⟨s₂, b, h₂⟩ := runs_each n (fun i => f i.succ) (fun i => v i.succ) (fun i => I (i + 1)) s₁ h₁ fun i => step i.succ
    exact ⟨s₂, a.bind (b.bind (Fin.cons_self_tail v ▸ .pure _ _)), h₂⟩
def gather (P : Finset (Party G)) (m : Party G → Msg) : Party G → Msg := fun j => if j ∈ P \ G.C then m j else .quiet
def below (P : Finset (Party G)) (j : Party G) : Finset (Party G) := {i ∈ P \ G.C | i < j}
variable {P : Finset (Party G)} {f : Party G → Hub G Msg}
theorem runs_round (I : Finset (Party G) → State G → Prop) (m : Party G → Msg) (h : I ∅ s)
    (step : ∀ j ∈ P \ G.C, ∀ s, I (below P j) s → ∃ s', Runs O (f j) s (some (m j)) s' ∧ I (insert j (below P j)) s') :
    ∃ s', Runs O (round P f) s (some (gather P m)) s' ∧ I (P \ G.C) s' := by
  obtain ⟨s', a, b⟩ := runs_each (O := O) G.n (fun j => if j ∈ P \ G.C then f j else pure .quiet) (gather P m)
    (fun n s => I {i ∈ P \ G.C | i.val < n} s) s (by simpa using h) fun j s hs => by
      by_cases hj : j ∈ P \ G.C
      · obtain ⟨s', a, b⟩ := step j hj s hs
        refine ⟨s', by simpa only [gather, if_pos hj] using a, ?_⟩
        convert b using 1
        ext i
        simp only [below, mem_filter, mem_insert, Nat.lt_succ_iff_lt_or_eq, Fin.val_inj, Fin.val_fin_lt]
        exact ⟨fun e => e.2.elim (fun l => .inr ⟨e.1, l⟩) .inl, fun e => e.elim (fun l => ⟨l ▸ hj, .inr l⟩) fun l => ⟨l.1, .inl l.2⟩⟩
      · refine ⟨s, by simpa only [gather, if_neg hj] using Runs.pure _ _, ?_⟩
        convert hs using 1
        ext i
        simp only [mem_filter, Nat.lt_succ_iff_lt_or_eq, Fin.val_inj]
        exact ⟨fun e => ⟨e.1, e.2.resolve_right fun l => hj (l ▸ e.1)⟩, fun e => ⟨e.1, .inl e.2⟩⟩
  exact ⟨s', a, by simpa only [Fin.is_lt, filter_true] using b⟩
theorem sum_gather {M : Type} [AddCommMonoid M] (g : Msg → M) (h0 : g .quiet = 0) (m : Party G → Msg) :
    ∑ j, g (gather P m j) = ∑ j ∈ P \ G.C, g (m j) := by
  simp only [gather, apply_ite g, h0, sum_ite_mem, univ_inter]
theorem not_below (j : Party G) : j ∉ below P j := by simp [below]
theorem below_sub (j : Party G) : below P j ⊆ P \ G.C := filter_subset _ _

def mv (s : State G) (r : ℕ) (j : Party G) (a : PartyRun G) (T : List (Tag G)) (R R' : List (Party G × StoredShare)) : State G :=
  { s.put r j a with tags := T ++ s.tags, stored := R ++ s.stored, reports := R' ++ s.reports }
def Same (s s' : State G) : Prop := ∃ M T R R', s' = { s with place := M, tags := T, stored := R, reports := R' }
theorem Same.trans (h : Same s s') (h' : Same s' s'') : Same s s'' := by
  obtain ⟨_, _, _, _, rfl⟩ := h; obtain ⟨_, _, _, _, rfl⟩ := h'; exact ⟨_, _, _, _, rfl⟩
theorem Same.runs (h : Same s s') : s'.runs = s.runs := by obtain ⟨_, _, _, _, rfl⟩ := h; rfl
theorem Same.held (h : Same s s') : s'.held = s.held := by obtain ⟨_, _, _, _, rfl⟩ := h; rfl
structure Next (s s' : State G) (r : ℕ) (D : Finset (Party G)) (A : Party G → PartyRun G) (T : Party G → List (Tag G))
    (R R' : Party G → List (Party G × StoredShare)) : Prop where
  same : Same s s'
  member : ∀ j, s'.place r j = if j ∈ D then A j else s.place r j
  tags : ∀ x, x ∈ s'.tags ↔ x ∈ s.tags ∨ ∃ j ∈ D, x ∈ T j
  recs : ∀ x, x ∈ s'.stored ↔ x ∈ s.stored ∨ ∃ j ∈ D, x ∈ R j
  reports : ∀ x, x ∈ s'.reports ↔ x ∈ s.reports ∨ ∃ j ∈ D, x ∈ R' j
variable {D : Finset (Party G)} {A : Party G → PartyRun G} {T : Party G → List (Tag G)} {R R' : Party G → List (Party G × StoredShare)}
theorem Next.step (h : Next s s' r D A T R R') (j : Party G) :
    Next s (mv s' r j (A j) (T j) (R j) (R' j)) r (insert j D) A T R R' := by
  have grow {γ : Type} {l l' : List γ} {t : Party G → List γ} (e : ∀ x, x ∈ l' ↔ x ∈ l ∨ ∃ j ∈ D, x ∈ t j) (x : γ) :
      x ∈ t j ++ l' ↔ x ∈ l ∨ ∃ i ∈ insert j D, x ∈ t i := by
    rw [List.mem_append, e, exists_mem_insert]; tauto
  refine ⟨h.same.trans ⟨_, _, _, _, rfl⟩, fun i => ?_, grow h.tags, grow h.recs, grow h.reports⟩
  show update s'.place r (update (s'.place r) j (A j)) r i = _
  rw [update_self]
  by_cases e : i = j
  · rw [e, update_self, if_pos (mem_insert_self _ _)]
  · rw [update_of_ne e, h.member]; simp only [mem_insert, e, false_or]
structure Fresh (s s' : State G) (r : ℕ) (D : Finset (Party G)) (j : Party G) : Prop where
  same : Same s s'
  self : s'.place r j = s.place r j
  others : ∀ i ∉ D, s'.place r i = s.place r i
  tags : ∀ x ∈ s.tags, x ∈ s'.tags
theorem round_next (m : Party G → Msg) (step : ∀ j ∈ P \ G.C, ∀ s', Fresh s s' r (P \ G.C) j →
      Runs O (f j) s' (some (m j)) (mv s' r j (A j) (T j) (R j) (R' j))) :
    ∃ s', Runs O (round P f) s (some (gather P m)) s' ∧ Next s s' r (P \ G.C) A T R R' :=
  runs_round (fun D s' => Next s s' r D A T R R') m ⟨⟨_, _, _, _, rfl⟩, by simp, by simp, by simp, by simp⟩
    fun j hj s' h => ⟨_, step j hj s' ⟨h.same, (h.member j).trans (if_neg (not_below j)),
      fun i hi => (h.member i).trans (if_neg fun e => hi (below_sub j e)), fun x hx => (h.tags x).2 (.inl hx)⟩, h.step j⟩
theorem Next.at (h : Next s s' r D A T R R') (hj : j ∈ D) : s'.place r j = A j := (h.member j).trans (if_pos hj)
theorem Next.off (h : Next s s' r D A T R R') (hj : j ∉ D) : s'.place r j = s.place r j := (h.member j).trans (if_neg hj)
theorem Next.tagged {L x} (h : Next s s' r (P \ G.C) A T R R') (e : ∀ j ∈ P \ G.C, (j, r, L, x j) ∈ T j) :
    s'.Tagged P r L x := fun i hi => (h.tags _).2 (.inr ⟨i, hi, e i hi⟩)
theorem Fresh.tagged {L x Q r'} (h : Fresh s s' r D j) (e : s.Tagged Q r' L x) : s'.Tagged Q r' L x :=
  fun i hi => h.tags _ (e i hi)
end MoulinUnaided.Box.Wit
