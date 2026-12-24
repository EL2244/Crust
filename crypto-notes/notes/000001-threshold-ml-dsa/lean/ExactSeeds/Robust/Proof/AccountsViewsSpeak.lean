import ExactSeeds.Robust.Proof.AccountsViewsDefs
/-! Closing a task, sending a round and taking a reply keep the invariant. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Acc
open Classical Finset Function Common Engine Setup
open RobustTools (Quad Claim Checks Accounting Veiling Affine Lies veil)
open Shares (Rg Place Wire)
open RobustTools (Committing)
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_mono leaves_map)

section Tools
variable {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {P P' : α → Prop}
theorem leaves_via {p : Prog Q R α} (h : Leaves P p) (g : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_then fun r => ih r (h r)
theorem leaves_both {p : Prog Q R α} (h : Leaves P p) (h' : Leaves P' p) : Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun b => ih b (h b) (h' b)
theorem leaves_when {c : Prop} [Decidable c] {p p' : Prog Q R α} (h : c → Leaves P p) (h' : ¬ c → Leaves P p') :
    Leaves P (if c then p else p') := by
  split
  exacts [h ‹_›, h' ‹_›]
end Tools

variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st : X.St} {tl : X.G.tallies.State} {i : X.G.H} {n : ℕ} {u v : X.G.Sight}
  {Q : Type} {R : Q → Type} {oracle : (z : X.G.Hash) → Prog Q R z.Ans} {V : Held X.ρ}
variable (μ m V) in
/-- The invariant holds, and streams, batches, values and the record of accounts are as before. -/
def Done {α : Type} (r : α × X.Mem × X.St × X.G.tallies.State) : Prop :=
  Good μ r.2.1 r.2.2.1 r.2.2.2 ∧ Level m r.2.1 ∧ r.2.2.1.values = V ∧ r.2.1.proved = m.proved ∧ r.2.1.signed = m.signed
theorem Good.ruled (k : Good μ m st tl) (e : st.values = V) {y} (q : Mild y) :
    Leaves (fun r => Good μ m r.2.1 r.2.2 ∧ r.2.1.values = V ∧ r.2.2 = tl) ((holders μ oracle).rules y (st, tl)) :=
  leaves_map (k.book.rules q) fun _ c => ⟨k.values c.1 c.2, c.2.trans e, rfl⟩
theorem Good.closes (k : Good μ m st tl) (e : st.values = V) (i au n) :
    Leaves (Done μ m V) (Engine.closes (holders μ oracle) m i au n (st, tl)) := by
  refine leaves_map (P := fun y => Good μ m y.1 y.2 ∧ y.1.values = V) ?_ fun _ c => ⟨c.1.shut _ _ _, level_refl, c.2, rfl, rfl⟩
  cases au
  · exact leaves_map (k.ruled e (y := .closeRun i n) trivial) fun _ c => ⟨c.1, c.2.1⟩
  · exact ⟨k, e⟩
theorem check_of_reveals (q : v.Reveals X.t) : v.check X.t = none := by
  obtain ⟨_, _, _, e⟩ := q
  simp only [Sight.check, e]
theorem commits (st : X.St) (tl : X.G.tallies.State) (x : X.G.Test) : Leaves (fun r => r.2.1 = st ∧ Lasts tl r.2.2 ∧
    (r.1 ≠ none → ∃ s, r.2.2.seat v.g i = some s ∧ s.m = v.entry X.A x i (held μ m st i))) ((holders μ oracle).commits m i v x (st, tl)) := by
  refine leaves_when (fun c => leaves_map (P := fun r => Lasts tl r.2 ∧ ∃ s, r.2.seat v.g i = some s ∧ s.m = v.entry X.A x i (held μ m st i))
    (leaves_via ?_ _) fun _ d => ⟨rfl, d.1, fun _ => d.2⟩) fun _ => ⟨rfl, .refl, fun c => (c rfl).elim⟩
  exact fun _ _ => ⟨lasts_put fun s hs => (nomatch c.2.1.symm.trans hs), _, seat_put .., rfl⟩
theorem passes (st : X.St) (tl : X.G.tallies.State) (g E) :
    Leaves (fun r => r.2.1 = st ∧ Lasts tl r.2.2) ((holders μ oracle).passes i g E (st, tl)) := by
  refine leaves_map (P := fun r => Lasts tl r.2) (leaves_via ?_ _) fun _ d => ⟨rfl, d⟩
  unfold Committing.State.test
  split
  · rename_i x e
    split
    · exact leaves_when (fun _ => leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ =>
        lasts_put fun s hs => by rw [e] at hs; cases hs; rfl) fun _ => Lasts.refl
    · exact Lasts.refl
  · exact Lasts.refl
theorem Good.speaks (k : Good μ m st tl) (e : st.values = V) (p : Pend μ m st tl i n v) (last root) :
    Leaves (Done μ m V) (Engine.speaks X.pk (holders μ oracle) m i n v last root (st, tl)) := by
  refine leaves_when (c := v.Reveals X.t) (fun q => ?_) fun q => ?_
  · obtain ⟨L, E⟩ := lasts_reveal (tl := tl) (j := i) v.prev root
    refine leaves_bind (P := fun r => r.2.1 = st ∧ Lasts tl r.2.2 ∧ ∀ z, r.1 = some z → ∃ s, tl.seat v.prev i = some s ∧ z.1 = s.m)
      ⟨rfl, L, E⟩ ?_
    rintro ⟨_ | z, st, tl'⟩ ⟨rfl, L, E⟩
    · exact (k.tally L).closes e _ _ _
    refine ⟨(k.tally L).note (p.tally L) (fun u hu => ?_) fun w' hw' => ?_, level_refl, e, rfl, rfl⟩
    · split at hu
      · rename_i c
        cases hu
        exact ⟨rfl, c.1, fun x hx => by rw [check_of_reveals q] at hx; cases hx⟩
      · cases hu
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hw'
      have c := (k.trail i w hw).2.2.2.2
      split
      · rename_i d
        refine ⟨⟨c.1, fun y hy x hx => ?_⟩, w, hw, rfl, rfl⟩
        obtain ⟨g, s⟩ := (p.line w hw d.1 d.2.1).2 d.2.2
        obtain ⟨s₁, a, b⟩ := s x hx
        obtain ⟨s₂, a', b'⟩ := E z rfl
        rw [g, a'] at a
        cases hy; cases a
        exact b'.trans b
      · exact ⟨c, w, hw, rfl, rfl⟩
  · refine leaves_bind (P := fun r => r.2.1 = st ∧ Lasts tl r.2.2 ∧ ((v.check X.t ≠ none → r.1 ≠ none) → Seats r.2.2 i (held μ m st i) v)) ?_ ?_
    · rcases c : v.check X.t with _ | x
      · exact ⟨rfl, .refl, fun _ x hx => by rw [c] at hx; cases hx⟩
      · refine leaves_mono (commits st tl x) fun r d => ⟨d.1, d.2.1, fun o x' hx => ?_⟩
        rw [c] at hx; cases hx
        exact d.2.2 (o nofun)
    rintro ⟨y, st, tl'⟩ ⟨rfl, L, E⟩
    refine ⟨(k.tally L).note (p.tally L) (fun u hu => ?_) fun w hw => ⟨(k.trail i w hw).2.2.2.2, w, hw, rfl, rfl⟩, level_refl, e, rfl, rfl⟩
    split at hu
    · rename_i c
      cases hu
      exact ⟨rfl, c.1, E c.2⟩
    · cases hu
theorem Good.replies (k : Good μ m st tl) (e : st.values = V) (l : List Reply) (a) :
    Leaves (fun r => Good μ m r.2.1 r.2.2 ∧ r.2.1.values = V ∧ r.2.2 = tl)
      (l.foldlM (fun s z => (holders μ oracle).rules (.reply i n z) s.2) (a, st, tl)) := by
  induction l generalizing a st with
  | nil => exact ⟨k, e, rfl⟩
  | cons z l ih =>
    rw [List.foldlM_cons]
    refine leaves_bind (k.ruled e (y := .reply i n z) trivial) ?_
    rintro ⟨a, st', tl'⟩ ⟨k', e', e''⟩
    obtain rfl : tl = tl' := e''.symm
    exact ih (st := st') k' e' a
theorem keep_keep (e : X.G.Msg) : u.keep X.t (u.keep X.t e) = u.keep X.t e := by
  funext a x
  simp only [Sight.keep]
  split <;> rfl
/-- The view after a reply is one on which the party may send. -/
theorem Good.pend (k : Good μ m st tl) {au} (q : (m.tasks au i)[n]? = some (some u)) {e y} (t : X.Takes u e y) :
    Pend μ m st tl i n (X.next u e y) := by
  obtain ⟨a, b, c, d, rfl, -, s, l⟩ := k.tasks au i n u q
  refine ⟨a, b, Sched.grown_next c t, d, (List.getElem?_eq_some_iff.1 q).1, fun z hz e₁ e₂ => ?_⟩
  obtain ⟨l₁, l₂⟩ := l z hz e₁ e₂
  refine ⟨Nat.lt_succ_of_le l₁, fun o => ?_⟩
  rw [l₂ (Nat.succ_injective o)]
  exact ⟨rfl, s⟩
/-- A party notes the attempts that a reply refuses. -/
theorem Good.refuses (k : Good μ m st tl) (i) (b : m.known ≠ none) (c : X.Grown u) {r e y} (q : u.key = .inl r) (t : X.Takes u e y)
    (p : Pinned m (X.next u e y)) : Good μ { m with ended := update m.ended i ((((List.range r.attempts.length).filter fun a =>
      u.Ends X.t ∧ r.Refuses ((X.next u e y).hints X.t) u.view (u.said X.t e) a).map
        fun a => (⟨r, u.view ++ [u.said X.t e], a⟩, (X.next u e y).g, (X.next u e y).seen a)) ++ m.ended i) } st tl := by
  obtain ⟨u₀, f, path⟩ := c
  have o := Sched.first_run f ((Sched.after_au path).symm.trans (Sched.run_au q))
  refine k.withEnded i fun w hw => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
  obtain ⟨h₁, h₂⟩ := List.mem_filter.1 ha
  have h₁ := List.mem_range.1 h₁
  have h₂ := of_decide_eq_true h₂
  have p := p a (by rw [Sched.run_count (Sched.next_key.trans q)]; exact h₁)
  have g : gates (X.next u e y) a = r.gates := by rw [gates, Sched.next_key, q]; rfl
  refine ⟨b, ⟨fun c w o => p.1 c w ?_, p.2⟩, u₀, u, e, y, o, path, t, r, a, q, h₁, h₂.1, h₂.2, rfl⟩
  rw [Setup.Reads, g]
  exact o
theorem Good.takes (k : Good μ m st tl) (e : st.values = V) {au} (q : (m.tasks au i)[n]? = some (some u)) (y root) :
    Leaves (Done μ m V) (Engine.takes oracle (fun y => pure (X.H y)) X.pk (holders μ oracle) m i n u y root (st, tl)) := by
  refine leaves_then fun g => leaves_when (fun _ => k.closes e _ _ _) fun s => ?_
  obtain ⟨-, b, c, d, -, go, -⟩ := k.tasks au i n u q
  have t : X.Takes u (u.keep X.t y) g := ⟨go, keep_keep y, s⟩
  have p := k.pend q t
  obtain ⟨task, view, sub, round, g₀, prev, last, seen⟩ := u
  cases task with
  | audit l => exact leaves_when (fun _ => k.closes e _ _ _) fun _ => k.speaks e p _ _
  | run r l =>
    simp only [challenges_eq X.pk (fun _ => rfl), pure_bind]
    refine leaves_when (fun _ => k.closes e _ _ _) fun _ => leaves_bind (k.replies e _ _) ?_
    rintro ⟨z, st', _⟩ ⟨k', e', rfl⟩
    have p' := p.values (e'.trans e.symm)
    have k'' := k'.refuses i b c rfl t p.pinned
    exact leaves_when (fun _ => ⟨k''.shut _ _ _, level_refl, e', rfl, rfl⟩) fun _ =>
      leaves_mono (k''.speaks e' ⟨p'.honest, p'.known, p'.grown, p'.pinned, p'.count, p'.line⟩ _ _) fun _ h => h
end ExactSeeds.Robust.Proof.Acc
