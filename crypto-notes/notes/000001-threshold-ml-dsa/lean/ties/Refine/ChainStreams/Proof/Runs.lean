import Refine.ChainStreams.Proof.All
import Refine.ChainStreams.Proof.Marks
/-! # Runs of the code are runs of the specification -/
namespace Refine.ChainStreams
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_prepared Spec
open alloc.collections.btree.map
variable {B : ℕ}

variable {P : Type} [LinearOrder P] {c : core.clone.Clone P} {o : core.cmp.Ord P}
set_option linter.unusedSectionVars false

theorem Says.to {v l} (h : Says v l) (p : P) :
    v.val.map (fun x => (p, toMessage x)) = (l.map (p, ·)).map fun m => (m.1, some m.2) := by
  have := congrArg (List.map fun y => (p, y)) h
  simpa [Function.comp_def] using this

theorem call_spec (hP : Lawful c o) (w : Words64) (s : streams.Streams P) (h : (toStreams s).Good B) (hr : (toStreams s).Room B)
    (x : Code P) (hx : (toCall x).Fits B) : call c o s x ⦃ r => toStreams r.2 = (step (toStreams s) (toCall x)).1 ∧
      r.1 = (step (toStreams s) (toCall x)).2.gives ⦄ := by
  cases x with
  | keep wanted =>
    refine spec_bind (keep_spec hP w s h hr wanted hx) ?_
    rintro ⟨v, t⟩ ⟨h1, h2⟩
    exact (spec_ok _).2 ⟨h1, Prod.ext h2 rfl⟩
  | tick =>
    refine spec_bind (tick_spec hP w s h hr) ?_
    rintro ⟨v, t⟩ ⟨h1, h2⟩
    exact (spec_ok _).2 ⟨h1, Prod.ext h2 rfl⟩
  | take p n total place b =>
    refine spec_bind (take_spec hP w s h hr p n total place b (by simpa using hx.2)) ?_
    rintro ⟨⟨v, whole⟩, t⟩ ⟨h1, h2, h3⟩
    exact (spec_ok _).2 ⟨h1, Prod.ext (h2.to p) h3⟩
  | serve p n d a =>
    refine spec_bind (serve_spec hP w s h hr.2.1 p n d (by simpa [toCall, Call.Fits] using hx) a) ?_
    rintro ⟨v, t⟩ ⟨h1, h2⟩
    exact (spec_ok _).2 ⟨h1, Prod.ext (h2.to p) rfl⟩
  | forget held =>
    exact spec_bind (forget_spec hP w s h hr.2.2.1 _ test held held fun _ => rfl) fun t ht => (spec_ok _).2 ⟨ht, rfl⟩
  | renew n => exact spec_bind (renew_spec hP w s h hr.2.2.1 n) fun t ht => (spec_ok _).2 ⟨ht, rfl⟩
  | close => exact spec_bind (close_spec hP w s h hr.2.2.1 hr.2.1) fun t ht => (spec_ok _).2 ⟨ht, rfl⟩

theorem steps (w : Words64) : Steps := by
  intro P _ c o hP
  refine ⟨spec_mono new_spec fun s hs => ⟨hs, fun B => hs ▸ Streams.fresh_good⟩, fun B s h hr => ⟨fun x hx => ?_,
    due_spec hP w s h.maps.1, forget_spec hP w s h hr.2.2.1⟩⟩
  exact spec_mono (call_spec hP w s h hr x hx) fun r ⟨h1, h2⟩ => ⟨h1, h2, h1 ▸ (step_good h hx).1⟩

theorem calls_spec (hP : Lawful c o) (w : Words64) (hB : B < 2 ^ 32) (xs : List (Code P)) : ∀ s : streams.Streams P,
    (toStreams s).Good B → (∀ x ∈ xs.map toCall, x.Fits B) →
    (toStreams s).ticks + (xs.map toCall).countP (·.isTick) < 2 ^ 40 →
    (toStreams s).entries + ((xs.map toCall).map (·.adds)).sum < 2 ^ 60 →
    (∀ x ∈ (toStreams s).lanes, x.2.stale.length ≤ 2 ^ 60) →
    calls c o s xs ⦃ r => toStreams r.2 = (run (toStreams s) (xs.map toCall)).1 ∧
      r.1 = (run (toStreams s) (xs.map toCall)).2.map (·.2.gives) ∧ ∀ x ∈ (toStreams r.2).lanes, x.2.stale.length ≤ 2 ^ 60 ⦄ := by
  induction xs with
  | nil => intro s _ _ _ _ hz; exact (spec_ok _).2 ⟨rfl, rfl, hz⟩
  | cons x xs ih =>
    intro s h hx ht hn hz
    have fit := hx (toCall x) (by simp)
    have g := step_good h fit
    simp only [List.map_cons, List.countP_cons, List.sum_cons] at ht hn
    refine spec_bind (call_spec hP w s h ⟨hB, by omega, by omega, hz⟩ x fit) ?_
    rintro ⟨y, t⟩ ⟨h1, rfl⟩
    dsimp only at h1
    have hz' := step_marks h fit (M := 2 ^ 60) (by norm_num) (by omega) hz
    rw [← h1] at g hz'
    refine spec_bind (ih t g.1 (fun z hz => hx z (by simp only [List.map_cons]; exact List.mem_cons_of_mem _ hz))
      (by rw [g.2.2.1]; omega) (by have := g.2.1; omega) hz') ?_
    rintro ⟨ys, u⟩ ⟨h2, rfl, h3⟩
    rw [h1] at h2 ⊢
    exact (spec_ok _).2 ⟨h2, rfl, h3⟩

theorem ofCode {Φ : Property} (h : Holds Φ) : OfCode Φ := by
  intro w P _ c o hP B first later ⟨hB, hx, ht, hn⟩
  simp only [List.map_append, List.countP_append, List.sum_append, List.forall_mem_append] at hx ht hn
  refine spec_bind new_spec fun s hs => ?_
  have g0 : (toStreams s).Good B := hs ▸ Streams.fresh_good
  have z1 : (toStreams s).ticks = 0 := by rw [hs]
  have z2 : (toStreams s).entries = 0 := by rw [hs]; rfl
  have g := run_good g0 hx.1
  refine spec_bind (calls_spec hP w hB first s g0 hx.1 (by omega) (by omega) (by rw [hs]; simp)) ?_
  rintro ⟨_, t⟩ ⟨h1, -, hz⟩
  dsimp only at h1
  rw [← h1] at g
  refine spec_bind (calls_spec hP w hB later t g.1 hx.2 (by rw [g.2.2.1]; omega) (by have := g.2.1; omega) hz) ?_
  rintro ⟨ys, u⟩ ⟨h2, h3, -⟩
  have log := run_log (toStreams t) (later.map toCall)
  refine (spec_ok _).2 ⟨(run (toStreams t) (later.map toCall)).2.map (·.2), by simpa [Function.comp_def] using h3,
    by simpa using congrArg List.length log, ?_⟩
  have zip : (later.map toCall).zip ((run (toStreams t) (later.map toCall)).2.map (·.2)) = (run (toStreams t) (later.map toCall)).2 := by
    nth_rewrite 1 [← log]
    rw [List.zip_map']; simp
  dsimp only at h2 ⊢
  rw [zip, h2]
  exact h P B _ _ g.1 (by rw [g.2.2.2, hs]; rfl) hx.2

end Refine.ChainStreams
