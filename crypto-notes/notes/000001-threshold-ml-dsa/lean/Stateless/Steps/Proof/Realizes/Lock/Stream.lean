import Stateless.Steps.Proof.Realizes.Lock.Match
import Stateless.Steps.Proof.Realizes.Lock.Rules
/-! # Two runs in step: the streams of a round

A stream that `J` holds, or that was drawn before, is read again. A new hidden stream is uniform in both games, and the two draws are
coupled through the bijection that keeps the match. -/
noncomputable section
namespace Stateless.Steps.Ops.Fix
open Classical Finset Function Common
open Nunatak.Engine (B64)
open Nunatak.Engine.Tools (extends_refl)
open Stateless.Sessions (Book label)

variable {P : Setup} {X : Fix P} {Memo τ : Type} {e : (x : Ext P Memo) → τ → PMF (Ext.Reply P x × τ)} {σ σ' : St P} {t : τ}
  {s : Sess} {mu : Bytes} {y : Place} {n : ℕ} {V : B64} {slots : ℕ → Slots} {j : Party} {z : Run P Memo}

/-! ## One stream -/
/-- The state with the streams `S`. -/
def withStreams (σ : St P) (S : B64 → Option Planes) : St P := (σ.1, { σ.2 with S := S })
theorem streamed_with {S : B64 → Option Planes} (k : Keeps σ.2.S S) : Streamed σ (withStreams σ S) :=
  ⟨⟨extends_refl _, k, extends_refl _, subset_rfl, .rfl, .rfl, .rfl, .rfl, .rfl⟩, rfl, rfl⟩
theorem Twins.withStreams (h : X.Twins σ σ') (S S' : B64 → Option Planes) : X.Twins (withStreams σ S) (withStreams σ' S') :=
  ⟨h.log, h.T, h.C, ⟨h.liveA.1, h.liveA.2, h.liveA.3, h.liveA.4⟩, ⟨h.liveB.1, h.liveB.2, h.liveB.3, h.liveB.4⟩, h.calmA, h.calmB, h.pairs⟩
theorem keeps_new {S : B64 → Option Planes} (h : S V = none) (u : Planes) : Keeps S (update S V (some u)) :=
  fun W v a => by rwa [update_of_ne fun c => by simp [c, h] at a]
theorem law_stream_held (h : j ≠ X.J) :
    lawWith (world X.answers e) (core (.stream j V)) (σ, t) = .pure (X.held (.adder j V), (σ, t)) := by
  simp only [core, lawWith_call, world, ideal, under, answer, if_neg h, st_pure, lawWith_pure, PMF.pure_map]
theorem law_stream_hidden : lawWith (world X.answers e) (core (.stream X.J V)) (σ, t) =
    (ro (V := fun _ : B64 => Planes) (fun _ => unif Planes) V σ.2.S).map fun r => (r.1, (withStreams σ r.2, t)) := by
  simp only [core, lawWith_call, world, ideal, under, answer, if_pos, st_lift, lawWith_map, base, PMF.map_comp]
  rfl
variable (X) in
/-- The stream of seed `j` at the view `V` if it is read, and else 0. -/
def readAt (c : Prop) (S : B64 → Option Planes) (j : Party) (V : B64) : Planes := if c then X.strm S j (fun _ => V) 0 else 0
theorem law_read {c : Prop} [Decidable c] (h : c → j = X.J → σ.2.S V ≠ none) :
    lawWith (world X.answers e) (if c then core (.stream j V) else Pure.pure 0) (σ, t) = .pure (X.readAt c σ.2.S j V, (σ, t)) := by
  unfold readAt strm
  by_cases hc : c
  · rw [if_pos hc, if_pos hc]
    by_cases hj : j = X.J
    · obtain ⟨u, k⟩ := Option.ne_none_iff_exists'.1 (h hc hj)
      rw [if_pos hj, hj, law_stream_hidden, ro_some _ k, PMF.pure_map, k]
      rfl
    · rw [if_neg hj, law_stream_held hj]
  · rw [if_neg hc, if_neg hc, lawWith_pure]
theorem law_read_new {c : Prop} [Decidable c] (hc : c) (h : σ.2.S V = none) :
    lawWith (world X.answers e) (if c then core (.stream X.J V) else Pure.pure 0) (σ, t) =
      (unif Planes).map fun u => (X.readAt c (update σ.2.S V (some u)) X.J V, (withStreams σ (update σ.2.S V (some u)), t)) := by
  have k : ro (V := fun _ : B64 => Planes) (fun _ => unif Planes) V σ.2.S =
      (unif Planes).map fun u => (u, update σ.2.S V (some u)) := by convert ro_none (V := fun _ : B64 => Planes) _ h
  rw [if_pos hc, law_stream_hidden, k, PMF.map_comp]
  congr 1
  funext u
  simp only [readAt, strm, hc, if_pos, update_self, Option.getD_some, comp_apply]

/-! ## The streams of a round -/
variable (X) in
/-- The party's state after the draws of round `n`. -/
def afterDraws (S : B64 → Option Planes) (s : Sess) (y : Place) (n : ℕ) (V : B64) (z : Run P Memo) : Run P Memo :=
  { z with views := update z.views n V, stA := update z.stA n (X.readAt (n ≤ s.C.E + 1 ∧ y ≠ 2) S s.S.E₂ V),
           stB := update z.stB n (X.readAt (n ≤ s.C.E + 1 ∧ y ≠ 1) S s.S.E₁ V) }
variable (X) in
/-- The round reads the stream that `J` lacks. -/
def ReadsHidden (s : Sess) (y : Place) (n : ℕ) : Prop := n ≤ s.C.E + 1 ∧ ((y ≠ 2 ∧ s.S.E₂ = X.J) ∨ (y ≠ 1 ∧ s.S.E₁ = X.J))
theorem streams_bind : streams s y n V z = (if n ≤ s.C.E + 1 ∧ y ≠ 2 then core (.stream s.S.E₂ V) else Pure.pure 0) >>= fun a =>
    (if n ≤ s.C.E + 1 ∧ y ≠ 1 then core (.stream s.S.E₁ V) else Pure.pure 0) >>= fun b =>
      Pure.pure { z with views := update z.views n V, stA := update z.stA n a, stB := update z.stB n b } := by
  unfold streams
  split_ifs <;> rfl
theorem law_streams (h : X.ReadsHidden s y n → σ.2.S V ≠ none) :
    lawWith (world X.answers e) (streams s y n V z) (σ, t) = .pure (X.afterDraws σ.2.S s y n V z, (σ, t)) := by
  rw [streams_bind, lawWith_seq, law_read fun c k => h ⟨c.1, .inl ⟨c.2, k⟩⟩, PMF.pure_bind, lawWith_seq, law_read fun c k => h ⟨c.1, .inr ⟨c.2, k⟩⟩,
    PMF.pure_bind]
  rfl
theorem law_streams_new (v : s.S.Distinct) (h : X.ReadsHidden s y n) (k : σ.2.S V = none) :
    lawWith (world X.answers e) (streams s y n V z) (σ, t) =
      (unif Planes).map fun u => (X.afterDraws (update σ.2.S V (some u)) s y n V z, (withStreams σ (update σ.2.S V (some u)), t)) := by
  unfold afterDraws
  rw [streams_bind]
  rcases h.2 with ⟨c, a⟩ | ⟨c, a⟩
  · rw [lawWith_seq, a, law_read_new ⟨h.1, c⟩ k, PMF.bind_map, ← PMF.bind_pure_comp]
    refine congrArg _ (funext fun u => ?_)
    generalize hS : update σ.2.S V (some u) = S
    simp only [comp_apply, hS]
    rw [lawWith_seq, law_read fun _ b => absurd (b.trans a.symm) v.2.2, PMF.pure_bind]
    rfl
  · have ne : s.S.E₂ ≠ X.J := fun b => v.2.2 (a.trans b.symm)
    rw [lawWith_seq, law_read fun _ b => absurd b ne, PMF.pure_bind, lawWith_seq, a, law_read_new ⟨h.1, c⟩ k, PMF.bind_map,
      ← PMF.bind_pure_comp]
    refine congrArg _ (funext fun u => ?_)
    generalize hS : update σ.2.S V (some u) = S
    simp only [comp_apply, hS, readAt, strm_of_ne (S := σ.2.S) (S₂ := S) ne, lawWith_pure]
theorem rep_streams (h : X.ReadsHidden s y n → σ.2.S V ≠ none) : X.Rep e σ (streams s y n V z) (X.afterDraws σ.2.S s y n V z) := by
  intro σ' l _ t
  have r (c : Prop) (j : Party) (k : c → j = X.J → σ.2.S V ≠ none) : X.readAt c σ'.2.S j V = X.readAt c σ.2.S j V := by
    unfold readAt strm
    split_ifs with hc hj
    · obtain ⟨u, a⟩ := Option.ne_none_iff_exists'.1 (k hc hj)
      rw [a, l.S _ _ a]
    all_goals rfl
  rw [law_streams fun c => l.S.ne_none (h c), afterDraws, afterDraws, r _ _ fun c k => h ⟨c.1, .inl ⟨c.2, k⟩⟩,
    r _ _ fun c k => h ⟨c.1, .inr ⟨c.2, k⟩⟩]

/-- The streams of one seed after the draws of round `n`. -/
theorem drawn_step {S S' : B64 → Option Planes} {views : ℕ → B64} {st : ℕ → Planes} {E : ℕ} {c : Prop} (l : Keeps S S') (hc : c)
    (old : if n = 0 then st = 0 else X.Drawn S j views (min (n - 1) E) ∧ st = upTo (min (n - 1) E) (X.strm S j views))
    (new : n ≤ E → j = X.J → S' V ≠ none) : X.Drawn S' j (update views n V) (min n E) ∧
      update st n (X.readAt (n ≤ E ∧ c) S' j V) = upTo (min n E) (X.strm S' j (update views n V)) := by
  have lt (m : ℕ) (hm : m < n) (hE : m ≤ E) : (j = X.J → S (views m) ≠ none) ∧ st m = X.strm S j views m := by
    rw [if_neg (by omega)] at old
    exact ⟨fun a => old.1 a m (by omega), by rw [old.2, upTo, if_pos (by omega)]⟩
  refine ⟨fun a m hm => ?_, funext fun m => ?_⟩
  · by_cases b : m = n
    · rw [b, update_self]; exact new (by omega) a
    · rw [update_of_ne b]; exact l.ne_none ((lt m (by omega) (by omega)).1 a)
  · by_cases b : m = n
    · subst b
      simp only [update_self, readAt, upTo, strm, hc, and_true, le_min_iff, le_refl, true_and]
      rw [update_self]
    · rw [update_of_ne b, upTo]
      split
      · next k =>
        obtain ⟨d, a⟩ := lt m (by omega) (by omega)
        rw [a, strm, strm, update_of_ne b]
        split
        · next hj =>
          obtain ⟨u, k⟩ := Option.ne_none_iff_exists'.1 (d hj)
          rw [k, l _ _ k]
        · rfl
      · split at old
        · rw [old]; rfl
        · rw [old.2, upTo, if_neg (by omega)]
theorem drew_step (l : Keeps σ.2.S σ'.2.S) (H : Hist σ'.T s (label mu) (update z.views n V) slots n)
    (old : if n = 0 then z.stA = 0 ∧ z.stB = 0 else X.Drew σ s mu y (n - 1) slots z) (new : X.ReadsHidden s y n → σ'.2.S V ≠ none) :
    X.Drew σ' s mu y n slots (X.afterDraws σ'.2.S s y n V z) :=
  ⟨H, fun c => drawn_step l c (by split_ifs at old ⊢; exacts [old.1, old.stA c]) fun a b => new ⟨a, .inl ⟨c, b⟩⟩,
    fun c => drawn_step l c (by split_ifs at old ⊢; exacts [old.2, old.stB c]) fun a b => new ⟨a, .inr ⟨c, b⟩⟩⟩

variable (X) in
/-- **The streams of a round keep the match.** -/
theorem streamSpec : X.StreamSpec := by
  intro hX a b s mu y n slots V z z' tw M v bl _ ev H old
  have oldA : if n = 0 then z.stA = 0 ∧ z.stB = 0 else X.Drew a s mu y (n - 1) slots z := by
    split_ifs at old ⊢; exacts [⟨old.1, old.2.1⟩, old.1]
  have oldB : if n = 0 then z'.stA = 0 ∧ z'.stB = 0 else X.Drew b.1 s mu y (n - 1) slots z' := by
    split_ifs at old ⊢; exacts [old.2.2, old.2]
  have H' : Hist b.1.T s (label mu) (update z'.views n V) slots n := by rw [ev, ← tw.T]; exact H
  by_cases c : X.ReadsHidden s y n → a.2.S V ≠ none
  · have c' : X.ReadsHidden s y n → b.1.2.S V ≠ none := fun k => mt (M.dom V).2 (c k)
    exact Both.again tw (rep_streams c) (rep_streams c') ⟨⟨⟨.rfl, rfl, rfl⟩, ⟨.rfl, rfl, rfl⟩, rfl, tw⟩, rep_streams c, rep_streams c',
      M, drew_step .rfl H oldA c, drew_step .rfl H' oldB c', rfl, by rw [← ev]; rfl⟩
  obtain ⟨c, k⟩ := Classical.not_imp.1 c
  rw [not_not] at k
  have k' := (M.dom V).1 k
  obtain ⟨x, hx, hJ, dr⟩ : ∃ x : Place, x ≠ 0 ∧ s.party x = X.J ∧ ∀ m < n, a.2.S (update z.views n V m) ≠ none := by
    have := c.1
    rcases c.2 with ⟨d, j⟩ | ⟨d, j⟩
    · refine ⟨2, by decide, j, fun m hm => ?_⟩
      rw [if_neg (by omega)] at oldA
      rw [update_of_ne hm.ne]; exact (oldA.stA d).1 j m (by omega)
    · refine ⟨1, by decide, j, fun m hm => ?_⟩
      rw [if_neg (by omega)] at oldA
      rw [update_of_ne hm.ne]; exact (oldA.stB d).1 j m (by omega)
  obtain ⟨φ, hφ⟩ := Match.fresh hX tw.liveA.inj M v bl H c.1 hx hJ dr (by rwa [update_self])
  rw [update_self] at hφ
  obtain ⟨b, bk⟩ := b
  unfold Sync Both
  rw [law_streams_new v.1 c k, law_streams_new v.1 c k']
  refine Coupled.map (Coupled.of_joint ((unif Planes).map fun u => (u, φ u)) ?_ ?_ fun r hr => .inr ?_)
  · rw [PMF.map_comp]; exact PMF.map_id _
  · rw [PMF.map_comp]; exact unif_map_equiv φ
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have m := hφ u
  have l := keeps_new k u
  have l' := keeps_new k' (φ u)
  have d : update a.2.S V (some u) V ≠ none := by simp
  have d' : update b.2.S V (some (φ u)) V ≠ none := by simp
  dsimp only at m l l' ⊢
  generalize update a.2.S V (some u) = S at *
  generalize update b.2.S V (some (φ u)) = S' at *
  exact ⟨⟨streamed_with l, streamed_with l', rfl, tw.withStreams _ _⟩, rep_streams (σ := withStreams a S) fun _ => d,
    rep_streams (σ := withStreams b S') fun _ => d', m, drew_step (σ' := withStreams a S) l H oldA fun _ => d,
    drew_step (σ' := withStreams b S') l' H' oldB fun _ => d', rfl, by rw [← ev]; rfl⟩
end Stateless.Steps.Ops.Fix
