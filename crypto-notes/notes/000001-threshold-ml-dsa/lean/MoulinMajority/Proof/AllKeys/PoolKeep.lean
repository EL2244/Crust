import MoulinMajority.Proof.AllKeys.PoolCap
import MoulinMajority.Proof.AllKeys.PoolNums
import MoulinMajority.Proof.Simulation.FrontParts
import MoulinMajority.Proof.Simulation.FrontPass
open Moulin.Proof.Box
noncomputable section
namespace MoulinMajority.AllKeys.Totals
open Classical Finset Function Shared.Games Common Moulin.Proof
variable {G : Setup} {g : Oracles}

def Orderly (p : Passed' G) (l : List KeyState) : Prop :=
  (∀ y ∈ p, y.1.1.attempts ≤ 32) → Numbered (8 * p.length) (8 * p.countP (·.1.1.cap.1 = 1)) l
theorem Orderly.keeps {α : Type} {p : Passed' G} {l} {q : OverIdeal α} (h : Orderly p l)
    (t : ∀ top n, Takes G g (Numbered top n) (Numbered top n) q) : ∀ r ∈ (onBox G g q l).support, Orderly p r.2 :=
  fun r hr ok => t _ _ l (h ok) r hr
theorem Orderly.first {w : World G} {l a κ I} (h : Orderly w.committed l) (hI : a.transcript.sid = some I) :
    ∀ r ∈ (onBox G g (Sim.firstCommit w a κ) l).support, Orderly (w.with I r.1).committed r.2 := fun r hr ok => by
  have tI : I.1 = a.transcript.task := rid_task hI
  have h32 : I.1.attempts ≤ 32 := ok (I, r.1) (List.mem_append_right _ (List.mem_singleton_self _))
  have := takes_first w a κ l (h fun y hy => ok y (List.mem_append_left _ hy)) r hr
  rw [← tI] at this
  refine this.mono ?_ ?_
  · rw [World.with, List.length_append, List.length_singleton]; omega
  · rw [World.with, List.countP_append, List.countP_singleton]
    revert h32
    cases I.1 <;> simp [Task.attempts, Task.cap]
    omega
theorem ahead_put (w : World G) (tk x) : ∀ y ∈ (w.ahead tk x).support, ∃ y', y = MoveOutcome.put w.committed y' := fun y hy => by
  obtain ⟨y', -, e⟩ := (PMF.mem_support_map_iff ..).1 ((parts G).2 w tk x w.committed ▸ hy)
  exact ⟨y', e.symm⟩
theorem orderly_stays (x : Move G) (z : World G × State G × List KeyState) (h : Orderly z.1.committed z.2.2) :
    ∀ r ∈ (step Task.plan (simMode g) x z).support, Orderly r.2.1.committed r.2.2.2 := by
  intro r hr
  obtain ⟨w, s, l⟩ := z
  obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 ((parts G).1 _ (simMode g) x w (s, l) sim_plain ▸ hr)
  obtain ⟨y, rfl⟩ := ahead_put w _ x y hy
  cases y with
  | said r w' => exact (PMF.mem_support_pure_iff ..).1 hr ▸ h
  | late y f =>
    obtain ⟨r, h1, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨y', hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
    exact h.keeps (fun _ _ => takes_answer y s) y' hy
  | pass w' a κ f =>
    simp only [MoveOutcome.put, MoveOutcome.rest] at hr
    cases hI : a.transcript.sid with
    | none => rw [hI] at hr; exact (PMF.mem_support_pure_iff ..).1 hr ▸ h
    | some I =>
      rw [hI] at hr
      obtain ⟨z₁, h1, h2⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain ⟨r, h3, rfl⟩ := (PMF.mem_support_map_iff ..).1 h2
      obtain ⟨y', hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h3
      refine Orderly.keeps (l := z₁.2.2) ?_ (fun _ _ => takes_enter _ _) y' hy
      split_ifs at h1
      · exact (PMF.mem_support_pure_iff ..).1 h1 ▸ h
      · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
        obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
        exact Orderly.first (w := { w' with committed := w.committed }) h hI u hu

theorem union_tries (Q : ℕ × ℕ → Prop) : ∀ l : List KeyState, (numbers l).Nodup →
    (∀ k ∈ l, ∃ O : Finset (ℕ × ℕ), k.tries.mus.length ≤ #O ∧ ∀ x ∈ O, 8 * x.1 + x.2 / 4 ∈ nos k.tries ∧ Q x) →
    ∃ O : Finset (ℕ × ℕ), firsts l ≤ #O ∧ ∀ x ∈ O, 8 * x.1 + x.2 / 4 ∈ numbers l ∧ Q x
  | [], _, _ => ⟨∅, le_rfl, nofun⟩
  | k :: l, nd, h => by
    obtain ⟨-, nd', apart⟩ := List.nodup_append.1 (show (nos k.tries ++ numbers l).Nodup from nd)
    obtain ⟨O, a, b⟩ := h k List.mem_cons_self
    obtain ⟨O', a', b'⟩ := union_tries Q l nd' fun k hk => h k (List.mem_cons_of_mem _ hk)
    refine ⟨O ∪ O', ?_, fun x hx => (mem_union.1 hx).elim (fun hx => ⟨List.mem_append_left _ (b x hx).1, (b x hx).2⟩)
      fun hx => ⟨List.mem_append_right _ (b' x hx).1, (b' x hx).2⟩⟩
    rw [card_union_of_disjoint (disjoint_left.2 fun x hx hx' => apart _ (b x hx).1 _ (b' x hx').1 rfl)]
    exact add_le_add a a'
theorem mem_nos {t : Attempts} {b i T} (h : t.get b i = some T) : b ∈ nos t := by
  obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hx
  exact List.mem_map.2 ⟨(b, x), by simp [e], rfl⟩
variable {w : World G} {s : State G} {ds : List (Due G)}
theorem due_of_passed (W : Well w g s ds) {y} (hy : y ∈ w.committed) : ∃ D : Due G, D.base.sid = some y.1 ∧ w.Pays D := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hy
  exact ⟨_, List.Forall₂.get W.owes (W.owes.length ▸ hn) hn⟩
theorem passed_le (hG : G.Ok) (W : Well w g s ds) : w.committed.countP (·.1.1.cap.1 = 1) ≤ G.maxBatches := by
  have := rids_le (w := w) _ (W.sane.passed.1.filter fun J => J.1.cap.1 = 1)
    (fun b => b.transcript.task.IsLeader b.party ∧ b.transcript.task.cap.1 = 1) fun J hJ => by
      obtain ⟨hJ, cap⟩ := List.mem_filter.1 hJ
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hJ
      obtain ⟨D, rid, pays⟩ := due_of_passed W hy
      obtain ⟨h, hh, lead⟩ := exists_lead hG pays.ok
      obtain ⟨b, hb, -⟩ := pays.seats h (mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 hh).1, (mem_sdiff.1 hh).2⟩)
      refine ⟨b, (mate_spec hb).1, ?_, (mate_spec hb).2.2.2.trans rid⟩
      rw [decide_eq_true_eq, mate_task hb, (mate_spec hb).2.1]
      exact ⟨lead, rid_task rid ▸ of_decide_eq_true cap⟩
  rw [← List.countP_eq_length_filter, List.countP_map] at this
  exact this.trans (W.sane.count.2.2 (.batch ∅ ⟨0, 0, 0, 0, 0⟩ 0))
theorem within_of_linked (hG : G.Ok) {z z'} (link : UpLinked (G := G) g z z') (h : Orderly z'.1.committed z'.2.2) :
    Within G.caps z'.2.2 := by
  obtain ⟨ds, p, γ, -, W, J, e, -⟩ := link
  rw [e] at h
  obtain ⟨nd, -, le⟩ := h fun y hy => by
    obtain ⟨y', hy', e⟩ := List.mem_map.1 (show y.1 ∈ z.1.committed.map (·.1) from J.rids ▸ List.mem_map_of_mem hy)
    obtain ⟨D, rid, pays⟩ := due_of_passed W hy'
    have ok := pays.ok
    rw [← e, rid_task rid]
    revert ok
    cases D.base.task
    exacts [fun _ => Nat.zero_le _, fun ok => ok.2.2.2.2.1, fun _ => Nat.zero_le _]
  refine ⟨numbers_length _ ▸ le.trans (Nat.mul_le_mul_left 8 ?_), ?_⟩
  · exact (countP_fst _ (fun x y e => by rw [e]) J.rids).trans_le (passed_le hG W)
  · obtain ⟨O, a, b⟩ := union_tries (fun x => ∃ C ∈ (z.1.crowds ds)[x.1]?, C.t matches .batch .. ∧ z.2.1.Came C x.2 4 fun _ => True)
      _ nd fun k hk => by
        obtain ⟨of, hk⟩ := List.mem_iff_getElem?.1 hk
        obtain ⟨O, a, b⟩ := (J.counted of k hk).opens
        exact ⟨O, a, fun x hx => let ⟨⟨_, hT, _⟩, c⟩ := b x hx; ⟨mem_nos hT, c⟩⟩
    exact a.trans (W.tidy.spent_card hG O fun x hx =>
      let ⟨C, hC, hb, j, d, h1, h2, h3, _⟩ := (b x hx).2; ⟨C, hC, hb, j, d, h1, h2, h3⟩)
end MoulinMajority.AllKeys.Totals
