-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.UpBriefFacts`.
import MoulinHelped.Adaptive.Static.Proof.Simulation.LinkSettle
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.UpBrief
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles} {w : World G} {s s₂ : State G} {ds : List (Due G)} {C : Crowd G} {a : OnlineRun G} {d d' : Transcript G}
  {j : Party G} {τ n : ℕ} {γ : Gap G} {l : List Box.KeyState}

theorem held_of {no : ℕ} (h : ∃ b ∈ s.runs, b.party = j ∧ b.own.1 = no) : ∃ b ∈ s.runs, b.party = j ∧ b.own.1 = no ∧ s.sharesOf no j = b.own.2 ∧
    (s.less γ l).sharesOf no j = b.own.2 - γ no j := by
  have e : (s.less γ l).sharesOf no j = (s.runs.find? fun b => b.party = j ∧ b.own.1 = no).elim 0 fun b => (b.less γ).own.2 := by
    rw [State.sharesOf, less_runs, List.find?_map]
    show (Option.map _ (s.runs.find? fun b => b.party = j ∧ b.own.1 = no)).elim _ _ = _
    cases s.runs.find? fun b => b.party = j ∧ b.own.1 = no <;> rfl
  rw [e, State.sharesOf]
  cases hx : s.runs.find? fun b => b.party = j ∧ b.own.1 = no with
  | none => obtain ⟨b, hb, h⟩ := h; exact absurd (decide_eq_true h) (List.find?_eq_none.1 hx b hb)
  | some b =>
    have hp := List.find?_some hx
    simp only [decide_eq_true_eq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨b, List.mem_of_find?_eq_some hx, rfl, rfl, rfl, rfl⟩
theorem held_congr {no : ℕ} (h : s₂.runs.map (fun b => (b.party, b.own)) = s.runs.map fun b => (b.party, b.own)) : s₂.sharesOf no = s.sharesOf no := by
  have e (s : State G) (j) : s.sharesOf no j =
      ((s.runs.map fun b => (b.party, b.own)).find? fun b => b.1 = j ∧ b.2.1 = no).elim 0 (·.2.2) := by
    rw [State.sharesOf, List.find?_map]
    show _ = (Option.map _ (s.runs.find? fun b => b.party = j ∧ b.own.1 = no)).elim _ _
    cases s.runs.find? fun b => b.party = j ∧ b.own.1 = no <;> rfl
  funext j; rw [e, e, h]

variable (W : Well w g s ds) (hC : (w.crowds ds)[C.no]? = some C)
include W hC
theorem marked_run (m : s.Marked j d) (u : C.Under d) : C.Short d ∧ ∃ b ∈ s.runs, b.party = j ∧ b.own.1 = C.no ∧ d.Pre b.transcript ∧ C.Short b.transcript := by
  obtain ⟨b, hb, C', hC', e, had, k, f⟩ := W.shorts.marks j d m
  have u' : C'.Under d := (W.tidy.fine (W.tidy.at_no hC') hb (W.tidy.no_eq hC').symm).under.1.pre_of had.pre (by
    have := f.1.1.2; unfold Crowd.at at this; omega)
  obtain ⟨e', rfl⟩ := W.tidy.crowd_eq hC' hC u' u
  exact ⟨f.1, b, hb, e, e', had.pre, f.1.1.of_pre had.pre, Crowd.rep_pre had.pre f.1.1.2 (by decide) ▸ f.1.2⟩
theorem marked_upto (m : s.Marked j d) (u : C.Under d) (hn : n ∈ Icc 3 5) (lt : n < C.at d) : s.Marked j (d.upto (C.len + n)) := by
  obtain ⟨-, b, hb, rfl, e, pre, sh⟩ := marked_run W hC m u
  rw [pre.upto (by have := u.length; omega)]
  exact (W.shorts.runs b hb C (e ▸ hC) sh).2.2.2 n hn (lt.trans_le (Crowd.at_mono pre))
theorem done_upto (m : s.Done d) (u : C.Under d) (hn : n ∈ Icc 3 5) (lt : n < C.at d) : s.Done (d.upto (C.len + n)) :=
  fun j hj => marked_upto W hC (m j hj) u hn lt
variable (ha : a ∈ s.runs) (na : a.own.1 = C.no) (sh : C.Short a.transcript)
include ha na
theorem own_at {x : Output} (h1 : x ≠ .part) (h2 : x ≠ .wideMask) : a.own.2 x = C.E a.party x := by
  obtain ⟨u, hu⟩ := (W.tidy.fine hC ha na).own
  rw [hu, Pi.add_apply, Pi.single_eq_of_ne h2, add_zero, Crowd.owns]
  split_ifs
  exacts [update_of_ne h1 .., rfl]
include sh
theorem keeper : a.party ∈ C.t.signers \ G.corrupt :=
  mem_sdiff.2 ⟨(W.shorts.runs a ha C (na ▸ hC) sh).2.2.1, (mem_sdiff.1 (W.tidy.fine hC ha na).under.2.1).2⟩
theorem pre_of_marked (m : s.Marked a.party d) (u : C.Under d) (h : τ ∈ C.ts d) (h' : τ ∈ C.ts a.transcript) : d.Pre a.transcript := by
  obtain ⟨sd, b, hb, e, nb, pre, sb⟩ := marked_run W hC m u
  obtain rfl := W.tidy.run_eq hC hb ha e nb na (.inr ⟨sb.1, sh.1, τ, Crowd.ts_pre pre sd.1.2 ▸ h, h'⟩)
  exact pre
theorem shut_pre {P} (h : s.Shut C τ n P) (h' : τ ∈ C.ts a.transcript) : n ≤ C.at a.transcript ∧ P (a.transcript.upto (C.len + n)) := by
  obtain ⟨d, u, dn, rfl, hτ, p⟩ := h
  have pre := pre_of_marked W hC ha na sh (dn _ (u.t ▸ keeper W hC ha na sh)) u hτ h'
  exact ⟨Crowd.at_mono pre, by rw [← u.length, ← pre.2]; exact p⟩
theorem not_came {P} (h4 : 4 ≤ n) (h' : τ ∈ C.ts a.transcript) : ¬ s.Came C τ n P := fun ⟨i, d, re, e, hτ, _⟩ => by
  have hk := mem_sdiff.1 (keeper W hC ha na sh)
  obtain ⟨-, b, hb, e1, nb, -, wb, r⟩ := W.tidy.wave_run hC sh.1.1 re (e ▸ h4)
    (mem_sdiff.2 ⟨C.t.keepers_old hk.1, hk.2⟩)
  obtain rfl := W.tidy.run_eq hC hb ha e1 nb na (.inr ⟨wb, sh.1, τ, Crowd.ts_congr r ▸ hτ, h'⟩)
  exact re.long ⟨⟨sh.1.1, by omega⟩, r ▸ sh.2⟩
theorem entered (hj : j ∈ C.t.parties \ G.corrupt) : ∃ b ∈ s.runs, b.party = j ∧ b.own.1 = C.no := by
  obtain ⟨b, hb, -, nb, p, hp⟩ := (W.tidy.fine hC ha na).born sh.1
  obtain ⟨re, h2, -⟩ := (W.tidy.fine hC hb (nb.trans na)).kept p hp
  obtain ⟨b', hb', e, e', -⟩ := W.tidy.has_run hC (re.vouched 1 (by omega) j
    (by rw [Crowd.echo_batch sh.1.1 (by decide) (by decide)]; exact hj)) (re.under.upto 1)
  exact ⟨b', hb', e, e'⟩
theorem held_at (hj : j ∈ C.t.parties \ G.corrupt) {x : Output} (h1 : x ≠ .part) (h2 : x ≠ .wideMask) : s.sharesOf C.no j x = C.E j x := by
  obtain ⟨b, hb, rfl, nb, e, -⟩ := held_of (γ := ⟨0, 0, [], []⟩) (l := []) (entered W hC ha na sh hj)
  rw [e, own_at W hC hb nb h1 h2]
theorem less_held (hj : j ∈ C.t.parties \ G.corrupt) : (s.less γ l).sharesOf C.no j = s.sharesOf C.no j - γ C.no j := by
  obtain ⟨b, -, -, -, e, e'⟩ := held_of (γ := γ) (l := l) (entered W hC ha na sh hj)
  rw [e, e']
theorem tries_le : (∀ τ ∈ C.ts a.transcript, C.told τ ≠ none) ∧ (C.ts a.transcript).Pairwise (· < ·) :=
  let h := (W.tidy.fine hC ha na).under.2.2 sh.1; ⟨h.2.2, h.2.1⟩
end MoulinHelped.Adaptive.UpBrief
