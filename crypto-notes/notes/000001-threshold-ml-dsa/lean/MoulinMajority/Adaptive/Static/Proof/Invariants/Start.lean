-- Counterpart under static corruption: `MoulinMajority.Proof.Invariants.Start`.
import MoulinMajority.Adaptive.Static.Proof.FlowMove
import MoulinMajority.Adaptive.Static.Proof.Packed.SizeForms
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games
variable {G : Setup} {ρ : Task G → Plan} {w : World G} {j : Party G} {t : Task G}

theorem Task.cap_two {t t' : Task G} (h : t.cap.1 = t'.cap.1) : t.cap.2 = t'.cap.2 := by
  cases t <;> cases t' <;> simp_all [Task.cap]
theorem member_first (P : Plan) (t : Task G) (i : Party G) : ∃ k, P.party t i = .send {} k := ⟨_, rfl⟩
theorem begun_mate (d : Transcript G) (j' : Party G) : (w.begun ρ j t).peerRun d j' = w.peerRun d j' := by
  simp [World.peerRun, World.begun, List.find?_append, Transcript.sid]
theorem begun_apart (y : PrepRun G) (j' : Party G) : (w.begun ρ j t).KeysDiffer y j' ↔ w.KeysDiffer y j' := by
  simp only [World.KeysDiffer, begun_mate]

theorem sane_begun (hw : w.Sane ρ) {b : Bool} (hs : w.Starts j t b) : (w.begun ρ j t).Sane ρ := by
  obtain ⟨ht, hj, hn, -, hcap⟩ := hs
  obtain ⟨k₀, hk₀⟩ := member_first (ρ t) t j
  set a₀ : PrepRun G := ⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [({}, {})], ((ρ t).party t j).cont, none⟩ with ha₀
  have hruns : (w.begun ρ j t).runs = w.runs ++ [a₀] := rfl
  have get {c : ℕ} {x : PrepRun G} : (w.begun ρ j t).runs[c]? = some x ↔ w.runs[c]? = some x ∨ c = w.runs.length ∧ x = a₀ := by
    rw [hruns]
    rcases Nat.lt_trichotomy c w.runs.length with hc | rfl | hc
    · rw [List.getElem?_append_left hc]
      exact ⟨.inl, fun q => q.elim id fun q => absurd q.1 (by omega)⟩
    · rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_eq_none le_rfl]
      simp [eq_comm]
    · rw [List.getElem?_append_right hc.le, List.getElem?_eq_none (by omega : w.runs.length ≤ c),
        List.getElem?_eq_none (by simp; omega)]
      constructor
      · intro h; cases h
      · rintro (h | ⟨h, -⟩); cases h; omega
  have fine_old (c : ℕ) (x : PrepRun G) (hx : w.runs[c]? = some x) : World.Fine ρ (w.begun ρ j t) c x := by
    have f := hw.runs c x hx
    refine ⟨f.task, fun r hr => ?_, fun hp => ?_, f.sent, f.wait, f.kept, f.length, fun n r y hr hy => ?_, f.early⟩
    · exact ⟨(f.nonce r hr).1, fun j i h' => by rw [hruns, List.length_append]; have := (f.nonce r hr).2 j i h'; simp; omega⟩
    · rw [begun_mate]; exact f.mate hp
    · obtain ⟨t1, t2⟩ := f.tested n r y hr hy
      exact ⟨t1, fun j hj => ⟨fun h2 q => (t2 j hj).1 h2 ((begun_apart x j).1 q), (t2 j hj).2⟩⟩
  have fine_new : World.Fine ρ (w.begun ρ j t) w.runs.length a₀ := by
    refine ⟨⟨ht, hj⟩, fun r hr => by simp [ha₀] at hr, fun hp => absurd rfl hp, ?_, fun k hk => ?_, fun κ => ?_, by simp [ha₀],
      fun n r y hr hy => by simp [ha₀] at hr, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun i _ h => absurd rfl h⟩⟩
    · simp only [steps, ha₀, Transcript.gots, List.reverse_nil, List.map_nil, List.map_cons, List.reverse_cons]; rw [hk₀]; rfl
    · have hk' : k = k₀ := by simp only [ha₀, hk₀, PartySteps.cont, Option.mem_def, Option.some.injEq] at hk; exact hk.symm
      subst hk'
      exact ⟨{}, by simp only [steps, ha₀, Transcript.gots, List.reverse_nil, List.map_nil, PartySteps.after_nil]; exact hk₀⟩
    · simp only [steps, ha₀, Transcript.gots, List.reverse_nil, List.map_nil, PartySteps.after_nil, hk₀]; simp
  refine ⟨⟨fun c x hx => ?_, ?_, hw.tables, fun τ => ?_, ?_⟩, ?_⟩
  · rcases get.1 hx with hx | ⟨rfl, rfl⟩
    · exact fine_old c x hx
    · exact fine_new
  · refine ⟨by rw [hruns, List.length_append, List.length_singleton]; omega, ?_, fun t' => ?_⟩
    · exact hw.count.2.1.trans (by rw [hruns, List.countP_append]; exact Nat.le_add_right _ _)
    · rw [hruns, List.countP_append, List.countP_singleton]
      split_ifs with q
      · simp only [decide_eq_true_eq, ha₀] at q
        have := hcap q.1; rw [q.2, Task.cap_two q.2] at this; omega
      · exact hw.count.2.2 t'
  · show τ ∈ w.tags ↔ _
    rw [hw.tags τ, hruns]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨x, hx, q⟩; exact ⟨x, .inl hx, q⟩
    · rintro ⟨x, hx | rfl, n, y, hy, hs, e⟩
      · exact ⟨x, hx, n, y, hy, hs, e⟩
      · rcases n with _ | n
        · simp [ha₀] at hy; subst hy; simp at hs
        · simp [ha₀] at hy
  · refine ⟨hw.passed.1, fun I => ?_⟩
    show I ∈ w.committed.map (·.1) ↔ _
    rw [hw.passed.2 I, hruns]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨x, hx, q⟩; exact ⟨x, .inl hx, q⟩
    · rintro ⟨x, hx | rfl, q⟩
      · exact ⟨x, hx, q⟩
      · simp [ha₀] at q
  · intro x hx y hy
    rw [hruns, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw.seen x hx y hy
    · simp [ha₀] at hy; subst hy; rfl
end MoulinMajority.Adaptive
