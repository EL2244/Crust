import Graupel.Proof.NoiseShapeKernel
import Graupel.Proof.NoiseShapeSeeds
noncomputable section
namespace Graupel.Proof.Noise.Shapes
open Graupel.Proof.Rows Graupel.Proof.Noise.Slots

variable {T : ℕ → Form} {P : Program} {ws : ℕ → Wire}
theorem final_of (has : ∀ i : Fin P.length, Has (ws i) (T i)) {i sub} (h : final T P.length i sub) : Final P ws i sub := by
  simp only [final, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨lt, l⟩, s⟩, e⟩, b⟩, free⟩ := h
  have x := has ⟨i, lt⟩
  exact ⟨lt, x.1.trans l, x.settled s, x.2.2.1.trans e, x.2.2.2.1.trans b, x.2.2.2.2.2.2 free⟩
theorem finals_of (has : ∀ i : Fin P.length, Has (ws i) (T i)) {O : Outputs} (h : ends T P.length O) :
    (∀ g < 2, Final P ws (O.x g) true) ∧ (∀ k, Final P ws (O.u k) false ∧ Final P ws (O.heads k) false) ∧
      Final P ws O.holder false := by
  simp only [ends, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨x0, x1⟩, each⟩, holder⟩ := h
  refine ⟨fun g hg => ?_, fun k => have := each k (List.mem_finRange k); ⟨final_of has this.1, final_of has this.2⟩,
    final_of has holder⟩
  interval_cases g
  exacts [final_of has x0, final_of has x1]
theorem run_of_fit {β : Type} (G : Ground) (E : Env) (f : (Fin 8 → Ct) → Build β) (hP : P = ((inputs >>= f) 0).2.map (·.step E))
    (late : early P) (fit : Fit T P) : ∃ ws, Runs G P ws ∧ ∀ i : Fin P.length, Has (ws i) (T i) := by
  obtain ⟨ws, run⟩ := loose_run G fit
  suffices ∀ t ∈ P, Owed ws t from
    ⟨ws, fun i => ⟨(fit i).1, (run i).1.runs (this _ (List.getElem_mem i.2))⟩, fun i => (run i).2⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, ((inputs >>= f) 0).2 = (inputs 0).2 ++ Q := ⟨_, rfl⟩
  rw [hQ] at hP
  subst hP
  have held : Held ⟨G, E, ws⟩ 0 ((inputs 0).2 ++ Q) := fun i => by
    simpa only [zero_add, Fin.getElem_fin, List.getElem_map] using (run ⟨i, i.2.trans_eq (List.length_map _).symm⟩).1
  rw [early, List.map_append, List.drop_left' (List.length_map _), List.all_eq_true] at late
  rw [List.map_append]
  refine List.forall_mem_append.2 ⟨List.forall_mem_map.2 (pays_inputs 0 held.append.1).1, fun t ht => ?_⟩
  have := late t ht
  cases t <;> trivial
theorem checked (C α) : let P := program C α; let T := read (table P)
    Fit T P ∧ ends T P.length outputs ∧ early P ∧ full T P 0 := by
  have h := passed ⟨C, α⟩
  simp only [passes, check, strict_eq, Bool.and_eq_true] at h
  exact ⟨fit_of h.1.1.1, h.1.1.2, h.1.2, h.2⟩
end Graupel.Proof.Noise.Shapes
