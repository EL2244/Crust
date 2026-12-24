import Graupel.Proof.NoiseShapeMain
import Graupel.Proof.PassesSwitch
noncomputable section
namespace Graupel.Proof.Passes
open Function Graupel.Proof.Noise Graupel.Proof.Noise.Shapes Graupel.Proof.Noise.Slots
open Graupel.Proof.Rows hiding Name

variable {G : Ground} {ws ws' : ℕ → Wire} {o : Wire} {t : Step} {T : ℕ → Form} {f : Form} {P : Program}
theorem Extra.congr (h : Extra ws o t) (same : ∀ j ∈ t.inputs, ws' j = ws j) : Extra ws' o t := by
  cases t with
  | seed | sbar => trivial
  | sum t k0 => exact fun k => h fun j hj => same _ (List.mem_map_of_mem hj) ▸ k j hj
  | product t n =>
    have e (j) (hj : j ∈ t) : ws' j.1 = ws j.1 ∧ ws' j.2 = ws j.2 :=
      ⟨same _ (List.mem_append_left _ (List.mem_map_of_mem hj)), same _ (List.mem_append_right _ (List.mem_map_of_mem hj))⟩
    exact ⟨fun k => h.1 fun j hj => (e j hj).1 ▸ k j hj, fun k => h.2 fun j hj => (e j hj).1 ▸ (e j hj).2 ▸ k j hj⟩
  | _ => simpa only [Extra, same _ (List.mem_singleton_self _)] using h
theorem has_alike {x : Wire} (h : Has x f) (a : Alike x o) : Has o f :=
  ⟨a.1.trans h.1, a.2.1.trans h.2.1, a.2.2.1.trans h.2.2.1, a.2.2.2.1.trans h.2.2.2.1, fun k => a.2.2.2.2.1 (h.2.2.2.2.1 k),
    fun k => a.2.2.2.2.2.1.trans (h.2.2.2.2.2.1 k), fun k => a.2.2.2.2.2.2.trans (h.2.2.2.2.2.2 k)⟩
theorem tight_step (G : Ground) (has : ∀ j ∈ t.inputs, Has (ws j) (T j)) (fit : fits T f t) :
    ∃ o, (Loose G ws o t ∧ Extra ws o t) ∧ Has o f := by
  obtain ⟨x, r, h⟩ := step_of_fits G has fit
  have twin (k : Twin t) (same : ∀ o, Loose G ws o t = t.Runs G ws o) : ∃ o, (Loose G ws o t ∧ Extra ws o t) ∧ Has o f :=
    let ⟨o, r', e, a⟩ := k G ws x (same x ▸ r); ⟨o, ⟨same o ▸ r', e⟩, has_alike h a⟩
  cases t with
  | seed | sbar => exact ⟨x, ⟨r, trivial⟩, h⟩
  | sum t k0 => exact twin (twin_sum t k0) fun _ => rfl
  | image j n => exact twin (twin_image j n) fun _ => rfl
  | product t n => exact twin (twin_product t n) fun _ => rfl
  | extend j => exact twin (twin_extend j) fun _ => rfl
  | down j e l d => exact twin (twin_down j e l d) fun _ => rfl
  | raise j n => exact twin (twin_raise j n) fun _ => rfl
  | widen j n => exact twin (twin_widen j n) fun _ => rfl
  | fold j => exact twin (twin_fold j) fun _ => rfl
  | absorb j a => exact ⟨x, ⟨r, (show x = _ from r) ▸ extra_absorb j a _⟩, h⟩
  | cover j => exact ⟨ws j, ⟨⟨rfl, ⟨.refl _, rfl, by simp⟩, le_rfl⟩, rfl⟩, same_iff.1 fit ▸ has j (List.mem_singleton_self _)⟩
theorem tight_loose (G : Ground) (fit : Fit T P) :
    ∃ ws, ∀ i : Fin P.length, (Loose G ws (ws i) P[i] ∧ Extra ws (ws i) P[i]) ∧ Has (ws i) (T i) := by
  suffices ∀ n ≤ P.length, ∃ ws, ∀ i : Fin P.length, i.val < n → (Loose G ws (ws i) P[i] ∧ Extra ws (ws i) P[i]) ∧ Has (ws i) (T i) from
    (this _ le_rfl).imp fun _ h i => h i i.2
  intro n hn
  induction n with
  | zero => exact ⟨fun _ => ⟨0, 0, 0, false, 0, .known 0 0, 0⟩, by simp⟩
  | succ n ih =>
    obtain ⟨ws, h⟩ := ih (by omega)
    obtain ⟨o, r, has⟩ := tight_step (ws := ws) G
      (fun j hj => have := (fit ⟨n, hn⟩).1 j hj; (h ⟨j, by omega⟩ this).2) (fit ⟨n, hn⟩).2
    refine ⟨update ws n o, fun i hi => ?_⟩
    have same (j) (hj : j ∈ P[i].inputs) : update ws n o j = ws j := update_of_ne (by have := (fit i).1 j hj; omega) ..
    rcases (Nat.le_of_lt_succ hi).lt_or_eq with lt | rfl
    · rw [update_of_ne lt.ne]; exact ⟨⟨(h i lt).1.1.congr same, (h i lt).1.2.congr same⟩, (h i lt).2⟩
    · rw [update_self]; exact ⟨⟨r.1.congr same, r.2.congr same⟩, has⟩
theorem runs_of_loose {β : Type} (E : Env) (f : (Fin 8 → Ct) → Build β) (hP : P = ((inputs >>= f) 0).2.map (·.step E))
    (late : early P) (fit : Fit T P) (run : ∀ i : Fin P.length, Loose G ws (ws i) P[i]) : Runs G P ws := by
  suffices ∀ t ∈ P, Owed ws t from fun i => ⟨(fit i).1, (run i).runs (this _ (List.getElem_mem i.2))⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, ((inputs >>= f) 0).2 = (inputs 0).2 ++ Q := ⟨_, rfl⟩
  rw [hQ] at hP
  subst hP
  have held : Held ⟨G, E, ws⟩ 0 ((inputs 0).2 ++ Q) := fun i => by
    simpa only [zero_add, Fin.getElem_fin, List.getElem_map] using run ⟨i, i.2.trans_eq (List.length_map _).symm⟩
  rw [early, List.map_append, List.drop_left' (List.length_map _), List.all_eq_true] at late
  rw [List.map_append]
  refine List.forall_mem_append.2 ⟨List.forall_mem_map.2 (pays_inputs 0 held.append.1).1, fun t ht => ?_⟩
  have := late t ht
  cases t <;> trivial
theorem tight_run (C α G) : let P := program C α; let O := outputs
    ∃ ws, Runs G P ws ∧ ((∀ g < 2, Final P ws (O.x g) true) ∧ (∀ k, Final P ws (O.u k) false ∧ Final P ws (O.heads k) false) ∧
      Final P ws O.holder false) ∧ ∀ i : Fin P.length, Extra ws (ws i) P[i] :=
  have ⟨fit, last, late, _⟩ := checked C α
  (tight_loose G fit).imp fun _ h => ⟨runs_of_loose ⟨C, α⟩ _ rfl late fit fun i => (h i).1.1, finals_of (fun i => (h i).2) last,
    fun i => (h i).1.2⟩
end Graupel.Proof.Passes
