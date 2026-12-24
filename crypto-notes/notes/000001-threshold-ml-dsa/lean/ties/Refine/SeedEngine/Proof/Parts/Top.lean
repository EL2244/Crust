import Refine.SeedEngine.Statement.Parts
import Refine.SeedEngine.Proof.Terms.Form
/-! # Greatest rounds, wire by wire -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
namespace Parts

/-- The greatest round that l lists for wire w. -/
def top (l : List (ℕ × ℕ)) (w : ℕ) : ℕ := ((l.filter (·.1 = w)).map (·.2)).foldr max 0
theorem top_cons (r : ℕ × ℕ) (l w) : top (r :: l) w = if r.1 = w then max r.2 (top l w) else top l w := by
  by_cases c : r.1 = w <;> simp [top, c]
theorem top_concat (l : List (ℕ × ℕ)) (r w) : top (l ++ [r]) w = if r.1 = w then max (top l w) r.2 else top l w := by
  induction l with
  | nil => rw [List.nil_append, top_cons]; simp [top]
  | cons a l ih => rw [List.cons_append, top_cons, top_cons, ih]; split <;> split <;> omega
theorem le_top {l : List (ℕ × ℕ)} {w r} (h : (w, r) ∈ l) : r ≤ top l w := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [top_cons]
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := ih h; split <;> omega
theorem top_mem (l : List (ℕ × ℕ)) (w) : top l w = 0 ∨ (w, top l w) ∈ l := by
  induction l with
  | nil => exact .inl rfl
  | cons a l ih =>
    rw [top_cons]
    split
    · rename_i c
      rcases le_total a.2 (top l w) with d | d
      · rw [max_eq_right d]
        exact ih.imp_right (List.mem_cons_of_mem _)
      · rw [max_eq_left d, ← c]; exact .inr List.mem_cons_self
    · exact ih.imp_right (List.mem_cons_of_mem _)

/-- The words hold the greatest rounds that l lists for n wires. -/
def Up (n : ℕ) (l : List (ℕ × ℕ)) (a : List Usize) : Prop := nats a = (List.range n).map (top l)
theorem Up.length {n l a} (h : Up n l a) : a.length = n := by simpa using congrArg List.length h
theorem up_zero (n : ℕ) : Up n [] (List.replicate n 0#usize) := by
  rw [Up, show top [] = fun _ => 0 from rfl]; simp [nats, List.map_const']
theorem Up.raise {n l a a'} (h : Up n l a) {w r : ℕ} (hw : w < a.length) (e : nats a' = (nats a).set w (max a[w].val r)) :
    Up n (l ++ [(w, r)]) a' := by
  have hl := h.length
  have : a[w].val = top l w := by simpa [nats, List.getElem?_eq_getElem hw, hl ▸ hw] using congrArg (·[w]?) h
  rw [Up, e, h, this]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_set, List.getElem_map, List.getElem_range, top_concat]
  split
  · subst i; rfl
  · rfl

/-- A loop that raises the rounds for each item in turn. -/
theorem up_loop {σ β T : Type} {n : ℕ} (val : σ → List Usize) (fin : σ → β) (items : List T) (g : T → List (ℕ × ℕ))
    (body : Span × σ → Result (ControlFlow (Span × σ) β)) (b : Usize) (s : σ) {l} (hb : b.val = items.length) (h : Up n l (val s))
    (hs : ∀ (i : Usize) it it' x l' (hi : i.val < items.length), nextOf it = ok (some i, it') → Up n l' (val x) →
      body (it, x) ⦃ r => ∃ y, r = .cont (it', y) ∧ Up n (l' ++ g items[i.val]) (val y) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done (fin x) ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => ∃ y, r = fin y ∧ Up n (l ++ items.flatMap g) (val y) ⦄ := by
  refine index_loop body (fun k x => Up n (l ++ (items.take k).flatMap g) (val x)) _ _ b s (by simp) (by simpa using h) ?_ ?_
  · intro i it it' x hi e p
    refine spec_mono (hs i it it' x _ (hb ▸ hi) e p) ?_
    rintro _ ⟨y, rfl, q⟩
    refine ⟨y, rfl, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem (hb ▸ hi), List.flatMap_append, ← List.append_assoc]
    simpa using q
  · intro it it' x e p
    exact spec_mono (hd it it' x e) fun _ r => ⟨_, r, x, rfl, by simpa [hb] using p⟩

end Parts

/-- Each reader comes no later than the last read. -/
theorem le_lastRead {P : Plan} {w r : ℕ} (h : (w, r) ∈ readers P) : r ≤ lastRead P w := Parts.le_top h

end Refine.SeedEngine.Batch.Proof
