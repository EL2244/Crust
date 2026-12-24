import BlindLogExtraction
open Finset Classical
namespace Blind
set_option autoImplicit false
/-! Read as a program on logged values, and its link to the offsets that blind counts. -/

/-- One line of Read. A draw shows a spot and a set of logged values, and vote turns a spot and a
value into a vote. k is the room left for values, S holds the spots used and V the votes so far. -/
noncomputable def readLine {K : Type} (vote : K → K → K) :
    ℕ → Finset K → Finset K → List (K × Finset K) → Option K
  | _, _, _, [] => none
  | k, S, V, (x, ws) :: l =>
    if ws.card = 0 then readLine vote k S V l
    else if k < ws.card ∨ x ∈ S then none
    else if h : ∃ w ∈ ws, vote x w ∈ V then some (vote x h.choose)
    else readLine vote (k - ws.card) (insert x S) (ws.image (vote x) ∪ V) l

section line
variable {D K : Type} [Field K] (pl : D → K) (vals : D → Finset K) (tv : K → K)

/-- The errors of the values of a draw, against the true value tv at its spot. -/
noncomputable def errsOf (d : D) : Finset K := (vals d).image fun w => w - tv (pl d)

theorem readLine_aux (vote : K → K → K) (i : ℕ) (x0 c : K)
    (hv : ∀ x e, x ≠ x0 → vote x (tv x + e) = c + e / (x - x0) ^ i)
    (k : ℕ) (S : Finset K) (P : Finset (K × K)) (l : List D) (h0 : x0 ∈ S)
    (h : endsTrue (fun d => (vals d).card) pl (errsOf pl vals tv) i x0 k S P l) :
    readLine vote k S (P.image fun p => c + p.2 / (p.1 - x0) ^ i) (l.map fun d => (pl d, vals d))
      = some c := by
  induction l generalizing k S P with
  | nil => exact h.elim
  | cons d l ih =>
    simp only [endsTrue] at h
    simp only [List.map_cons, readLine]
    by_cases a : (vals d).card = 0
    · rw [if_pos a] at h ⊢; exact ih k S P h0 h
    rw [if_neg a] at h ⊢
    by_cases b : k < (vals d).card ∨ pl d ∈ S
    · rw [if_pos b] at h; exact h.elim
    rw [if_neg b] at h ⊢
    have dx : pl d ≠ x0 := fun q => b (Or.inr (q ▸ h0))
    have hw : ∀ w, vote (pl d) w = c + (w - tv (pl d)) / (pl d - x0) ^ i := fun w => by
      rw [← hv _ _ dx]; congr 1; ring
    have key : ∀ w, w ∈ vals d → (vote (pl d) w ∈ (P.image fun p => c + p.2 / (p.1 - x0) ^ i) ↔
        Meet pl (errsOf pl vals tv) i x0 P d (w - tv (pl d))) := fun w m => by
      rw [hw, Finset.mem_image]
      constructor
      · rintro ⟨p, hp, e⟩
        exact ⟨Finset.mem_image.2 ⟨w, m, rfl⟩, p, hp, (add_left_cancel e).symm⟩
      · rintro ⟨_, p, hp, e⟩
        exact ⟨p, hp, by rw [e]⟩
    by_cases m : ∃ e, Meet pl (errsOf pl vals tv) i x0 P d e
    · rw [if_pos m] at h
      obtain ⟨e, he⟩ := m
      obtain ⟨w, hw', rfl⟩ := Finset.mem_image.1 he.1
      have ex : ∃ w ∈ vals d, vote (pl d) w ∈ (P.image fun p => c + p.2 / (p.1 - x0) ^ i) :=
        ⟨w, hw', (key w hw').2 he⟩
      rw [dif_pos ex, hw, h _ ((key _ ex.choose_spec.1).1 ex.choose_spec.2)]
      simp
    · rw [if_neg m] at h
      rw [dif_neg fun ⟨w, a, b⟩ => m ⟨_, (key w a).1 b⟩]
      have := ih _ _ _ (Finset.mem_insert_of_mem h0) h
      rw [Finset.image_union] at this
      convert this using 3
      simp only [prs, errsOf, Finset.image_image]
      exact Finset.image_congr fun w _ => hw w

/-- A line that ends truly returns the true entry c. -/
theorem readLine_true (vote : K → K → K) (i : ℕ) (x0 c : K)
    (hv : ∀ x e, x ≠ x0 → vote x (tv x + e) = c + e / (x - x0) ^ i) (nu : ℕ) (l : List D)
    (h : endsTrue (fun d => (vals d).card) pl (errsOf pl vals tv) i x0 nu {x0} ∅ l) :
    readLine vote nu {x0} ∅ (l.map fun d => (pl d, vals d)) = some c := by
  simpa using readLine_aux pl vals tv vote i x0 c hv nu {x0} ∅ l (by simp) h
end line

section matrix
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]

/-- The draws of one line: the spot of the base point, and the spots and values of the draws. -/
abbrev Line (K : Type) := K × List (K × Finset K)

/-- Read in three stages. It sees the value at the base point and the draws of its lines. -/
noncomputable def readMatrix (nu : ℕ) (w0 : K) (t1 : I → Line K) (t2 : J → Line K)
    (t3 : I → J → Line K) (i : I) (j : J) : Option K := do
  let o1 ← readLine (fun x w => (w - w0) / (x - (t1 i).1)) nu {(t1 i).1} ∅ (t1 i).2
  let o2 ← readLine (fun x w => (w - w0) / (x - (t2 j).1)) nu {(t2 j).1} ∅ (t2 j).2
  readLine (fun x w => (w - w0 - (x - (t3 i j).1) * (o1 + o2)) / (x - (t3 i j).1) ^ 2) nu
    {(t3 i j).1} ∅ (t3 i j).2

/-- The line through (a, b) in direction (v, v') ends truly for the matrix W. -/
def LineTrue (nu ex : ℕ) (W : I → J → K) (a v : I → K) (b v' : J → K) (t : Line K) : Prop :=
  endsTrue (fun d : K × Finset K => d.2.card) Prod.fst
    (errsOf Prod.fst Prod.snd fun x =>
      ev W (fun k => a k + (x - t.1) * v k) (fun k => b k + (x - t.1) * v' k))
    ex t.1 nu {t.1} ∅ t.2

/-- From a true value at the base point, lines that end truly in all unit directions return W.
This is the hypothesis hread of blind, for the Read of the page. -/
theorem read_true (nu : ℕ) (W : I → J → K) (a : I → K) (b : J → K)
    (t1 : I → Line K) (t2 : J → Line K) (t3 : I → J → Line K)
    (h1 : ∀ i, LineTrue nu 1 W a (Pi.single i 1) b 0 (t1 i))
    (h2 : ∀ j, LineTrue nu 1 W a 0 b (Pi.single j 1) (t2 j))
    (h3 : ∀ i j, LineTrue nu 2 W a (Pi.single i 1) b (Pi.single j 1) (t3 i j)) (i : I) (j : J) :
    readMatrix nu (ev W a b) t1 t2 t3 i j = some (W i j) := by
  have e1 := readLine_true Prod.fst Prod.snd _ (fun x w => (w - ev W a b) / (x - (t1 i).1)) 1
    (t1 i).1 (∑ j, W i j * b j) (fun x e h => by
      simpa using vote1 W a b i (x - (t1 i).1) e (sub_ne_zero.2 h)) nu _ (h1 i)
  have e2 := readLine_true Prod.fst Prod.snd _ (fun x w => (w - ev W a b) / (x - (t2 j).1)) 1
    (t2 j).1 (∑ i, a i * W i j) (fun x e h => by
      simpa using vote2 W a b j (x - (t2 j).1) e (sub_ne_zero.2 h)) nu _ (h2 j)
  have e3 := readLine_true Prod.fst Prod.snd _ (fun x w => (w - ev W a b - (x - (t3 i j).1) *
      ((∑ j, W i j * b j) + ∑ i, a i * W i j)) / (x - (t3 i j).1) ^ 2) 2
    (t3 i j).1 (W i j) (fun x e h => vote3 W a b i j (x - (t3 i j).1) e (sub_ne_zero.2 h)) nu _
    (h3 i j)
  simp only [Prod.mk.eta, List.map_id'] at e1 e2 e3
  simp [readMatrix, e1, e2, e3]
end matrix

/-- Lies that know the base point win: two values on a line through it, of any slope c, make the
line return c. So errors must not depend on the spot of the base point. -/
theorem aimed_lies {K : Type} [Field K] (x0 w0 c x y : K) (hx : x ≠ x0) (hy : y ≠ x0) (hxy : y ≠ x) :
    readLine (fun x w => (w - w0) / (x - x0)) 2 {x0} ∅
      [(x, {w0 + c * (x - x0)}), (y, {w0 + c * (y - x0)})] = some c := by
  have a : ∀ z, z ≠ x0 → (w0 + c * (z - x0) - w0) / (z - x0) = c := fun z h => by
    have := sub_ne_zero.2 h; field_simp; ring
  have := readLine_true (D := K) id (fun z => {w0 + c * (z - x0)}) (fun z => w0 + c * (z - x0))
    (fun x w => (w - w0) / (x - x0)) 1 x0 c
    (fun z e h => by have := sub_ne_zero.2 h; field_simp; ring) 2 [x, y]
    (by simp [endsTrue, errsOf, Meet, prs, hx, hy, hxy])
  simpa using this

/-- The draws that a line counts, and its three ways to end. -/
theorem line_cases {K : Type} [Field K] (x0 x y : K) (hx : x ≠ x0) (hy : y ≠ x0) (hxy : y ≠ x) :
    let nv := fun d : K × Finset K => d.2.card
    steps nv Prod.fst Prod.snd 1 x0 2 {x0} ∅ [(x, ∅), (x, {0}), (y, {0}), (y, {0})] = 3 ∧
    ¬ endsBad nv Prod.fst Prod.snd 1 x0 2 {x0} ∅ [(x, ∅), (x, {0}), (y, {0})] ∧
    ¬ endsWrong nv Prod.fst Prod.snd 1 x0 2 {x0} ∅ [(x, {0}), (x, {0})] ∧
    endsWrong nv Prod.fst Prod.snd 1 x0 2 {x0} ∅ [(x, {x - x0}), (y, {y - x0})] := by
  have a := sub_ne_zero.2 hx
  have b := sub_ne_zero.2 hy
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [steps, endsBad, endsWrong, Meet, prs, hx, hy, hxy, a, b]
  norm_num

/-- The finder pays for each probe up to the first with an entry, T for the probe and T for each
draw of the extractor on a probe that holds the site. It compares the run with that probe only. -/
theorem finder_cases (T : ℝ) :
    let hit := fun n : ℕ => 2 ≤ n
    pay (NewHit hit) (probe T (fun n => n ≠ 0) fun n => n) 2 [] [0, 1, 3, 1] = T + 2 * T + 4 * T ∧
    pay (NewHit hit) (probe T (fun n => n ≠ 0) fun n => n) 1 [] [0, 1, 3, 1] = 0 ∧
    Differs hit id 2 [0, 3, 2] ∧ ¬ Differs hit id 2 [0, 2, 3] ∧ ¬ Agrees hit id 2 [0, 3, 2] := by
  intro hit
  have f : ∀ (a : List ℕ) (h : ℕ) (b : List ℕ) (m n : ℕ), 2 ≤ m → [0, m, n] = a ++ h :: b →
      (∀ g ∈ a, ¬ hit g) → hit h → h = m := by
    intro a h b m n hm e na hh
    rcases a with _ | ⟨a0, _ | ⟨a1, a⟩⟩ <;> simp_all [hit] <;> omega
  refine ⟨?_, ?_, ⟨le_rfl, [0], 3, [2], rfl, by simp [hit], by simp [hit], by simp⟩, ?_, ?_⟩
  · simp [pay, NewHit, probe, hit]; ring
  · simp [pay, NewHit, hit]
  · rintro ⟨-, a, h, b, e, na, hh, d⟩
    exact d (f a h b 2 3 le_rfl e na hh)
  · intro q
    obtain ⟨a, h, b, e, na, hh, d⟩ := q le_rfl
    have := f a h b 3 2 (by norm_num) e na hh
    simp only [id] at d; omega

/-- A valid item over an invalid child has no derivation, and neither has a valid cycle. -/
theorem comp_cases :
    ¬ Comp (U := Bool) id (fun w v => w = true ∧ v = false) (fun u _ => u = true) true ∧
    ¬ Comp (U := Unit) id (fun _ _ => True) (fun _ _ => True) () := by
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨h, -⟩ := h false ⟨rfl, rfl⟩
    simp at h
  · intro h
    generalize () = u at h
    induction h with
    | mk _ _ ih => exact ih () trivial

#print axioms read_true
#print axioms aimed_lies
end Blind
