import Refine.GlazeLasting.Proof.Matrix.Kept
/-! # One block of four streams -/
noncomputable section
namespace Refine.GlazeLasting.Matrix
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar glaze_lasting Classical Finset
open Glaze (Flow Runs loop_div)
open moulin_core (Xof wordOfFour)

theorem half_word (F : Flow) (i b : ℕ) (hb : b < 2) : Xof.lead (Xof.past F i) 8 / 2 ^ (32 * b) % 2 ^ 32 = number (Mldsa.read F (i + 4 * b) 4) := by
  have lt (k) : (F k).val < 256 := (F k).isLt
  have := lt i; have := lt (i + 1); have := lt (i + 2); have := lt (i + 3); have := lt (i + 4); have := lt (i + 5); have := lt (i + 6); have := lt (i + 7)
  obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  all_goals
    simp only [Xof.lead, Xof.past, sum_range_succ, range_zero, sum_empty, Mldsa.read, List.ofFn_succ, List.ofFn_zero, number, List.map_cons, List.map_nil,
      Nat.ofDigits_cons, Nat.ofDigits_nil, Fin.val_zero, Fin.val_succ, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul, Nat.add_zero, Nat.zero_add]
    omega
theorem lead_lt (F : Flow) : Xof.lead F 8 < 2 ^ 64 := by
  have lt (k) : (F k).val < 256 := (F k).isLt
  have := lt 0; have := lt 1; have := lt 2; have := lt 3; have := lt 4; have := lt 5; have := lt 6; have := lt 7
  simp only [Xof.lead, sum_range_succ, range_zero, sum_empty]; omega
/-- Four rows from r on hold what the first T l words of their streams give, and the rows before r are those of g₀. -/
structure Filled (n r : ℕ) (f : ℕ → Flow) (g₀ : List I16) (T : ℕ → ℕ) (g : List I16) (filled : Std.Array Usize 4#usize) (left : Usize) : Prop where
  len : g.length = n * 48
  count : ∀ l < 4, filled.val[l]!.val = min n (kept (f l) (T l)).length
  vals : ∀ l < 4, ∀ c < n, c < (kept (f l) (T l)).length → g[n * (r + l) + c]!.val = (kept (f l) (T l))[c]!
  left : left.val + (filled.val[0]!.val + filled.val[1]!.val + filled.val[2]!.val + filled.val[3]!.val) = 4 * n
  rest : ∀ i < n * r, g[i]! = g₀[i]!
/-- The words of lane l before the turn x. -/
def seen (x l : ℕ) : ℕ := 2 * (x / 8) + min 2 (x % 8 - 2 * l)
theorem batch {n r : Usize} {st : alloc.vec.Vec U16} (hs : Starts st.val) (hn : n.val ≤ 16384) (hr : r.val + 4 ≤ 48) {f g₀ k g filled left}
    (words : Std.Array U64 68#usize) (hw : ∀ j < 68, words.val[j]!.val = wordOfFour (fun l => Xof.past (f l) (136 * k)) j)
    (h : Filled n.val r.val f g₀ (fun _ => 34 * k) g.val filled left) (e : Usize) (he : e.val = 136) :
    matrix.Matrix.read_loop0_loop0_loop0 ⟨0#usize, e⟩ n st g words r filled left ⦃ y => Filled n.val r.val f g₀ (fun _ => 34 * (k + 1)) y.1.val y.2.1 y.2.2 ⦄ := by
  have := usize_big
  unfold matrix.Matrix.read_loop0_loop0_loop0
  refine index_loop _ (fun x (s : alloc.vec.Vec I16 × Std.Array Usize 4#usize × Usize) => Filled n.val r.val f g₀ (fun l => 34 * k + seen x l) s.1.val s.2.1 s.2.2)
    _ _ _ _ (by simp) (by simpa [seen] using h) ?_ ?_
  · intro x it it' ⟨g, filled, left⟩ hx e' I
    dsimp only at I
    simp only [matrix.Matrix.read_loop0_loop0_loop0.body, e', bind_tc_ok, lift]
    step as ⟨j, hj⟩
    step as ⟨lane, hl⟩
    step as ⟨j', hj'⟩
    step as ⟨w, ew⟩
    step as ⟨b, hb⟩
    step as ⟨sh, hsh⟩
    step as ⟨u, hu⟩
    have l4 : lane.val < 4 := by omega
    have here : seen (x.val + 1) lane.val = seen x.val lane.val + 1 := by unfold seen; omega
    have other l (h : l < 4) (c : l ≠ lane.val) : seen (x.val + 1) l = seen x.val l := by unfold seen; omega
    have word : (UScalar.cast .U32 u).val = number (Mldsa.read (f lane.val) (4 * (34 * k + seen x.val lane.val)) 4) := by
      have := hw j'.val (by omega)
      rw [getElem!_pos words.val _ (by simp; omega), ← ew, wordOfFour, show Xof.past (Xof.past (f (j'.val % 4)) (136 * k)) (8 * (j'.val / 4)) =
        Xof.past (f lane.val) (136 * k + 8 * (j'.val / 4)) by funext i; simp only [Xof.past, Nat.add_assoc]; congr 1; omega] at this
      rw [UScalar.cast_val_eq, hu, Nat.shiftRight_eq_div_pow, this, hsh]
      exact (half_word _ _ _ (by omega)).trans (by congr 2; unfold seen; omega)
    step with value_spec _ st.deref (by simpa using hs) as ⟨o, ho⟩
    have next : kept (f lane.val) (34 * k + seen (x.val + 1) lane.val) = kept (f lane.val) (34 * k + seen x.val lane.val) ++ (o.map (·.val)).toList := by
      rw [here, ← Nat.add_assoc, kept_succ, cand, ← word, ho]
    have c0 := I.count _ l4
    have same (q : o = none ∨ n.val ≤ (kept (f lane.val) (34 * k + seen x.val lane.val)).length) :
        Filled n.val r.val f g₀ (fun l => 34 * k + seen (x.val + 1) l) g.val filled left := by
      refine ⟨I.len, fun l h => ?_, fun l h c c1 c2 => ?_, I.left, I.rest⟩ <;> by_cases c : l = lane.val
      · rw [c, c0, next]; rcases q with rfl | q <;> simp <;> omega
      · rw [other l h c]; exact I.count l h
      · subst c
        have c3 : c < (kept (f lane.val) (34 * k + seen x.val lane.val)).length := by rw [next] at c2; rcases q with rfl | q; simpa using c2; omega
        rw [I.vals _ h c c1 c3, getElem!_pos _ c c3, getElem!_pos _ c c2]; simp only [next]; rw [List.getElem_append_left c3]
      · rw [other l h c] at c2 ⊢; exact I.vals l h _ c1 c2
    cases o with
    | none => exact (spec_ok _).2 ⟨_, rfl, same (.inl rfl)⟩
    | some v =>
      dsimp only
      step as ⟨a, ha⟩
      rw [getElem!_pos filled.val _ (by simp; omega), ← ha] at c0
      split
      swap
      · exact (spec_ok _).2 ⟨_, rfl, same (.inr (by scalar_tac))⟩
      next lt =>
      have lt : a.val < n.val := lt
      have b1 : n.val * (r.val + lane.val + 1) ≤ n.val * 48 := Nat.mul_le_mul_left _ (by omega)
      have b2 : n.val * r.val ≤ n.val * (r.val + lane.val) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at b1
      have := I.len; have sum := I.left
      step as ⟨p, hp⟩
      step as ⟨q, hq⟩
      rw [hp] at hq
      step as ⟨a', ha'⟩
      rw [← ha] at ha'; subst ha'
      step as ⟨i, hi⟩
      step as ⟨_, back, _, hback⟩
      step as ⟨a'', ha''⟩
      rw [← ha] at ha''; subst ha''
      step as ⟨s, es⟩
      step as ⟨fl, efl⟩
      have get l : fl.val[l]! = if l = lane.val then s else filled.val[l]! := by rw [efl, Array.set_val_eq, set_get _ _ _ (by simp; omega)]
      have fa : filled.val[lane.val]! = a'' := by rw [getElem!_pos filled.val _ (by simp; omega), ← ha]
      have pos : 1 ≤ left.val := by
        have := I.count 0 (by omega); have := I.count 1 (by omega); have := I.count 2 (by omega); have := I.count 3 (by omega)
        obtain q | q | q | q : lane.val = 0 ∨ lane.val = 1 ∨ lane.val = 2 ∨ lane.val = 3 := by omega
        all_goals rw [q] at fa; rw [fa] at sum; omega
      step as ⟨lf, hlf⟩
      subst hback
      have len : (kept (f lane.val) (34 * k + seen x.val lane.val)).length = a''.val := by omega
      refine ⟨_, rfl, by simpa using I.len, fun l h => ?_, fun l h c c1 c2 => ?_, ?_, fun y hy => ?_⟩
      · rw [get]; split
        · next c => rw [c, next]; simp; omega
        · next c => rw [other l h c]; exact I.count l h
      · simp only [alloc.vec.Vec.set_val_eq]
        rw [set_get _ _ _ (by omega)]
        by_cases c' : l = lane.val
        · subst c'
          rw [next] at c2 ⊢
          split
          · rw [show c = (kept (f lane.val) (34 * k + seen x.val lane.val)).length by omega]; simp
          · have c3 : c < (kept (f lane.val) (34 * k + seen x.val lane.val)).length := by simp at c2; omega
            rw [I.vals _ h c c1 c3, getElem!_pos _ c c3, getElem!_pos _ c c2, List.getElem_append_left c3]
        · rw [other l h c'] at c2 ⊢
          rw [if_neg, I.vals l h _ c1 c2]
          rcases Nat.lt_or_gt_of_ne c' with o | o
          · have : n.val * (r.val + l + 1) ≤ n.val * (r.val + lane.val) := Nat.mul_le_mul_left _ (by omega)
            rw [Nat.mul_succ] at this; omega
          · have : n.val * (r.val + lane.val + 1) ≤ n.val * (r.val + l) := Nat.mul_le_mul_left _ (by omega)
            rw [Nat.mul_succ] at this; omega
      · simp only [get]
        obtain q | q | q | q : lane.val = 0 ∨ lane.val = 1 ∨ lane.val = 2 ∨ lane.val = 3 := by omega
        all_goals rw [q] at fa; rw [fa] at sum; simp only [q, Nat.reduceEqDiff, ↓reduceIte]; omega
      · simp only [alloc.vec.Vec.set_val_eq]
        rw [set_get _ _ _ (by omega), if_neg (by omega), I.rest y hy]
  · intro it it' ⟨g, filled, left⟩ e' I
    simp only [matrix.Matrix.read_loop0_loop0_loop0.body, e', bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [he] at I
    have : (fun l => 34 * k + seen 136 l) = fun _ => 34 * (k + 1) := by funext l; unfold seen; omega
    rwa [this] at I

end Refine.GlazeLasting.Matrix
