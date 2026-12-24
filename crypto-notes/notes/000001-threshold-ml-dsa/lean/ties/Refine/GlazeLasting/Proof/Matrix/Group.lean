import Refine.GlazeLasting.Proof.Matrix.Batch
/-! # Four rows -/
noncomputable section
namespace Refine.GlazeLasting.Matrix
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar glaze_lasting Classical Finset
open Glaze (Flow Runs loop_div)
open moulin_core (Xof wordOfFour)

abbrev State := alloc.vec.Vec I16 × Std.Array U64 68#usize × moulin_core.hash.Four × Std.Array Usize 4#usize × Usize
def After (n r : ℕ) (f : ℕ → Flow) (g₀ : List I16) (k : ℕ) (s : State) : Prop :=
  Filled n r f g₀ (fun _ => 34 * k) s.1.val s.2.2.2.1 s.2.2.2.2 ∧ ∀ l < 4, s.2.2.1.lanes l = Xof.past (f l) (136 * k)
theorem turn {n r : Usize} {st : alloc.vec.Vec U16} (hs : Starts st.val) (hn : n.val ≤ 16384) (hr : r.val + 4 ≤ 48) {f g₀ k} {s : State} (h : After n.val r.val f g₀ k s) :
    matrix.Matrix.read_loop0_loop0.body n st r s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 ⦃ y =>
      if ∀ l < 4, n.val ≤ (kept (f l) (34 * k)).length then y = done (s.1, s.2.1) else ∃ s', y = cont s' ∧ After n.val r.val f g₀ (k + 1) s' ⦄ := by
  obtain ⟨g, words, four, filled, left⟩ := s
  obtain ⟨I, lanes⟩ := h
  dsimp only at I lanes ⊢
  have := I.count 0 (by omega); have := I.count 1 (by omega); have := I.count 2 (by omega); have := I.count 3 (by omega); have := I.left
  unfold matrix.Matrix.read_loop0_loop0.body
  split
  swap
  · next c =>
    have : left.val = 0 := by scalar_tac
    rw [spec_ok, if_pos fun l h => by obtain rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
                                      all_goals omega]
  next c =>
  have c : 0 < left.val := c
  have no : ¬ ∀ l < 4, n.val ≤ (kept (f l) (34 * k)).length := fun h => by
    have := h 0 (by omega); have := h 1 (by omega); have := h 2 (by omega); have := h 3 (by omega); omega
  simp only [if_neg no]
  step as ⟨s, back, hs', hb⟩
  have ls : s.val.length = 68 := by rw [hs']; exact words.property
  simp only [moulin_core.hash.Four.words, bind_tc_ok, lift, ls]
  generalize hy : Slice.from _ _ = y
  have ey : y.val = s.val.mapIdx fun j x => if j < 4 * (68 / 4) then ⟨BitVec.ofNat 64 (wordOfFour four.lanes j)⟩ else x := by rw [← hy]; simp
  have by' : (back y).val = y.val := by rw [hb]; simp [ey, ls]
  step as ⟨e, he⟩
  step with batch hs hn hr (back y) (fun j hj => by
    rw [by', ey, getElem!_pos _ j (by simp; omega), List.getElem_mapIdx, if_pos (by omega), wordOfFour, wordOfFour, lanes _ (by omega)]
    show (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lead_lt _)]) I e (by rw [he]; simp) as ⟨g', f', l', h'⟩
  exact ⟨_, rfl, h', fun l h => by funext i; simp only [lanes l h, Xof.past]; congr 1; omega⟩
theorem group {n r : Usize} {st : alloc.vec.Vec U16} (hs : Starts st.val) (hn : n.val ≤ 16384) (hr : r.val + 4 ≤ 48) {f g₀} {s : State} (h : After n.val r.val f g₀ 0 s) :
    Runs (matrix.Matrix.read_loop0_loop0 n st s.1 s.2.1 r s.2.2.1 s.2.2.2.1 s.2.2.2.2) (if ∀ l < 4, (drawn (f l) n.val).isSome then some () else none) fun y _ =>
      y.1.val.length = n.val * 48 ∧ (∀ i < n.val * r.val, y.1.val[i]! = g₀[i]!) ∧
        ∀ l < 4, ∀ c < n.val, y.1.val[n.val * (r.val + l) + c]!.val = ((drawn (f l) n.val).getD [])[c]! := by
  unfold matrix.Matrix.read_loop0_loop0
  split
  · next all =>
    obtain ⟨K, hK⟩ : ∃ K, ∀ l < 4, n.val ≤ (kept (f l) (34 * K)).length := by
      choose T hT using fun l h => kept_of_row (all l h)
      refine ⟨T 0 (by omega) + T 1 (by omega) + T 2 (by omega) + T 3 (by omega), fun l h => (hT l h).trans (kept_mono _ ?_)⟩
      obtain rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
      all_goals omega
    have key : ∀ d k s, k + d = K → After n.val r.val f g₀ k s → loop (fun (g1, words1, four1, filled1, left1) =>
        matrix.Matrix.read_loop0_loop0.body n st r g1 words1 four1 filled1 left1) s ⦃ y => y.1.val.length = n.val * 48 ∧ (∀ i < n.val * r.val, y.1.val[i]! = g₀[i]!) ∧
        ∀ l < 4, ∀ c < n.val, y.1.val[n.val * (r.val + l) + c]!.val = ((drawn (f l) n.val).getD [])[c]! ⦄ := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro k s e a
        rw [Glaze.loop_turn]
        refine spec_bind (turn hs hn hr a) fun y hy => ?_
        split at hy
        · next c =>
          subst hy
          refine (spec_ok _).2 ⟨a.1.len, a.1.rest, fun l h x hx => ?_⟩
          have := c l h
          rw [a.1.vals l h x hx (by omega), row_kept _ _ this, Option.getD_some, getElem!_pos _ x (by omega), getElem!_pos _ x (by simp; omega), List.getElem_take]
        · next c =>
          obtain ⟨s', rfl, a'⟩ := hy
          have : d ≠ 0 := fun z => c (by rw [show k = K by omega]; exact hK)
          exact ih (d - 1) (by omega) (k + 1) s' (by omega) a'
    exact key K 0 s (by omega) h
  · next some =>
    refine loop_div _ (fun s => ∃ k, After n.val r.val f g₀ k s) ?_ s ⟨0, h⟩
    rintro s ⟨k, a⟩
    refine spec_mono (turn hs hn hr a) fun y hy => ?_
    rw [if_neg fun c => some fun l h => by rw [row_kept _ _ (c l h)]; rfl] at hy
    obtain ⟨s', e, a'⟩ := hy
    exact ⟨s', e, k + 1, a'⟩

end Refine.GlazeLasting.Matrix
