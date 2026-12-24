import Refine.RangeKeys.Proof.Blames
import Refine.RangeKeys.Proof.Honest.Decodes
import Refine.RangeKeys.Proof.Lives
/-! # The premises on blame can be met, and decoding alone can name a true dealer -/
noncomputable section
namespace Refine.RangeKeys.Bridge
open Common Rust Spec Classical Polynomial

/-- Party 1 of four sends a vector that begins with 1, and the others send zeros. -/
def lie (n l : ℕ) : Vals := (if l = 1 then 1 else 0) :: List.replicate n 0
def lies (n : ℕ) : List Bytes := Honest.fill Witness.grp [1, 2, 3, 4] fun l => pack (lie n l)
theorem lies_read (n : ℕ) : vectors Witness.grp (lies n) (n + 1) = ([1, 2, 3, 4], [1, 2, 3, 4].map (lie n)) :=
  Honest.vectors_fill (r := lie n) ⟨by decide, by decide⟩ (Nat.succ_pos _) fun _ => by simp [lie]
theorem at_zeros (n l : ℕ) : valuesAt 0 (n + 1) l = 0 :: List.replicate n 0 := by simp [valuesAt, List.replicate_succ, List.map_const']
theorem lies_beside (n : ℕ) : Beside Witness.grp (lies n) (n + 1) 0 {1}ᶜ := by
  simp only [Beside, lies_read, show Witness.grp.f = 1 from rfl, at_zeros]
  exact ⟨by simp, by simp [lie], by simp⟩
/-- Under weights that are all zero nobody is left out, and the first value is 2. -/
theorem lies_pass (n : ℕ) : robust [1, 2, 3, 4] ([1, 2, 3, 4].map (lie n)) 1 (List.replicate (2 * (n + 1)) 0) =
    some (2 :: List.replicate n 0, []) := by
  have in0 : ∀ a : Vals, Spec.inner a (List.replicate (n + 1) 0) = 0 := fun a => Finset.sum_eq_zero fun k _ => by
    have : (List.replicate (n + 1) (0 : Fq))[k]! = 0 := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
    rw [this, mul_zero]
  have s : sift (points [1, 2, 3, 4]) ([1, 2, 3, 4].map (lie n)) 1 (List.replicate (n + 1) 0) [0, 1, 2, 3] = some [0, 1, 2, 3] := by
    rw [sift_finds (small_nodup (by decide) (by decide)) _ 1 _ 0 (by simp) (by decide) (by decide) {0, 1, 2, 3}
      (by simp only [in0, eval_zero, and_true]; decide) (by decide) (by decide)]
    simp only [in0, eval_zero, decide_true, List.filter_true]
  have ht : atZero (points [1, 2]) [lie n 1, lie n 2] 2 = 2 :: List.replicate n 0 := by
    have one : (1 : Fq) - 2 = -1 := by ring
    refine list_ext! (by simp [atZero, lie]) fun k hk => ?_
    have hk : k < n + 1 := by simpa [atZero, lie] using hk
    rw [atZero, show ([lie n 1, lie n 2][0]!).length = n + 1 by simp [lie], blend_get _ _ _ hk]
    rcases k with _ | k
    · simp [lagrange, points, lie, Finset.range_add_one, Finset.erase_insert_of_ne, List.range_succ_eq_map, one]
    · simp [points, lie, Finset.sum_range_succ, show k < n by omega]
  simp only [robust, show (List.range [1, 2, 3, 4].length) = [0, 1, 2, 3] from rfl, List.length_replicate, List.take_replicate,
    List.drop_replicate, show 2 * (n + 1) / 2 = n + 1 by omega, show min (n + 1) (2 * (n + 1)) = n + 1 by omega,
    show 2 * (n + 1) - (n + 1) = n + 1 by omega, s, bind, Option.bind, pure, ← ht]
  rfl
theorem head_byte (a : Fq) (t : Vals) : (cut (seedBytes (a :: t)) 0 51).head? = some (Fin.ofNat 256 a.val) := by
  simp [cut, seedBytes, le_succ]

theorem testNeeded : TestNeeded := by
  let x (S : List ℕ) : Spec.Counted := ⟨⟨⟨1, 0, 0⟩, ⟨0, 0, []⟩, [], [], [], []⟩, [zeros (cmsAt Witness.grp + 64)], S, [], []⟩
  refine ⟨Witness.grp, Witness.grp_ok, ?_, ?_, ?_⟩
  · let O : Oracles := { Witness.quiet with values := fun _ _ _ _ => 1 }
    have s : Seen Witness.grp (lies 33) (33 + 1) 0 {1}ᶜ (own O [] (2 * (33 + 1))) := by
      simp only [Seen, lies_read, show Witness.grp.f = 1 from rfl, at_zeros,
        show own O [] (2 * (33 + 1)) = List.replicate 68 1 by simp [own, vals, O]]
      refine ⟨by simp, fun c hc h1 => ?_⟩
      obtain rfl : c = (1, lie 33 1) := by
        simp only [List.map, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl <;> simp_all
      exact .inl (by simp [Spec.inner, lie, Finset.sum_range_succ])
    refine ⟨O, x [1], [], lies 33, [], 0, {1}ᶜ, lies_beside 33, s, ?_⟩
    rw [(openingsBlame Witness.grp_ok (lies 33) [] (x [1]) [] 0 {1}ᶜ (lies_beside 33)).2.2.1 s]
    rw [show 17 * (Witness.grp.f + 1) = 33 + 1 from rfl, lies_read]; simp
  · let good : Bytes := stem [] 1 0 (cut (seedBytes (0 :: List.replicate 33 0)) 0 51)
    let O : Oracles := { Witness.quiet with values := fun _ _ _ _ => 0, gq := fun _ y => if y = good then (0, 0) else (fun _ => 1, 0) }
    have cm : (x [1]).cm Witness.grp 1 0 = zeros 64 := by simp only [Counted.cm, x]; exact Witness.cut_zeros (by omega)
    have z64 : List.ofFn (0 : Dig) = zeros 64 := by decide
    have o64 : List.ofFn (fun _ => 1 : Dig) ≠ zeros 64 := by decide
    have fo : ∀ y, (x [1]).falseOpening O Witness.grp [(1, 0)] y = if stem [] 1 0 (cut y 0 51) = good then none else some 1 := fun y => by
      simp only [Counted.falseOpening, List.zipIdx, List.find?, cm, show (x [1]).opened.sid = [] from rfl,
        show (x [1]).opened.shape.keyLots = 1 from rfl, Nat.mul_zero, Nat.lt_one_iff, if_true, commitKey, O]
      split_ifs
      · simp only [z64, ne_eq, not_true_eq_false, decide_false, Option.map_none]
      · simp only [ne_eq, o64.symm, not_false_eq_true, decide_true, Option.map_some]
    refine ⟨O, x [1], [(1, 0)], lies 33, [], 0, {1}ᶜ, 2 :: List.replicate 33 0, 1, lies_beside 33, ?_, ?_, ?_⟩
    · show robust (vectors _ _ (33 + 1)).1 (vectors _ _ (33 + 1)).2 1 (own O [] (2 * (33 + 1))) = _
      rw [lies_read, show own O [] (2 * (33 + 1)) = List.replicate (2 * (33 + 1)) 0 by simp [own, vals, O], lies_pass]
    · rw [fo, if_neg fun c => ?_]
      have c := congrArg List.head? (List.append_cancel_left c)
      rw [head_byte, head_byte] at c
      revert c; decide
    · show Counted.falseOpening _ _ _ _ (seedBytes (valuesAt 0 (33 + 1) 0)) = _
      rw [at_zeros, fo, if_pos rfl]
  · let O : Oracles := { Witness.quiet with values := fun _ _ _ _ => 0 }
    have pass : ∀ i v, (x [2, 3]).Passes O Witness.grp i v ↔ v = [0, 0] := fun i v => by
      have sp : (sort O Witness.grp (x [2, 3]).opened.shape (x [2, 3]).deal i).spare = [] := by
        simp only [sort, show (x [2, 3]).opened.shape.keyLots = 1 from rfl, show (x [2, 3]).opened.shape.spareNonces = 0 from rfl,
          Nat.mod_one, List.take_zero, List.append_nil]
        decide
      simp only [Counted.Passes, spotValues, sp, score, List.length_nil, Finset.range_zero, Finset.sum_empty, List.flatMap_nil,
        List.nil_append, List.not_mem_nil, false_imp_iff, implies_true, true_and]
      exact eq_comm
    have two : (2 : Fq) ≠ 0 := by decide
    refine ⟨O, x [2, 3], lies 3, [], 0, {1}ᶜ, 2 :: List.replicate 3 0, 2, by simp [x], by simp, lies_beside 3, ?_, ?_, ?_⟩
    · show robust (vectors _ _ (3 + 1)).1 (vectors _ _ (3 + 1)).2 1 ((own O [] (2 * (3 + 1) + 4)).take (2 * (3 + 1))) = _
      rw [lies_read, show (own O [] (2 * (3 + 1) + 4)).take (2 * (3 + 1)) = List.replicate (2 * (3 + 1)) 0 by simp [own, vals, O],
        lies_pass]
    · beta_reduce
      rw [pass]; simp [x, cut, Shape.spares, two]
    · show Counted.Passes _ _ _ _ (cut (valuesAt 0 (3 + 1) 0) _ _)
      rw [pass, at_zeros]; simp [x, cut, Shape.spares]

end Refine.RangeKeys.Bridge
