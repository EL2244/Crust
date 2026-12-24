import NistP.Small.Aeneas.Extra.Some
/-! # What multiples writes is what verify_multiples takes -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp
variable {C : Curve} {K : Kit C} {L : Usize}

theorem pairs_inj {n} (pos : 0 < n) : ∀ {a b : List (Bytes × Bytes)}, (∀ x ∈ a, x.1.length = n ∧ x.2.length = n) → (∀ x ∈ b, x.1.length = n ∧ x.2.length = n) →
    a.flatMap (fun x => x.1 ++ x.2) = b.flatMap (fun x => x.1 ++ x.2) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: _, _, h, e | y :: _, [], h, _, e => by
    have a := congrArg List.length e; have b := h y (.head _)
    simp only [List.flatMap_nil, List.flatMap_cons, List.length_append, List.length_nil] at a; omega
  | x :: a, y :: b, g, h, e => by
    simp only [List.flatMap_cons, List.append_assoc, List.forall_mem_cons] at g h e
    obtain ⟨p, e⟩ := List.append_inj e (g.1.1.trans h.1.1.symm)
    obtain ⟨q, e⟩ := List.append_inj e (g.1.2.trans h.1.2.symm)
    rw [Prod.ext p q, pairs_inj pos g.2 h.2 e]

theorem halves_flat (l : List (curve.Point L)) : bl (flat (flat l)) = (l.map fun x => (half x 0, half x 1)).flatMap fun x => x.1 ++ x.2 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨a, b, e⟩ : ∃ a b, x.val = [a, b] := List.length_eq_two.1 x.property
    rw [List.map_cons, List.flatMap_cons, ← ih]
    simp [flat, bl, half, e]

/-- STATUS: under the points that multiples has written for a key, verify_multiples passes the valid signatures of that key and no others. -/
theorem multiples_verify {e : curve.public.Extra L} (x : Extended K e) (r : Replies (C := C) e) {w w' out m point} (ok : curve.public.Extra.multiples e w out point = .ok (.Ok (), w', m)) :
    ∃ P, Names C (half point 0) (half point 1) P ∧ ∀ w h rs, curve.public.Extra.verify_multiples e w m h rs ⦃ y => y.1 = .Ok () ↔ Valid C P (bl h.val) (half rs 0) (half rs 1) ⦄ := by
  have a := r.multiplies.multiples w out point
  rw [ok, spec_ok] at a
  split at a <;> rename_i n; swap; · cases a.1
  simp only [Extra.Answer] at a
  split at a; swap; · simp [status, refusal] at a
  obtain ⟨P, u, v, N, aff, q⟩ := a
  have s := x.curve.size
  have pos : 0 < C.bytes := by have := C.bits_le; have := C.bits_large; omega
  have hm : halvesOf m = (half point 0, half point 1) :: (List.range' 1 (out.length - 1)).map fun j => (beBytes C.bytes (u j).val, beBytes C.bytes (v j).val) :=
    pairs_inj pos (List.forall_mem_map.2 fun y _ => s ▸ ⟨half_length y (by decide), half_length y (by decide)⟩) (List.forall_mem_cons.2 ⟨s ▸ ⟨half_length point (by decide), half_length point (by decide)⟩, List.forall_mem_map.2 fun _ _ => by simp⟩)
      (by rw [halvesOf, ← halves_flat, shown_inj (List.cons.inj q).2]; simp [Extra.written, List.flatMap_map])
  have len : m.length = out.length := by
    have := congrArg List.length hm
    simp only [halvesOf, List.length_map, List.length_cons, List.length_range'] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at n; unfold Slice.length at *; omega
  have M : Multiples C ((C.bits + 5) / 6) (halvesOf m) P := fun j hj => by
    have l : (halvesOf m).length = out.length := by simpa [halvesOf] using len
    rw [l]; simp only [hm]
    cases j with
    | zero => simpa using N
    | succ j =>
      have := aff (j + 1) (List.mem_range'_1.2 (by omega))
      have bu := beNat_beBytes ((u (j + 1)).val_lt.trans C.p_lt_bytes); have bv := beNat_beBytes ((v (j + 1)).val_lt.trans C.p_lt_bytes)
      simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range', Nat.one_mul, Nat.add_comm 1 j, Names, bu, bv, ZMod.natCast_zmod_val]
      refine ⟨ZMod.val_lt _, ZMod.val_lt _, ?_⟩
      rwa [← Nat.cast_smul_eq_nsmul C.S, Nat.cast_pow, Nat.cast_ofNat, show (C.bits + 5) / 6 * (6 / out.length) * (j + 1) = Extra.place C.bits out.length (j + 1) by unfold Extra.place; ring]
  refine ⟨P, N, fun w h rs => spec_mono (r.verifies.verify_multiples w m h rs) fun y z => (z fun _ _ => ⟨P, M⟩).trans ⟨fun ⟨_, Q, a, b⟩ => ?_, fun b => ⟨len ▸ n, P, M, b⟩⟩⟩
  have lt : 0 < (halvesOf m).length := by simp [hm]
  have := (a 0 lt).2.2.point_eq (M 0 lt).2.2
  simp only [Nat.mul_zero, pow_zero, one_smul] at this
  exact this ▸ b

end NistP.Small.Aeneas
