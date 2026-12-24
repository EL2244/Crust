import Refine.Mldsa.Proof.EncodeBase
import Fips204.Proof.HintPack
import Fips204.Proof.HintUnpack
/-! # HintBitPack and HintBitUnpack -/
namespace Refine.Mldsa
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa Fips204 Fips204.Keccak Rust

/-- The places of the ones below j. -/
def placesBelow (w : R2) (j : ℕ) : Bytes := ((List.finRange 256).take j).filter fun j => w[j]
theorem placesBelow_le (w : R2) (j : ℕ) : (placesBelow w j).length ≤ (places w).length :=
  ((List.take_sublist j _).filter _).length_le
theorem placesBelow_succ (w : R2) (j : ℕ) (hj : j < 256) :
    placesBelow w (j + 1) = placesBelow w j ++ if w[j] then [⟨j, hj⟩] else [] := by
  rw [placesBelow, List.take_add_one, List.getElem?_eq_getElem (by simpa using hj), List.filter_append]
  simp [placesBelow, List.filter_cons]
theorem placesBelow_all (w : R2) : placesBelow w 256 = places w := by
  rw [placesBelow, List.take_of_length_le (by simp), places]
theorem placesBelow_zero (w : R2) : placesBelow w 0 = [] := rfl
attribute [irreducible] placesBelow

@[step] theorem list_spec (row : Hint) (y : Slice U8) (i n : Usize)
    (hy : i.val + n.val + (places (r2 row)).length ≤ y.val.length) :
    encode.list row y i n ⦃ n' r => Written r.val y.val (i.val + n.val) (places (r2 row)) ∧
      n'.val = n.val + (places (r2 row)).length ⦄ := by
  rw [← placesBelow_all]
  unfold encode.list encode.list_loop
  refine index_loop _ (fun j (s : Slice U8 × Usize) => Written s.1.val y.val (i.val + n.val) (placesBelow (r2 row) j) ∧
    s.2.val = n.val + (placesBelow (r2 row) j).length) _ _ _ _ (by simp) 
    (by rw [show (0#usize).val = 0 from rfl, placesBelow_zero]; exact ⟨Written.nil _ (le_trans (by omega) hy), rfl⟩) ?_ ?_
  · rintro j it it' ⟨s, m⟩ hj e ⟨h1, h2⟩
    have hj : j.val < 256 := hj
    have l := h1.length
    have := placesBelow_le (r2 row) (j.val + 1)
    dsimp only at h1 h2 l
    simp only [encode.list_loop.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    rw [placesBelow_succ _ _ hj, show (r2 row)[j.val] = b by simp [r2, hb]] at this ⊢
    split
    · simp only [‹b = true›, if_true, List.length_append, List.length_singleton] at this ⊢
      step*
      refine ⟨_, rfl, ?_, by scalar_tac⟩
      rw [show (⟨j.val, hj⟩ : Fin 256) = byte i1 from Fin.ext (by simp only [byte_val]; scalar_tac), s_post]
      exact h1.append (written_set _ _ _ (by omega)) (by omega)
    · exact ⟨_, rfl, by simpa using h1, by simpa using h2⟩
  · rintro it it' ⟨s, m⟩ e h
    simp only [encode.list_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

theorem hint_pack_spec (P : Fips204.Params) (h : Slice Hint) (k o : Usize) (y : Slice U8) (i : Usize) (hk : k.val = P.k)
    (ho : o.val = P.omega) (hh : P.k ≤ h.val.length) (hw : weight (v2 h.val P.k) ≤ P.omega)
    (hy : i.val + P.omega + P.k ≤ y.val.length) :
    encode.hint_pack h k o y i ⦃ r => Written r.val y.val i.val (hintBitPack P (v2 h.val P.k)) ⦄ := by
  set H := v2 h.val P.k
  let A (n : ℕ) : Bytes := (H.toList.take n).flatMap places
  let C (n : ℕ) : Bytes := (List.range n).map fun j => .ofNat 256 ((H.toList.take (j + 1)).map (·.count true)).sum
  have le : ∀ n, (A n).length ≤ P.omega := fun n => by
    rw [places_sum]; exact (((List.take_sublist _ _).map _).sum_le_sum fun _ _ => Nat.zero_le _).trans hw
  unfold encode.hint_pack encode.hint_pack_loop0 encode.hint_pack_loop1
  refine spec_bind (write_loop (Vector.replicate P.omega (0 : Fin 256)) ([·]) 1 i.val (fun _ => rfl) _ o ho y (by omega)
    (fun t it it' s ht e hl => ?_) fun it it' s e => ?_) fun y1 h1 => ?_
  · simp only [encode.hint_pack_loop0.body, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, ?_⟩
    rw [Vector.getElem_replicate, one_mul, ← i1_post, s_post]
    exact written_set _ _ _ (by omega)
  · simp [encode.hint_pack_loop0.body, e]
  refine index_loop _ (fun n (s : Slice U8 × Usize) => Written s.1.val y.val i.val
    (A n ++ List.replicate (P.omega - (A n).length) 0 ++ C n) ∧ s.2.val = (A n).length) _ _ _ _ (by simp)
    ⟨by simpa [A, C, List.flatMap_singleton'] using h1, rfl⟩ ?_ ?_
  · rintro n it it' ⟨s, m⟩ hn e ⟨h2, h3⟩
    have hn : n.val < P.k := hk ▸ hn
    have l := h2.length
    have grow : A (n.val + 1) = A n.val ++ places H[n.val] := take_succ_flatMap _ _ _ hn
    have fit := le (n.val + 1)
    rw [grow, List.length_append] at fit
    dsimp only at h2 h3 l
    simp only [encode.hint_pack_loop1.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    have row : H[n.val] = r2 a := by rw [ha, ← getElem!_pos h.val _ (by omega)]; simp [H, v2]
    rw [row] at grow fit
    step as ⟨m', s', h4, h5⟩
    have l' := h4.length
    step*
    refine ⟨_, rfl, ?_, show m'.val = _ by rw [grow, List.length_append]; omega⟩
    rw [show P.omega - (A n.val).length = (places (r2 a)).length + (P.omega - (A (n.val + 1)).length) by
      rw [grow, List.length_append]; omega, List.replicate_add, ← List.append_assoc, List.append_assoc _ _ (C _)] at h2
    have h6 := (h2.inside h4 (by omega) (by simp)).append (written_set s' i2 i3 (by omega)) (by
      simp only [List.length_append, List.length_replicate, grow, C, List.length_map, List.length_range]; omega)
    have : byte i3 = .ofNat 256 ((H.toList.take (n.val + 1)).map (·.count true)).sum := by
      rw [← places_sum]
      change _ = Fin.ofNat 256 (A _).length
      rw [grow, List.length_append, ← h3, ← h5]
      exact Fin.ext (by simp only [byte_val, Fin.val_ofNat]; scalar_tac)
    rw [s_post]
    simpa only [this, ← grow, C, List.range_succ, List.map_append, List.map_singleton, List.append_assoc] using h6
  · rintro it it' ⟨s, m⟩ e ⟨h2, -⟩
    simp only [encode.hint_pack_loop1.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rw [hintBitPack_eq H hw]
    simpa only [A, C, hk, List.take_of_length_le (l := H.toList) (i := P.k) (by simp), places_sum] using h2
theorem getD_bytes (y : List U8) (j : ℕ) (h : j < y.length) : (bytes y).getD j 0 = byte y[j] := by
  simp [bytes, h]

@[step] theorem mark_spec (y : Slice U8) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ y.val.length) :
    encode.mark y a b ⦃ row rise =>
      (rise = true ↔ ∀ j, a.val < j → j < b.val → ((bytes y.val).getD (j - 1) 0).val < ((bytes y.val).getD j 0).val) ∧
      ∀ c : Fin 256, ((r2 row)[c] = true ↔ ∃ j, a.val ≤ j ∧ j < b.val ∧ (bytes y.val).getD j 0 = c) ⦄ := by
  unfold encode.mark encode.mark_loop
  refine index_loop _ (fun n (s : Hint × Bool) => a.val ≤ n ∧
      (s.2 = true ↔ ∀ j, a.val < j → j < n → ((bytes y.val).getD (j - 1) 0).val < ((bytes y.val).getD j 0).val) ∧
      ∀ c : Fin 256, ((r2 s.1)[c] = true ↔ ∃ j, a.val ≤ j ∧ j < n ∧ (bytes y.val).getD j 0 = c)) _ _ _ _ hab
    ⟨le_rfl, ⟨fun _ j h h' => by omega, fun _ => rfl⟩, fun c => ⟨fun h => ?_, fun ⟨j, h, h', _⟩ => by omega⟩⟩ ?_ ?_
  · simp only [r2, Fin.getElem_fin, Vector.getElem_ofFn, Array.repeat_val] at h
    rw [getElem!_pos _ _ (by rw [List.length_replicate]; exact c.isLt), List.getElem_replicate] at h
    cases h
  · rintro j it it' ⟨row, rise⟩ hj e ⟨h0, h1, h2⟩
    dsimp only at h1 h2
    simp only [encode.mark_loop.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun x : Bool × Span => x.2 = it' ∧ (x.1 = true ↔ rise = true ∧ (a.val < j.val →
      ((bytes y.val).getD (j.val - 1) 0).val < ((bytes y.val).getD j.val 0).val))) ?_ ?_
    · split
      · step as ⟨i, hi⟩
        step as ⟨u, hu⟩
        step as ⟨v, hv⟩
        rw [getD_bytes _ _ (by omega), getD_bytes _ _ (by omega), byte_val, byte_val, ← hv]
        simp only [← hi, ← hu]
        split <;> simp <;> scalar_tac
      · simp; scalar_tac
    · rintro ⟨rise', _⟩ ⟨rfl, h3⟩
      step as ⟨i, i_post⟩
      step as ⟨i1, i1_post⟩
      step as ⟨row', hr⟩
      refine ⟨_, rfl, by omega, ?_, fun c => ?_⟩
      · rw [h3, h1]
        refine ⟨fun ⟨u, v⟩ t ht ht' => ?_, fun u => ⟨fun t ht ht' => u t ht (by omega), fun ht => u _ ht (by omega)⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht' with c | rfl
        exacts [u t ht c, v ht]
      · have val : i1.val = ((bytes y.val).getD j.val 0).val := by
          rw [getD_bytes _ _ (by omega), byte_val, ← i_post]; scalar_tac
        have : (r2 row')[c] = true ↔ (r2 row)[c] = true ∨ (bytes y.val).getD j.val 0 = c := by
          simp only [r2, Fin.getElem_fin, Vector.getElem_ofFn, hr, Array.set_val_eq, Fin.ext_iff, ← val]
          by_cases k : i1.val = c.val
          · simp [k]
          · simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne k, k, or_false]
        rw [this, h2]
        refine ⟨fun u => u.elim (fun ⟨t, u, v, w⟩ => ⟨t, u, by omega, w⟩) fun w => ⟨_, h0, by omega, w⟩,
          fun ⟨t, u, v, w⟩ => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 v with k | rfl
        exacts [.inl ⟨t, u, k, w⟩, .inr w]
  · rintro it it' ⟨row, rise⟩ e ⟨-, h⟩
    simp only [encode.mark_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

@[step] theorem zeros_spec (y : Slice U8) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ y.val.length) :
    encode.zeros y a b ⦃ r => r = true ↔ ∀ j, a.val ≤ j → j < b.val → ((bytes y.val).getD j 0).val = 0 ⦄ := by
  unfold encode.zeros encode.zeros_loop
  refine spec_mono (all_loop _ (fun j => ((bytes y.val).getD j 0).val = 0) _ _ _ hab ?_ ?_) (by simp)
  · intro j it it' z _ hj e
    simp only [encode.zeros_loop.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    rw [getD_bytes _ _ (by omega), byte_val, ← hv]
    split <;> exact ⟨_, rfl, by simp; scalar_tac⟩
  · intro it it' z e
    simp [encode.zeros_loop.body, e]

theorem hint_unpack_spec (P : Fips204.Params) (h : Slice Hint) (y : Slice U8) (k o : Usize) (hk : k.val = P.k)
    (ho : o.val = P.omega) (hh : P.k ≤ h.val.length) (hy : P.omega + P.k ≤ y.val.length) :
    encode.hint_unpack h y k o ⦃ b r => r.val.length = h.val.length ∧ (b = true ↔ (hintBitUnpack P (bytes y.val)).isSome) ∧
      (b = true → some (v2 r.val P.k) = hintBitUnpack P (bytes y.val)) ⦄ := by
  set Y := bytes y.val
  unfold encode.hint_unpack encode.hint_unpack_loop
  let I (n : ℕ) (s : Slice Hint × Bool × Usize) : Prop := s.1.val.length = h.val.length ∧ s.2.2.val ≤ P.omega ∧
    (s.2.1 = true ↔ Rows P Y n) ∧ (s.2.1 = true → s.2.2.val = firstOf P Y n ∧ ∀ i < n, ∀ c : Fin 256,
      ((r2 s.1.val[i]!)[c] = true ↔ ∃ j, firstOf P Y i ≤ j ∧ j < lastOf P Y i ∧ Y.getD j 0 = c))
  have rows : ∀ n, Rows P Y (n + 1) ↔ Rows P Y n ∧ (firstOf P Y n ≤ lastOf P Y n ∧ lastOf P Y n ≤ P.omega) ∧
      ∀ j, firstOf P Y n < j → j < lastOf P Y n → (Y.getD (j - 1) 0).val < (Y.getD j 0).val :=
    fun n => Nat.forall_lt_succ_right
  refine spec_bind (index_loop _ I (I P.k) _ _ _ (by simp)
    ⟨rfl, Nat.zero_le _, ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩,
      fun _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩ ?_ ?_) ?_
  · rintro n it it' ⟨s, good, m⟩ hn e ⟨h1, h2, h3, h4⟩
    have hn : n.val < P.k := hk ▸ hn
    dsimp only at h1 h2 h3 h4
    simp only [encode.hint_unpack_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨v, hv⟩
    step as ⟨l, hl⟩
    have last : l.val = lastOf P Y n.val := by
      rw [lastOf, ← ho, ← hi, getD_bytes _ _ (by omega), byte_val, ← hv]; scalar_tac
    have bad : l.val < m.val ∨ P.omega < l.val → I (n.val + 1) (s, false, m) := fun c =>
      ⟨h1, h2, ⟨nofun, fun u => by
        obtain ⟨u, v, -⟩ := (rows _).1 u
        have := (h4 (h3.2 u)).1
        omega⟩, nofun⟩
    split
    · exact ⟨_, rfl, bad (.inl (by scalar_tac))⟩
    split
    · exact ⟨_, rfl, bad (.inr (by scalar_tac))⟩
    have le : m.val ≤ l.val ∧ l.val ≤ P.omega := by scalar_tac
    step as ⟨row, rise, h5, h6⟩
    step as ⟨_, back, _, hb⟩
    have len : (back row).val.length = h.val.length := by rw [hb]; simpa using h1
    split
    · refine ⟨_, rfl, len, le.2, ?_, fun g => ?_⟩
      · rw [rows, ← h3]
        exact ⟨fun g => by rw [← (h4 g).1, ← last]; exact ⟨g, le, h5.1 ‹_›⟩, fun u => u.1⟩
      · refine ⟨last, fun t ht c => ?_⟩
        simp only [hb, Slice.set_val_eq]
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with u | rfl
        · have := (h4 g).2 t u c
          simpa only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Nat.ne_of_gt u)] using this
        · have : (s.val.set n.val row)[n.val]! = row := by rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self]
          simp only [this, h6, (h4 g).1, last, Y]
    · refine ⟨_, rfl, len, le.2, ⟨nofun, fun u => ?_⟩, nofun⟩
      obtain ⟨u, -, w⟩ := (rows _).1 u
      rw [← (h4 (h3.2 u)).1, ← last] at w
      exact absurd (h5.2 w) ‹_›
  · rintro it it' ⟨s, good, m⟩ e h
    simp only [encode.hint_unpack_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, hk ▸ h⟩
  rintro ⟨s, good, m⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  step as ⟨z, hz⟩
  have some : (hintBitUnpack P Y).isSome ↔ Hinted P Y := by
    rw [Option.isSome_iff_ne_none, Ne, hintBitUnpack_eq_none, not_not]
  have iff : good = true ∧ z = true ↔ Hinted P Y := by
    refine ⟨fun ⟨g, u⟩ => ⟨fun i hi => (h3.1 g i hi).1, fun i hi => (h3.1 g i hi).2, ?_⟩, fun ⟨u, v, w⟩ => ?_⟩
    · rw [← (h4 g).1, ← ho]; exact hz.1 u
    · have g := h3.2 fun i hi => ⟨u i hi, v i hi⟩
      exact ⟨g, hz.2 (by rw [(h4 g).1, ho]; exact w)⟩
  split
  · refine (spec_ok _).2 ⟨h1, by rw [some, ← iff]; simp [*], fun g => ?_⟩
    refine ((hintBitUnpack_eq_some _ _).2 ⟨iff.1 ⟨g, ‹_›⟩, fun i c => ?_⟩).symm
    simpa only [v2, Fin.getElem_fin, Vector.getElem_ofFn] using (h4 g).2 i i.isLt c
  · exact (spec_ok _).2 ⟨h1, by rw [some, ← iff]; simp [*], nofun⟩

end Refine.Mldsa
