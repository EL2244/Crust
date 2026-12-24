import Refine.GlazeLevers.Proof.Matrix.Base
/-! # The value of a word, one block of four streams, and four rows -/
noncomputable section
namespace Refine.GlazeLevers.Matrix
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar glaze_lasting_levers Classical Finset
open GlazeLasting GlazeLasting.Matrix
open Glaze (Flow Runs loop_div)
open Glaze.Rotation (bmod_small)
open moulin_core (Xof wordOfFour)
theorem starts_spec : matrix.starts ⦃ v => Starts v.val ⦄ := by
  have ix : matrix.INDEX.val = 11 := by simp [matrix.INDEX]
  have ln : glaze_lasting.matrix.sizes.SIZES.val.length = 734 := glaze_lasting.matrix.sizes.SIZES.property
  have := usize_big
  unfold matrix.starts matrix.starts_loop0
  have nb : 11 < System.Platform.numBits := by rcases System.Platform.numBits_eq with h | h <;> omega
  step as ⟨i, _⟩
  step as ⟨n, hn⟩
  have hn : n.val = 2048 := by rw [hn, ix]; simp [U32.size, U32.numBits]
  refine span_loop steps32 _ (fun k (s : alloc.vec.Vec U16 × Usize) => s.1.val.length = k ∧ s.2.val ≤ 733 ∧ (∀ x < s.2.val, table[x]! ≤ k * 2 ^ 20) ∧
    ∀ top < k, s.1.val[top]!.val ≤ 733 ∧ ∀ x < s.1.val[top]!.val, table[x]! ≤ top * 2 ^ 20) _ _ _ _ ⟨rfl, by simp, by simp, by simp⟩ ?_ ?_
  · intro top it it' ⟨out, size⟩ _ ht e ⟨lo, ls, I, J⟩
    dsimp only at lo ls I J
    simp only [matrix.starts_loop0.body, e, bind_tc_ok, lift]
    have inner : matrix.starts_loop0_loop0 size top ⦃ s => s.val ≤ 733 ∧ ∀ x < s.val, table[x]! ≤ top.val * 2 ^ 20 ⦄ := by
      unfold matrix.starts_loop0_loop0
      refine loop.spec_decr_nat (fun s => 733 - s.val) (fun s => s.val ≤ 733 ∧ ∀ x < s.val, table[x]! ≤ top.val * 2 ^ 20) _ _ _ ?_ ⟨ls, I⟩
      rintro s ⟨a, b⟩
      simp only [matrix.starts_loop0_loop0.body, lift, bind_tc_ok]
      step as ⟨m, hm⟩
      have hm : m.val = 733 := by rw [hm]; simp [ln]
      split
      swap
      · exact (spec_ok _).2 ⟨a, b⟩
      step as ⟨y, hy⟩
      step as ⟨k, hk⟩
      step as ⟨z, hz⟩
      have hz : z.val = top.val * 2 ^ 20 := by
        rw [hz, hk, ix, Nat.shiftLeft_eq]; simp only [U32.size, U32.numBits, UScalarTy.numBits]; omega
      split
      swap
      · exact (spec_ok _).2 ⟨a, b⟩
      next c c' =>
      step as ⟨s', hs⟩
      refine ⟨by scalar_tac, fun x hx => ?_, by scalar_tac⟩
      by_cases q : x = s.val
      · rw [q, ← table_get _ (by scalar_tac), ← hy, ← hz]; exact c'
      · exact b x (by omega)
    step with inner as ⟨s, a, b⟩
    step as ⟨o, ho⟩
    have c : (UScalar.cast .U16 s).val = s.val := by scalar_tac
    refine .inl ⟨_, rfl, by simp [ho, lo], a, fun x hx => (b x hx).trans (by omega), fun t h => ?_⟩
    rw [ho]
    by_cases q : t = top.val
    · rw [q, ← lo, getElem!_pos _ _ (by simp), List.getElem_concat_length rfl, c, lo]; exact ⟨a, b⟩
    · have := J t (by omega)
      rw [getElem!_pos _ _ (by omega)] at this
      rwa [getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega)]
  · intro it it' ⟨out, size⟩ e ⟨lo, _, _, J⟩
    simp only [matrix.starts_loop0.body, e, bind_tc_ok, spec_ok]
    rw [hn] at lo J
    exact ⟨_, rfl, by simpa using lo, by simpa using J⟩
theorem value_spec (w : U32) (st : Slice U16) (h : Starts st.val) : matrix.value w st ⦃ r => r.map (·.val) = entry w.val ⦄ := by
  have ix : matrix.INDEX.val = 11 := by simp [matrix.INDEX]
  have ln : glaze_lasting.matrix.sizes.SIZES.val.length = 734 := glaze_lasting.matrix.sizes.SIZES.property
  have tl := table_length; have := h.1; have := usize_big
  unfold matrix.value
  step as ⟨high, hh⟩
  rw [Nat.shiftRight_eq_div_pow, pow_one] at hh
  simp only [lift, bind_tc_ok]
  step as ⟨m, hm⟩
  have hm : m.val = 733 := by rw [hm]; simp [ln]
  step as ⟨y, hy⟩
  have hy : y.val = table[733]! := by rw [hy, table_get, hm]
  simp only [entry, ← hh, ← hy]
  split
  · next c => rw [spec_ok, if_neg (by scalar_tac)]; rfl
  next c =>
  have c : high.val < y.val := by scalar_tac
  rw [if_pos c]
  step as ⟨k, hk⟩
  step as ⟨t, ht⟩
  rw [hk, ix, Nat.shiftRight_eq_div_pow] at ht
  have ct : (UScalar.cast .Usize t).val = t.val := by scalar_tac
  have bt : t.val < 2048 := by scalar_tac
  step as ⟨s, hs⟩
  obtain ⟨s1, s2⟩ := h.2 _ bt
  rw [getElem!_pos st.val _ (by omega)] at s1 s2
  simp only [ct] at hs
  rw [← hs] at s1 s2
  have cs : (UScalar.cast .Usize s).val = s.val := by scalar_tac
  have run : matrix.value_loop high (UScalar.cast .Usize s) ⦃ z => z.val ≤ 733 ∧ table.findIdx (high.val < ·) = z.val ⦄ := by
    unfold matrix.value_loop
    refine loop.spec_decr_nat (fun s => 733 - s.val) (fun s => s.val ≤ 733 ∧ ∀ x < s.val, table[x]! ≤ high.val) _ _ _ ?_
      ⟨by omega, fun x hx => (s2 x (by omega)).trans (by omega)⟩
    rintro z ⟨a, b⟩
    simp only [matrix.value_loop.body]
    step as ⟨u, hu⟩
    have hu : u.val = table[z.val]! := by rw [hu, table_get]
    split
    · next c' =>
      have c' : u.val ≤ high.val := c'
      have : z.val ≠ 733 := fun q => by rw [q] at hu; omega
      step as ⟨z', hz⟩
      refine ⟨by omega, fun x hx => ?_, by omega⟩
      by_cases q : x = z.val
      · rw [q, ← hu]; exact c'
      · exact b x (by omega)
    · next c' =>
      have c' : high.val < u.val := by scalar_tac
      refine (spec_ok _).2 ⟨a, (List.findIdx_eq (by omega)).2 ⟨?_, fun j hj => ?_⟩⟩
      · rw [getElem!_pos table _ (by omega)] at hu; simpa [← hu] using c'
      · have := b j hj; rw [getElem!_pos table _ (by omega)] at this; simpa using this
  step with run as ⟨z, z1, z2⟩
  have cz : (UScalar.hcast .I16 z).val = z.val := by
    rw [UScalar.hcast_val_eq]; exact bmod_small (k := 15) (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega)
  have bit := and_low (x := w) (m := 1#u32) (k := 1) (by simp)
  rw [z2]
  split
  · next q =>
    step as ⟨n, hn⟩
    rw [if_pos (by rw [q] at bit; simp at bit; omega), ← cz, ← hn]; rfl
  · next q => rw [spec_ok, if_neg fun q' => q (UScalar.eq_of_val_eq (by rw [bit]; simpa using q')), ← cz]; rfl
/-- Four rows from r on hold what the first T l words of their streams give, and the rows before r are those of g₀. -/
structure Filled (m n r : ℕ) (f : ℕ → Flow) (g₀ : List I16) (T : ℕ → ℕ) (g : List I16) (filled : Std.Array Usize 4#usize) (left : Usize) : Prop where
  len : g.length = n * m
  count : ∀ l < 4, filled.val[l]!.val = min n (kept (f l) (T l)).length
  vals : ∀ l < 4, ∀ c < n, c < (kept (f l) (T l)).length → g[n * (r + l) + c]!.val = (kept (f l) (T l))[c]!
  left : left.val + (filled.val[0]!.val + filled.val[1]!.val + filled.val[2]!.val + filled.val[3]!.val) = 4 * n
  rest : ∀ i < n * r, g[i]! = g₀[i]!
theorem batch {m} {n r : Usize} {st : alloc.vec.Vec U16} (hs : Starts st.val) (hn : n.val ≤ 65536) (hm : m ≤ 100) (hr : r.val + 4 ≤ m) {f g₀ k g filled left}
    (words : Std.Array U64 68#usize) (hw : ∀ j < 68, words.val[j]!.val = wordOfFour (fun l => Xof.past (f l) (136 * k)) j)
    (h : Filled m n.val r.val f g₀ (fun _ => 34 * k) g.val filled left) (e : Usize) (he : e.val = 136) :
    matrix.Matrix.read_loop0_loop0_loop0 ⟨0#usize, e⟩ n st g words r filled left ⦃ y => Filled m n.val r.val f g₀ (fun _ => 34 * (k + 1)) y.1.val y.2.1 y.2.2 ⦄ := by
  have := usize_big
  unfold matrix.Matrix.read_loop0_loop0_loop0
  refine index_loop _ (fun x (s : alloc.vec.Vec I16 × Std.Array Usize 4#usize × Usize) => Filled m n.val r.val f g₀ (fun l => 34 * k + seen x l) s.1.val s.2.1 s.2.2)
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
        Filled m n.val r.val f g₀ (fun l => 34 * k + seen (x.val + 1) l) g.val filled left := by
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
      have b1 : n.val * (r.val + lane.val + 1) ≤ n.val * m := Nat.mul_le_mul_left _ (by omega)
      have b0 : n.val * m ≤ 65536 * 100 := Nat.mul_le_mul hn hm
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

def After (m n r : ℕ) (f : ℕ → Flow) (g₀ : List I16) (k : ℕ) (s : State) : Prop :=
  Filled m n r f g₀ (fun _ => 34 * k) s.1.val s.2.2.2.1 s.2.2.2.2 ∧ ∀ l < 4, s.2.2.1.lanes l = Xof.past (f l) (136 * k)
theorem turn {m} {n r : Usize} {st : alloc.vec.Vec U16} (hs : Starts st.val) (hn : n.val ≤ 65536) (hm : m ≤ 100) (hr : r.val + 4 ≤ m) {f g₀ k} {s : State} (h : After m n.val r.val f g₀ k s) :
    matrix.Matrix.read_loop0_loop0.body n st r s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 ⦃ y =>
      if ∀ l < 4, n.val ≤ (kept (f l) (34 * k)).length then y = done (s.1, s.2.1) else ∃ s', y = cont s' ∧ After m n.val r.val f g₀ (k + 1) s' ⦄ := by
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
  step with batch hs hn hm hr (back y) (fun j hj => by
    rw [by', ey, getElem!_pos _ j (by simp; omega), List.getElem_mapIdx, if_pos (by omega), wordOfFour, wordOfFour, lanes _ (by omega)]
    show (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lead_lt _)]) I e (by rw [he]; simp) as ⟨g', f', l', h'⟩
  exact ⟨_, rfl, h', fun l h => by funext i; simp only [lanes l h, Xof.past]; congr 1; omega⟩
theorem group {m} {n r : Usize} {st : alloc.vec.Vec U16} (hs : Starts st.val) (hn : n.val ≤ 65536) (hm : m ≤ 100) (hr : r.val + 4 ≤ m) {f g₀} {s : State} (h : After m n.val r.val f g₀ 0 s) :
    Runs (matrix.Matrix.read_loop0_loop0 n st s.1 s.2.1 r s.2.2.1 s.2.2.2.1 s.2.2.2.2) (if ∀ l < 4, (drawn (f l) n.val).isSome then some () else none) fun y _ =>
      y.1.val.length = n.val * m ∧ (∀ i < n.val * r.val, y.1.val[i]! = g₀[i]!) ∧
        ∀ l < 4, ∀ c < n.val, y.1.val[n.val * (r.val + l) + c]!.val = ((drawn (f l) n.val).getD [])[c]! := by
  unfold matrix.Matrix.read_loop0_loop0
  split
  · next all =>
    obtain ⟨K, hK⟩ : ∃ K, ∀ l < 4, n.val ≤ (kept (f l) (34 * K)).length := by
      choose T hT using fun l h => kept_of_row (all l h)
      refine ⟨T 0 (by omega) + T 1 (by omega) + T 2 (by omega) + T 3 (by omega), fun l h => (hT l h).trans (kept_mono _ ?_)⟩
      obtain rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
      all_goals omega
    have key : ∀ d k s, k + d = K → After m n.val r.val f g₀ k s → loop (fun (g1, words1, four1, filled1, left1) =>
        matrix.Matrix.read_loop0_loop0.body n st r g1 words1 four1 filled1 left1) s ⦃ y => y.1.val.length = n.val * m ∧ (∀ i < n.val * r.val, y.1.val[i]! = g₀[i]!) ∧
        ∀ l < 4, ∀ c < n.val, y.1.val[n.val * (r.val + l) + c]!.val = ((drawn (f l) n.val).getD [])[c]! ⦄ := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro k s e a
        rw [Glaze.loop_turn]
        refine spec_bind (turn hs hn hm hr a) fun y hy => ?_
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
    refine loop_div _ (fun s => ∃ k, After m n.val r.val f g₀ k s) ?_ s ⟨0, h⟩
    rintro s ⟨k, a⟩
    refine spec_mono (turn hs hn hm hr a) fun y hy => ?_
    rw [if_neg fun c => some fun l h => by rw [row_kept _ _ (c l h)]; rfl] at hy
    obtain ⟨s', e, a'⟩ := hy
    exact ⟨s', e, k + 1, a'⟩

end Refine.GlazeLevers.Matrix
