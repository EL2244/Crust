import Refine.Gyre.Proof.Parts
/-! # Bits, trits and slots from opened values -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre.Circuit (ones held small factor const places bitsOf tritsOf AllSquares AllCubes root)
variable {f g o β : ℕ → Fq} {n : ℕ}

/-- The places below `k` that pass `P`. -/
def passing (P : ℕ → Prop) (k : ℕ) : List ℕ := (List.range k).filter fun i => decide (P i)
theorem passing_succ (P : ℕ → Prop) (k : ℕ) : passing P (k + 1) = if P k then passing P k ++ [k] else passing P k := by
  unfold passing; rw [List.range_succ, List.filter_append]; split_ifs with h <;> simp [h]
theorem passing_length (P : ℕ → Prop) (k : ℕ) : (passing P k).length ≤ k :=
  (List.length_filter_le _ _).trans_eq List.length_range
theorem passing_mem {P : ℕ → Prop} {k i : ℕ} (h : i < (passing P k).length) : (passing P k).getD i 0 < k ∧ P ((passing P k).getD i 0) := by
  have : (passing P k).getD i 0 ∈ passing P k := by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem _
  simpa [passing] using this
theorem places_eq (k m : ℕ) (P : ℕ → Prop) :
    places k m P = if m ≤ (passing P k).length then some ((passing P k).getD · 0) else none := rfl
theorem getD_concat_lt {l : List ℕ} {a i : ℕ} (h : i < l.length) : (l ++ [a]).getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem Has.grow {l : List U32} {L : List ℕ} {F : ℕ → Fq} {a : ℕ} (h : Has l L.length fun i => F (L.getD i 0)) :
    Has l L.length fun i => F ((L ++ [a]).getD i 0) := h.congr fun _ hi => by rw [getD_concat_lt hi]
theorem read_index {v : alloc.vec.Vec Usize} {L : List ℕ} (h : Rust.nats v.val = L) {i : Usize} (hi : i.val < L.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) v i ⦃ x => x.val = L.getD i.val 0 ⦄ := by
  subst h
  have hl : i.val < v.val.length := by simpa [Rust.nats] using hi
  step as ⟨x, hx⟩
  simp [Rust.nats, List.getD_eq_getElem?_getD, hl, hx]
theorem push_index {v : alloc.vec.Vec Usize} {L : List ℕ} (h : Rust.nats v.val = L) (i : Usize) (hl : L.length < 2 ^ 31) :
    alloc.vec.Vec.push v i ⦃ r => Rust.nats r.val = L ++ [i.val] ⦄ := by
  subst h
  have : v.val.length < 2 ^ 31 := by simpa [Rust.nats] using hl
  step as ⟨r, hr⟩
  simp [Rust.nats, hr]

theorem bits_of_spec {tape opened : Slice U32} {drawn need : Usize} (ht : Reads tape.val drawn.val f)
    (ho : Reads opened.val drawn.val o) (hd : drawn.val < 2 ^ 30) : circuit.bits_of tape opened drawn need ⦃ r =>
      match bitsOf drawn.val need.val f o with | none => r = none | some β => ∃ v, r = some v ∧ Has v.val need.val β ⦄ := by
  unfold circuit.bits_of circuit.bits_of_loop0 circuit.bits_of_loop1
  let S (i : ℕ) : Fq := lower (shanks (o i))
  refine spec_bind (roots_spec ho hd) fun found hf => spec_bind (index_loop _
    (fun k (s : alloc.vec.Vec Usize × alloc.vec.Vec U32 × Bool) => Rust.nats s.1.val = passing (S · ≠ 0) k ∧
      Has s.2.1.val (passing (S · ≠ 0) k).length (fun i => S ((passing (S · ≠ 0) k).getD i 0)) ∧ (s.2.2 = true ↔ AllSquares k o))
    (fun s => Rust.nats s.1.val = passing (S · ≠ 0) drawn.val ∧ Has s.2.1.val (passing (S · ≠ 0) drawn.val).length
      (fun i => S ((passing (S · ≠ 0) drawn.val).getD i 0)) ∧ (s.2.2 = true ↔ AllSquares drawn.val o))
    _ _ _ (by simp) ⟨rfl, has_nil, by simp [AllSquares]⟩ ?_ ?_) ?_
  · rintro j it it' ⟨p, k, b⟩ hj e ⟨h1, h2, h3⟩
    simp only [circuit.bits_of_loop0.body, e, bind_tc_ok]
    dsimp only at h1 h2 h3
    have hl := passing_length (S · ≠ 0) j.val
    refine spec_bind (read_vec hf rfl hj) fun x hx => spec_bind (read_vec hf rfl hj) fun y hy => spec_bind (mul_is hx hy) fun z hz =>
      spec_bind (read_slice ho rfl hj) fun w hw => ?_
    have hsq : z = w ↔ IsSquare (o j.val) :=
      (hz.eq_iff hw).trans ⟨fun e => ⟨_, e.symm⟩, fun e => (lower_sq _).trans (shanks_sq e)⟩
    have key : (if (z != w) = true then ok false else ok b : Result Bool) ⦃ b' => b' = true ↔ AllSquares (j.val + 1) o ⦄ := by
      have : AllSquares (j.val + 1) o ↔ AllSquares j.val o ∧ IsSquare (o j.val) := Nat.forall_lt_succ_right
      rw [this, ← hsq, ← h3]
      split <;> simp_all
    refine spec_bind key fun b' hb => spec_bind (read_vec hf rfl hj) fun u hu => ?_
    have h0 := hu.eq_iff is_zero
    split
    · have hn : S j.val ≠ 0 := fun e => by have := h0.2 e; simp_all
      refine spec_bind (push_index h1 j (by omega)) fun p' hp => spec_bind (read_vec hf rfl hj) fun u' hu' =>
        spec_bind (push_has (h2.grow (F := S) (a := j.val)) (hu'.of_eq (by simp [S])) (by omega)) fun k' hk => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [passing_succ, if_pos hn, List.length_append]
      exact ⟨hp, hk, hb⟩
    · have hn : ¬ S j.val ≠ 0 := not_not.2 (h0.1 (by simp_all))
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [passing_succ, if_neg hn]
      exact ⟨h1, h2, hb⟩
  · rintro it it' ⟨p, k, b⟩ e h
    simp only [circuit.bits_of_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  rintro ⟨p, k, b⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  show (if b = true then _ else _ : Result _) ⦃ _ ⦄
  unfold bitsOf
  by_cases hb : AllSquares drawn.val o
  swap
  · rw [if_neg (mt h3.1 hb), if_neg hb]; exact (spec_ok _).2 rfl
  have eS (i) (hi : i < drawn.val) : S i = root (o i) := lower_root (hb i hi)
  have eP : passing (o · ≠ 0) drawn.val = passing (S · ≠ 0) drawn.val :=
    List.filter_congr fun i hi => decide_eq_decide.2 (not_congr ⟨fun e => by
      have := (lower_sq _).trans (shanks_sq (hb i (List.mem_range.1 hi)))
      exact mul_self_eq_zero.1 (this.trans e), fun e => by
      rw [← shanks_sq (hb i (List.mem_range.1 hi)), ← lower_sq]; exact mul_eq_zero_of_left e _⟩)
  rw [if_pos (h3.2 hb), if_pos hb, places_eq, eP]
  generalize hL : passing (S · ≠ 0) drawn.val = L at *
  have hm (i) (hi : i < L.length) : L.getD i 0 < drawn.val ∧ S (L.getD i 0) ≠ 0 := hL ▸ passing_mem (hL ▸ hi)
  have hlen : L.length ≤ drawn.val := hL ▸ passing_length _ _
  have hp : (alloc.vec.Vec.len p).val = L.length := by rw [← h1]; simp [Rust.nats]
  split
  · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
  have hneed : need.val ≤ L.length := by scalar_tac
  rw [if_pos hneed]
  refine spec_bind (inverses_spec h2.deref (fun i hi => (hm i hi).2) (by omega)) fun sc hs => ?_
  step as ⟨v, hv⟩
  refine spec_bind (index_loop _ (fun j (s : field.Shares) => Has s.val j fun i => (2 : Fq)⁻¹ • (1 + (root (o (L.getD i 0)))⁻¹ • f (L.getD i 0)))
    (fun s : field.Shares => Has s.val need.val fun i => (2 : Fq)⁻¹ • (1 + (root (o (L.getD i 0)))⁻¹ • f (L.getD i 0)))
    _ _ _ (by simp) (hv ▸ has_nil) ?_ ?_) fun v hv => (spec_ok _).2 ⟨v, rfl, hv⟩
  · intro j it it' s hj e h
    simp only [circuit.bits_of_loop1.body, e, bind_tc_ok]
    have hh : Is field.HALF 2⁻¹ := (is_nat _ 4190209 (by unfold field.HALF; rfl) (by decide)).of_eq constants.1
    refine spec_bind (read_index h1 (by omega)) fun i hi => spec_bind (read_slice ht hi (hm _ (by omega)).1) fun x hx =>
      spec_bind (read_vec hs.reads rfl (by omega)) fun y hy => spec_bind (mul_is hx hy) fun z hz => spec_bind (add_is is_one hz)
      fun u hu => spec_bind (mul_is hu hh) fun w hw => spec_bind (push_has h (hw.of_eq ?_) (by omega)) fun v hv =>
        (spec_ok _).2 ⟨_, rfl, hv⟩
    rw [eS _ (hm _ (by omega)).1, smul_eq_mul, smul_eq_mul]; ring
  · intro it it' s e h
    simp only [circuit.bits_of_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem trits_of_spec {tape square opened : Slice U32} {a b : Usize} {m : ℕ} {sq : ℕ → Fq} (hs : Has square.val n sq)
    (ht : Reads tape.val m f) (ha : a.val + n ≤ m) {m' : ℕ} (ho : Reads opened.val m' o) (hb : b.val + n ≤ m') :
    circuit.trits_of tape a square opened b ⦃ r => match tritsOf n 5632 (fun i => f (a.val + i)) sq (fun i => o (b.val + i)) with
      | none => r = none | some θ => ∃ v, r = some v ∧ Reads v.val 5632 θ ⦄ := by
  unfold circuit.trits_of circuit.trits_of_loop
  have hl : (Slice.len square).val = n := hs.1
  have := ht.1; have := ho.1
  let T (i : ℕ) : Fq := let r := (o (b.val + i) ^ 1862315)⁻¹; (1898495 : Fq)⁻¹ • (r • f (a.val + i) - r ^ 2 • sq i)
  let P (i : ℕ) : Prop := o (b.val + i) ≠ 0
  step as ⟨v, hv⟩
  refine spec_bind (index_loop _ (fun k (s : field.Shares × Bool) => s.1.val.length ≤ k ∧ (s.2 = true ↔ AllCubes k fun i => o (b.val + i)) ∧
      (s.2 = true → Has s.1.val (passing P k).length fun i => T ((passing P k).getD i 0)))
    (fun s => (s.2 = true ↔ AllCubes n fun i => o (b.val + i)) ∧
      (s.2 = true → Has s.1.val (passing P n).length fun i => T ((passing P n).getD i 0)))
    _ _ _ (by simp) ⟨by simp [hv], by simp [AllCubes], fun _ => hv ▸ has_nil⟩ ?_ ?_) ?_
  · rintro j it it' ⟨v, c⟩ hj e ⟨h0, h1, h2⟩
    simp only [circuit.trits_of_loop.body, e, bind_tc_ok]
    dsimp only at h0 h1 h2
    have hA : AllCubes (j.val + 1) (fun i => o (b.val + i)) ↔ AllCubes j.val (fun i => o (b.val + i)) ∧ ∃ s, s ^ 3 = o (b.val + j.val) :=
      Nat.forall_lt_succ_right
    step as ⟨i1, e1⟩
    refine spec_bind (read_slice ho e1 (by omega)) fun x hx => ?_
    have hz := hx.eq_iff is_zero
    split
    · have hn0 : P j.val := fun e => by simp_all
      refine spec_bind (inverse_cube_root_spec hx hn0) ?_
      rintro (_ | r) ⟨h3, h4⟩
      · exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, by rw [hA, ← h3]; simp, by simp⟩
      have hr := h4 r rfl
      have h5 : Is 4954113#u32 1898495⁻¹ := (is_nat _ 4954113 rfl (by decide)).of_eq constants.2.1
      step as ⟨i2, e2⟩
      refine spec_bind (read_slice ht e2 (by omega)) fun y hy => spec_bind (mul_is hy hr) fun _ h6 =>
        spec_bind (read_slice hs.reads rfl (by omega)) fun _ h7 => spec_bind (mul_is hr hr) fun _ h8 => spec_bind (mul_is h7 h8)
        fun _ h9 => spec_bind (sub_is h6 h9) fun _ h10 => spec_bind (mul_is h10 h5) fun w hw => ?_
      have hw' : Is w (T j.val) := hw.of_eq (by
        simp only [T, smul_eq_mul]
        generalize (o (b.val + j.val) ^ 1862315)⁻¹ = r
        ring)
      step as ⟨v', hv'⟩
      refine ⟨_, rfl, by simp [hv']; omega, by rw [hA, ← h3, ← h1]; simp, fun hc => ?_⟩
      rw [passing_succ, if_pos hn0, List.length_append, hv']
      exact ((h2 hc).grow (F := T)).push (hw'.of_eq (by simp))
    · have hn0 : o (b.val + j.val) = 0 := hz.1 (by simp_all)
      refine (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, by rw [hA, ← h1]; exact (and_iff_left ⟨0, by simp [hn0]⟩).symm, ?_⟩
      rw [passing_succ, if_neg (not_not.2 hn0)]
      exact h2
  · rintro it it' ⟨v, c⟩ e h
    simp only [circuit.trits_of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hl ▸ h.2⟩
  rintro ⟨v, c⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  show (if c = true then _ else _ : Result _) ⦃ _ ⦄
  unfold tritsOf
  by_cases hc : AllCubes n fun i => o (b.val + i)
  swap
  · rw [if_neg (mt h1.1 hc), if_neg hc]; exact (spec_ok _).2 rfl
  have h3 := h2 (h1.2 hc)
  have := h3.1
  rw [if_pos (h1.2 hc), if_pos hc, places_eq]
  step as ⟨k, hk⟩
  split
  · rw [if_neg (show ¬ 5632 ≤ (passing P n).length by scalar_tac)]; exact (spec_ok _).2 rfl
  · have h4 : 5632 ≤ (passing P n).length := by scalar_tac
    rw [if_pos h4]
    exact (spec_ok _).2 ⟨v, rfl, h3.reads.mono h4⟩
theorem kept_slots_spec {opened : Slice U32} (ho : Reads opened.val 2830 o) :
    circuit.kept_slots opened ⦃ r => match places 2830 2816 (fun s => ¬ IsSquare (o s)) with
      | none => r = none
      | some slot => ∃ v L, r = some v ∧ Rust.nats v.val = L ∧ 2816 ≤ L.length ∧
        ∀ c < 2816, L.getD c 0 = 23 * slot c ∧ slot c < 2830 ⦄ := by
  unfold circuit.kept_slots circuit.kept_slots_loop
  have := N1_val; have := N2_val
  step as ⟨_, _⟩
  step as ⟨m, hm⟩
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec Usize) => Rust.nats s.val = (passing (fun s => ¬ IsSquare (o s)) k).map (23 * ·))
    (fun s => Rust.nats s.val = (passing (fun s => ¬ IsSquare (o s)) m.val).map (23 * ·)) _ _ _ (by simp) rfl ?_ ?_) fun v hv => ?_
  · intro j it it' s hj e h
    simp only [circuit.kept_slots_loop.body, e, bind_tc_ok]
    have := passing_length (fun s => ¬ IsSquare (o s)) j.val
    refine spec_bind (read_slice ho rfl (by omega)) fun x hx => spec_bind (is_non_residue_spec hx) fun b hb => ?_
    split
    · step as ⟨i, ei⟩
      refine spec_bind (push_index h i (by simp; omega)) fun v hv => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [passing_succ, if_pos (hb.1 ‹_›), List.map_append, hv, ei]; rfl
    · exact (spec_ok _).2 ⟨_, rfl, by rw [passing_succ, if_neg (mt hb.2 ‹_›), h]⟩
  · intro it it' s e h
    simp only [circuit.kept_slots_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  rw [hm] at hv
  rw [places_eq]
  have hm' := fun c => passing_mem (P := fun s => ¬ IsSquare (o s)) (k := 2830) (i := c)
  generalize passing (fun s => ¬ IsSquare (o s)) 2830 = L at hv hm' ⊢
  have hp : (alloc.vec.Vec.len v).val = L.length := by simpa [Rust.nats] using congrArg List.length hv
  step as ⟨k, hk⟩
  split
  · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
  · have h4 : 2816 ≤ L.length := by scalar_tac
    rw [if_pos h4]
    refine (spec_ok _).2 ⟨v, _, rfl, hv, by simpa using h4, fun c hc => ⟨?_, (hm' c (by omega)).1⟩⟩
    simp [List.getD_eq_getElem?_getD, show c < L.length by omega]
end Refine.Gyre
