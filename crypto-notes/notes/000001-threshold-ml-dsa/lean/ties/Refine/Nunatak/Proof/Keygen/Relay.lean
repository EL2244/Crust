import Refine.Nunatak.Proof.Keygen.Layout
/-! # The lengths of replies and inputs, and relay -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol
  Nunatak.Engine.Keygen
open nunatak (Abort)

variable [nunatak.Ext] {job : nunatak.keygen.Job} {length : ℕ → Party → Party → ℕ} {last : ℕ} (L : Lengths job length last)
  {a b : Usize} {i j : Party}
include L
theorem Lengths.at (ha : a.val = i) (hb : b.val = j) (r : Usize) :
    nunatak.keygen.length job r a b ⦃ n => n.val = length r.val i j ⦄ := by
  have := L.spec r a b
  rwa [ha, hb, between_party] at this
theorem Lengths.outbound_spec (r a : Usize) : nunatak.keygen.outbound job r a ⦃ n => n.val = outbound length r.val a.val ⦄ := by
  unfold nunatak.keygen.outbound outbound
  by_cases ha : a > 2#usize
  · rw [if_pos ha, dif_neg (by scalar_tac)]; simp
  have lt : a.val < 3 := by scalar_tac
  rw [if_neg ha, dif_pos lt]
  by_cases hr : r < 2#usize
  · rw [if_pos hr, if_pos (by scalar_tac)]
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    exact L.at (i := ⟨a.val, lt⟩) rfl (by rw [hd, hc, party_succ]) r
  · rw [if_neg hr, if_neg (by scalar_tac), Fin.sum_univ_three]
    have s := L.small r.val ⟨a.val, lt⟩
    have s₀ := s 0; have s₁ := s 1; have s₂ := s 2
    step with L.at (i := ⟨a.val, lt⟩) (b := 0#usize) (j := 0) rfl rfl r as ⟨x, hx⟩
    step with L.at (i := ⟨a.val, lt⟩) (b := 1#usize) (j := 1) rfl rfl r as ⟨y, hy⟩
    step as ⟨u, hu⟩
    step with L.at (i := ⟨a.val, lt⟩) (b := 2#usize) (j := 2) rfl rfl r as ⟨z, hz⟩
    step*
theorem Lengths.expected_spec (ha : a.val = i) (hb : b.val = j) (r : Usize) :
    nunatak.keygen.expected job r a b ⦃ n => n.val = if r.val = 0 then 0 else length (r.val - 1) i j ⦄ := by
  unfold nunatak.keygen.expected
  by_cases e : r = 0#usize
  · rw [if_pos e, if_pos (by scalar_tac)]; simp
  · rw [if_neg e, if_neg (by scalar_tac)]
    step as ⟨c, hc⟩
    exact hc ▸ L.at ha hb c
omit [nunatak.Ext] L in
theorem sum_below (f : Party → ℕ) (j : Party) :
    ∑ k with k < j, f k = ∑ k ∈ Finset.range j.val, if h : k < 3 then f ⟨k, h⟩ else 0 := by
  fin_cases j <;> simp [Finset.sum_filter, Fin.sum_univ_three, Finset.sum_range_succ]
omit [nunatak.Ext] L in
theorem sum_below_le (f : Party → ℕ) (j : Party) : ∑ k with k < j, f k + f j ≤ ∑ k, f k := by
  fin_cases j <;> simp [Finset.sum_filter, Fin.sum_univ_three] <;> omega
theorem Lengths.offset_spec (ha : a.val = i) (hb : b.val = j) (r : Usize) :
    nunatak.keygen.offset job r a b ⦃ n => n.val = if r.val < 2 then 0 else ∑ k with k < j, length r.val i k ⦄ := by
  unfold nunatak.keygen.offset
  by_cases hr : r < 2#usize
  · rw [if_pos hr, if_pos (by scalar_tac)]; simp
  rw [if_neg hr, if_neg (by scalar_tac), sum_below, ← hb]
  unfold nunatak.keygen.offset_loop
  have := j.2
  refine index_loop _ (fun k (s : Usize) => s.val ≤ k * 2 ^ 16 ∧
    s.val = ∑ k ∈ Finset.range k, if h : k < 3 then length r.val i ⟨k, h⟩ else 0) _ _ _ _ (by simp) ⟨le_rfl, rfl⟩ ?_ ?_
  · rintro k it it' s hk e ⟨h₁, h₂⟩
    have lt : k.val < 3 := by omega
    have := L.small r.val i ⟨k.val, lt⟩
    simp only [nunatak.keygen.offset_loop.body, e, bind_tc_ok]
    step with L.at (j := ⟨k.val, lt⟩) ha rfl r as ⟨x, hx⟩
    step as ⟨y, hy⟩
    exact ⟨_, rfl, by omega, by rw [Finset.sum_range_succ, dif_pos lt, hy, h₂, hx]⟩
  · rintro it it' s e ⟨-, h⟩
    simpa [nunatak.keygen.offset_loop.body, e] using h
/-- The message from party i to party j in the replies. -/
def cutOut (length : ℕ → Party → Party → ℕ) (r : ℕ) (replies : List Bytes) (j i : Party) : Bytes :=
  ((replies[i.val]!).drop (if r < 2 then 0 else ∑ k with k < j, length r i k)).take (length r i j)
theorem Lengths.input_spec (r : Usize) (replies : Slice (alloc.vec.Vec U8)) (three : replies.val.length = 3)
    (fit : ∀ i : Party, (replies.val[i.val]!).val.length = outbound length r.val i.val) (hb : b.val = j)
    (input : alloc.vec.Vec U8) (one : input.val.length = 1) :
    nunatak.keygen.relay_loop1_loop0 ⟨0#usize, 3#usize⟩ job r replies b input ⦃ y => bytes y.val = bytes input.val ++
      (List.finRange 3).flatMap (cutOut length r.val (replies.val.map fun v => bytes v.val) j) ⦄ := by
  unfold nunatak.keygen.relay_loop1_loop0
  refine index_loop _ (fun k (y : alloc.vec.Vec U8) => y.val.length ≤ 1 + k * 2 ^ 16 ∧ bytes y.val = bytes input.val ++
    ((List.finRange 3).take k).flatMap (cutOut length r.val (replies.val.map fun v => bytes v.val) j)) _ _ _ _ (by simp)
    ⟨by simp [one], by simp⟩ ?_ ?_
  · rintro k it it' y hk e ⟨h₁, h₂⟩
    have lt : k.val < 3 := hk
    have f := fit ⟨k.val, lt⟩
    have sj := L.small r.val ⟨k.val, lt⟩ j
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, outbound, dif_pos lt] at f
    have room : (if r.val < 2 then 0 else ∑ k' with k' < j, length r.val ⟨k.val, lt⟩ k') + length r.val ⟨k.val, lt⟩ j ≤
        (replies.val[k.val]'(by omega)).val.length := by
      rw [f]
      split
      · rename_i h; simpa using L.broadcast _ h _ j
      · exact sum_below_le _ j
    simp only [nunatak.keygen.relay_loop1_loop0.body, e, bind_tc_ok]
    step with L.offset_spec (i := ⟨k.val, lt⟩) rfl hb r as ⟨o, ho⟩
    step as ⟨v, hv⟩
    step with L.at (i := ⟨k.val, lt⟩) rfl hb r as ⟨n, hn⟩
    rw [← ho, ← hn, ← hv] at room
    have top : v.val.length ≤ Usize.max := by scalar_tac
    step as ⟨t, ht⟩
    step as ⟨m, hm₁, hm₂⟩
    have lm : m.val.length = n.val := by have : m.length = m.val.length := rfl; omega
    step as ⟨w, hw⟩
    refine ⟨_, rfl, by rw [hw, List.length_append]; omega, ?_⟩
    rw [hw, bytes_append, h₂, List.take_add_one, List.flatMap_append, List.append_assoc]
    congr 2
    rw [List.getElem?_eq_getElem (by simpa using lt), hm₁, List.slice, bytes_take, bytes_drop, ht, Nat.add_sub_cancel_left,
      ho, hn, hv]
    simp [cutOut, List.getElem!_eq_getElem?_getD, three, lt]
  · rintro it it' y e ⟨-, h⟩
    simp only [nunatak.keygen.relay_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem Lengths.relay_spec (r : Usize) (replies : Slice (alloc.vec.Vec U8)) : nunatak.keygen.relay job r replies ⦃ y =>
    Gives y (relayWith length last r.val (replies.val.map fun v => bytes v.val)) fun a b =>
      a.val.map (fun v => bytes v.val) = b ⦄ := by
  obtain ⟨n, en, hn, top⟩ := L.last
  unfold nunatak.keygen.relay relayWith
  rw [en, bind_tc_ok]
  by_cases h : r ≥ n
  · rw [if_pos h, if_pos (by scalar_tac)]; simp [Gives]
  rw [if_neg h, if_neg (by scalar_tac : ¬ last ≤ r.val)]
  by_cases three : replies.val.length = 3
  swap
  · rw [if_pos (by simp only [bne_iff_ne, ne_eq]; scalar_tac), if_pos (.inl (by simpa using three))]; simp [Gives]
  rw [if_neg (by simp only [bne_iff_ne, ne_eq, not_not]; scalar_tac)]
  have len (i : Party) : ((replies.val.map fun v => bytes v.val)[i.val]!).length = (replies.val[i.val]!).val.length := by
    simp [List.getElem!_eq_getElem?_getD, three, i.2]
  have out (i : Party) : outbound length r.val i.val = if r.val < 2 then length r.val i (i + 1) else ∑ j, length r.val i j :=
    dif_pos i.2
  have l₀ : nunatak.keygen.relay_loop0 ⟨0#usize, 3#usize⟩ job r replies true ⦃ b =>
      b = true ↔ ∀ i : Party, (replies.val[i.val]!).val.length = outbound length r.val i.val ⦄ := by
    unfold nunatak.keygen.relay_loop0
    refine spec_mono (all_loop _ (fun k => (replies.val[k]!).val.length = outbound length r.val k) _ _ _ (by simp) ?_ ?_)
      fun b hb => hb.trans ⟨fun x i => x.2 i (by simp) i.2, fun x => ⟨rfl, fun k _ lt => x ⟨k, lt⟩⟩⟩
    · intro k it it' x _ hk e
      have lt : k.val < 3 := hk
      simp only [nunatak.keygen.relay_loop0.body, e, bind_tc_ok]
      step as ⟨v, hv⟩
      step with L.outbound_spec r k as ⟨m, hm⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, ← hv, ← hm]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact and_congr_right fun _ => ⟨fun x => by rw [← x]; simp, fun x => UScalar.eq_of_val_eq (by simpa using x)⟩
    · intro it it' x e
      simp [nunatak.keygen.relay_loop0.body, e]
  step with l₀ as ⟨b, hb⟩
  by_cases fit : b = true
  swap
  · obtain ⟨i, hi⟩ := not_forall.1 (mt hb.2 fit)
    rw [if_neg fit, if_pos (.inr ⟨i, by rwa [len, ← out]⟩)]
    simp [Gives]
  rw [if_pos fit, if_neg (by
    rintro (x | ⟨i, x⟩)
    exacts [x (by simpa using three), x (by rw [len, ← out]; exact hb.1 fit i)])]
  have l₁ : nunatak.keygen.relay_loop1 ⟨0#usize, 3#usize⟩ job r replies (alloc.vec.Vec.new (alloc.vec.Vec U8)) ⦃ y =>
      y.val.map (fun v => bytes v.val) = (List.finRange 3).map fun j => Fin.ofNat 256 (r.val + 1) ::
        (List.finRange 3).flatMap (cutOut length r.val (replies.val.map fun v => bytes v.val) j) ⦄ := by
    unfold nunatak.keygen.relay_loop1
    refine index_loop _ (fun k (y : alloc.vec.Vec (alloc.vec.Vec U8)) => y.val.length = k ∧ y.val.map (fun v => bytes v.val) =
      ((List.finRange 3).take k).map fun j => Fin.ofNat 256 (r.val + 1) ::
        (List.finRange 3).flatMap (cutOut length r.val (replies.val.map fun v => bytes v.val) j)) _ _ _ _ (by simp)
      ⟨rfl, rfl⟩ ?_ ?_
    · rintro k it it' y hk e ⟨h₁, h₂⟩
      have lt : k.val < 3 := hk
      have small : r.val < 9 := by scalar_tac
      simp only [nunatak.keygen.relay_loop1.body, e, bind_tc_ok]
      step as ⟨c, hc⟩
      step as ⟨d, hd⟩
      step as ⟨u, hu⟩
      step with L.input_spec (j := ⟨k.val, lt⟩) r replies three (hb.1 fit) rfl u (by simp [hu]) as ⟨w, hw⟩
      step as ⟨z, hz⟩
      refine ⟨_, rfl, by simp [hz, h₁], ?_⟩
      have dv : d.val = r.val + 1 := by rw [hd, UScalar.cast_val_eq, hc]; exact Nat.mod_eq_of_lt (by simp; omega)
      have db : byte d = Fin.ofNat 256 (r.val + 1) := Fin.ext (by rw [byte_val, dv, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)])
      rw [hz, List.map_append, h₂, List.take_add_one, List.map_append, List.getElem?_eq_getElem (by simpa using lt)]
      simp [hw, hu, db]
    · rintro it it' y e ⟨-, h⟩
      simp only [nunatak.keygen.relay_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  step with l₁ as ⟨y, hy⟩
  exact hy
omit L

variable {H : Hashes}
theorem calls_length (R : Runs H) : ∀ roles ρ (r i j : Usize), IsRoles roles ρ →
    nunatak.keygen.length (.Generate roles) r i j ⦃ n => n.val = between (messageLength ρ) r.val i.val j.val ⦄ :=
  fun _ _ r i j h => (lengths_generate R.sizes h).spec r i j
theorem calls_outbound (R : Runs H) : ∀ roles ρ (r i : Usize), IsRoles roles ρ →
    nunatak.keygen.outbound (.Generate roles) r i ⦃ n => n.val = outbound (messageLength ρ) r.val i.val ⦄ :=
  fun _ _ r i h => (lengths_generate R.sizes h).outbound_spec r i
theorem calls_relay (R : Runs H) : ∀ roles ρ (r : Usize) replies, IsRoles roles ρ →
    nunatak.keygen.relay (.Generate roles) r replies ⦃ y =>
      Gives y (relayed ρ r.val (replies.val.map fun v => bytes v.val)) fun a b => a.val.map (fun v => bytes v.val) = b ⦄ :=
  fun _ _ r x h => (lengths_generate R.sizes h).relay_spec r x
theorem imports_length (R : Runs H) : ∀ r i j : Usize,
    nunatak.keygen.length .Import r i j ⦃ n => n.val = between importLength r.val i.val j.val ⦄ := (lengths_import R.sizes).spec
theorem imports_outbound (R : Runs H) : ∀ r i : Usize,
    nunatak.keygen.outbound .Import r i ⦃ n => n.val = outbound importLength r.val i.val ⦄ :=
  (lengths_import R.sizes).outbound_spec
theorem imports_relay (R : Runs H) : ∀ (r : Usize) replies, nunatak.keygen.relay .Import r replies ⦃ y =>
    Gives y (relayWith importLength 4 r.val (replies.val.map fun v => bytes v.val)) fun a b =>
      a.val.map (fun v => bytes v.val) = b ⦄ := (lengths_import R.sizes).relay_spec

end Refine.Nunatak.Keygen
