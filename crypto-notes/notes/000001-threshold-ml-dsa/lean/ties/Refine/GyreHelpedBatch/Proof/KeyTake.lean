import Refine.GyreHelpedBatch.Proof.KeyCircuit
/-! # What batch 1 takes from its openings -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)
open keycircuit
variable [Wide]

theorem nats_get {l : List Usize} {x : List ℕ} (h : nats l = x) {i : ℕ} (hi : i < x.length) : l[i]!.val = x.getD i 0 := by
  subst h
  rw [nats_length] at hi
  simp [nats, getElem!_pos l i hi, List.getD_eq_getElem?_getD, hi]
theorem byte_loop {τ bit : ℕ → Fq} {β : ℕ → Fq} {pl : List ℕ} (v : alloc.vec.Vec U32) (places scales rho) (hv : Holds v.val ((List.range 5920).map τ))
    (hp : nats places.val = pl) (hl : pl.length = 256) (hb : ∀ a ∈ pl, a < 264) (hs : Holds scales.val ((pl.map β).map (·⁻¹)))
    (hr : rho.val = List.replicate 32 0#u32) (e : ∀ i < 256, bit i = (1 + τ (pl.getD i 0) * (β (pl.getD i 0))⁻¹) * 2⁻¹) :
    KeyCircuit.take_first_loop2 ⟨0#usize, 256#usize⟩ v places scales rho ⦃ r =>
      Holds r.val (ofFn fun b : Fin 32 => Gyre.Circuit.number bit (8 * b) 8) ⦄ := by
  have vl : v.val.length = 5920 := by simpa using hv.length
  have sl : scales.val.length = 256 := by simpa [hl] using hs.length
  have pl' : places.val.length = 256 := by rw [← nats_length, hp, hl]
  unfold KeyCircuit.take_first_loop2
  refine index_loop _ (fun k (r : alloc.vec.Vec U32) => r.val.length = 32 ∧ ∀ b < 32,
    Is r.val[b]! (∑ j ∈ range 8, if 8 * b + j < k then 2 ^ j • bit (8 * b + j) else 0)) _ _ _ _ (by simp)
    ⟨by simp [hr], fun b hb => by
      rw [hr, getElem!_pos _ _ (by simpa using hb), List.getElem_replicate]; simp [Is]⟩ ?_ ?_
  · rintro i it it' x hi en ⟨h1, h2⟩
    have hi : i.val < 256 := hi
    have pi := nats_get hp (i := i.val) (by omega)
    have pb : pl.getD i.val 0 < 264 := by rw [List.getD_eq_getElem _ _ (by omega)]; exact hb _ (List.getElem_mem _)
    have si : Is scales.val[i.val]! (β (pl.getD i.val 0))⁻¹ := by
      have := hs.get (i := i.val) (by simp; omega)
      rwa [List.getElem_map, List.getElem_map, ← List.getD_eq_getElem _ 0] at this
    simp only [KeyCircuit.take_first_loop2.body, en, bind_tc_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    step with vec_get places i (by omega) as ⟨a, ha⟩
    step with vec_get v a (by rw [ha, pi]; omega) as ⟨b, hb'⟩
    step with vec_get scales i (by omega) as ⟨c, hc⟩
    step with mul_is (show Is b (τ (pl.getD i.val 0)) by rw [hb', ha, pi]; exact range_get hv (by omega)) (hc ▸ si) as ⟨d, hd⟩
    step with add_is (show Is 1#u32 1 from rfl) hd as ⟨f, hf⟩
    step with mul_is hf (show Is field.HALF 2⁻¹ by
      rw [show (2 : Fq)⁻¹ = (4190209 : ℕ) from (inv_eq_of_mul_eq_one_right (by decide +kernel))]
      exact is_lit _ _ (by simp [field.HALF]) (by decide)) as ⟨g, hg⟩
    step as ⟨k, hk⟩
    step with vec_get x k (by omega) as ⟨y, hy⟩
    step as ⟨m, hm⟩
    step as ⟨s, hs', _⟩
    have s8 : s.val = 2 ^ (i.val % 8) := by
      rw [hs', hm, Nat.shiftLeft_eq, one_mul]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide))) (by simp [U32.size, U32.numBits]))
    step with mul_is (is_lit s _ s8 (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide))) (by decide))) hg as ⟨z, hz⟩
    step with add_is (hy ▸ h2 k.val (by omega)) hz as ⟨u, hu⟩
    step as ⟨k', hk'⟩
    step as ⟨w, back, _, hback⟩
    refine ⟨_, rfl, by simp [hback, h1], fun b hb => ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq, get_set (by omega)]
    split_ifs with c
    · subst c
      convert hu using 1
      rw [hk', hk, ← e i.val hi, ← add_sum_erase _ _ (mem_range.2 (Nat.mod_lt i.val (by decide : 0 < 8))),
        ← add_sum_erase _ _ (mem_range.2 (Nat.mod_lt i.val (by decide : 0 < 8))), if_pos (by omega), if_neg (by omega), zero_add,
        add_comm, Nat.div_add_mod, nsmul_eq_mul]
      congr 1
      exact sum_congr rfl fun j hj => if_congr (by have := ne_of_mem_erase hj; have := mem_range.1 (mem_of_mem_erase hj); omega) rfl rfl
    · convert h2 b hb using 1
      exact sum_congr rfl fun j hj => if_congr (by have := mem_range.1 hj; omega) rfl rfl
  · rintro it it' x en ⟨h1, h2⟩
    simp only [KeyCircuit.take_first_loop2.body, en, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, holds_ofFn h1 fun b => ?_⟩
    convert h2 b b.2 using 1
    exact sum_congr rfl fun j hj => (if_pos (by have := mem_range.1 hj; have := b.2; simp; omega)).symm

theorem places_eq (good : ℕ → Prop) {p : ℕ → Prop} {n : ℕ} (m : ℕ) (h : ∀ j < n, good j ↔ p j) : Gyre.Circuit.places n m p =
    if m ≤ ((List.range n).filter fun j => good j).length then some (((List.range n).filter fun j => good j).getD · 0) else none := by
  rw [Gyre.Circuit.places, List.filter_congr (q := fun j => good j) fun j hj => by simp [h j (List.mem_range.1 hj)]]

theorem take_first_spec {τ sq : ℕ → Fq} {o : ℕ → Fin 1 → Fq} (t : Fq) (p : KeyCircuit) (outs : Slice shows.Out)
    (ht : Holds p.tape.val ((List.range 5920).map τ)) (hl : outs.val.length = 5904) (hv : p.void = false)
    (ho : ∀ t < 264, ∃ w q, outs.val[t]! = .Opened w q ∧ Holds w.val (ofFn (o t)))
    (hk : ∀ t < 5640, ∃ q, outs.val[264 + t]! = .Kept q ∧ Is q (sq t)) :
    p.take_first outs ⦃ p' => p'.round = p.round ∧ p'.tape = p.tape ∧ Holds p'.squares.val ((List.range 5640).map sq) ∧
      match Key.bits (At 1 t) 264 256 τ fun i => Key.lane (o i) with
      | none => p'.void = true
      | some bit => p'.void = false ∧ Holds p'.rho.val (ofFn fun b : Fin 32 => Gyre.Circuit.number bit (8 * b) 8) ⦄ := by
  have := Wide.max
  have := c_rho
  unfold KeyCircuit.take_first
  step with pick_bits p outs (by omega) ho _ _ (with_capacity_val _) (with_capacity_val _) as ⟨x, r, l, hp⟩
  obtain ⟨⟨b, e, hb⟩, h2, h3⟩ := hp
  dsimp only at e hb h2 h3
  subst e
  generalize hL : List.filter _ (List.range 264) = L at h2 h3
  have Lb : ∀ a ∈ L, a < 264 := fun a ha => List.mem_range.1 (List.mem_of_mem_filter (hL ▸ ha))
  step with c_trit as ⟨a, ha⟩
  step with c_trit as ⟨c, hc⟩
  have l1 (v : alloc.vec.Vec U32) (hv : v.val = []) : KeyCircuit.take_first_loop1 ⟨0#usize, c⟩ v outs ⦃ r =>
      Holds r.val ((List.range 5640).map sq) ⦄ := by
    unfold KeyCircuit.take_first_loop1
    refine spec_mono (push_loop _ (fun j s => Is s (sq j)) _ v hv ?_ ?_) fun r h => holds_range (h.1.trans hc) (hc ▸ h.2)
    · intro i it it' x hi e hx
      obtain ⟨q, e1, e2⟩ := hk i.val (by omega)
      simp only [KeyCircuit.take_first_loop1.body, e, bind_tc_ok]
      step as ⟨k, hk⟩
      step with slice_get outs k (by omega) as ⟨y, hy⟩
      rw [hy, show k.val = 264 + i.val by omega, e1]
      simp only [shows.Out.point, bind_tc_ok]
      step as ⟨x', hx'⟩
      exact ⟨q, x', e2, hx', rfl⟩
    · intro it it' x e
      simp [KeyCircuit.take_first_loop1.body, e]
  step with l1 _ (with_capacity_val _) as ⟨s, hs⟩
  have rl := h3.length
  rw [List.length_map, List.length_take] at rl
  have fin (h : ¬ Gyre.Circuit.AllSquares 264 fun i => Key.lane (o i)) : b = true := hb.2 (.inr (by simpa [Gyre.Circuit.AllSquares] using h))
  split
  · refine (spec_ok _).2 ⟨rfl, rfl, hs, ?_⟩
    unfold Key.bits
    split_ifs with c
    · rw [places_eq (fun j => IsSquare (Key.lane (o j)) ∧ Key.lane (o j) ≠ 0) _ fun j hj => and_iff_right (c j hj), hL, if_neg (by scalar_tac)]
      rfl
    · rfl
  · have big : 256 ≤ r.val.length := by scalar_tac
    step with inverses_spec r.deref (by rwa [deref_val]) (by rw [GyreHelped.Small, List.length_map, List.length_take]; omega) as ⟨sc, hsc⟩
    step as ⟨z, hz⟩
    step with byte_loop (bit := fun i => _) p.tape l sc z ht h2 (by rw [List.length_take]; omega)
      (fun a ha => Lb a (List.mem_of_mem_take ha)) hsc hz (fun _ _ => rfl) as ⟨rho, hr⟩
    refine ⟨hs, ?_⟩
    unfold Key.bits
    split_ifs with c
    · rw [places_eq (fun j => IsSquare (Key.lane (o j)) ∧ Key.lane (o j) ≠ 0) _ fun j hj => and_iff_right (c j hj), hL, if_pos (by omega)]
      refine ⟨by simpa [hv] using hb.not.2 (by simpa [hv, Gyre.Circuit.AllSquares] using c), ?_⟩
      convert hr using 3 with b
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.1 hj
      have := b.2
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show 8 * b.val + j < 256 by omega), at_one, smul_eq_mul]
      ring
    · exact fin c

theorem trits_eq {n m : ℕ} (t sq o : ℕ → Fq) (c : Gyre.Circuit.AllCubes n o) {L}
    (hL' : List.filter (fun j => @decide ((∃ y, y ^ 3 = o j) ∧ o j ≠ 0) (propDecidable _)) (List.range n) = L) (hm : m ≤ L.length) :
    ∃ trit, Key.trits n m t sq o = some trit ∧ ∀ i, trit i = (t (L.getD i 0) * (o (L.getD i 0) ^ 1862315)⁻¹ -
      sq (L.getD i 0) * ((o (L.getD i 0) ^ 1862315)⁻¹ * (o (L.getD i 0) ^ 1862315)⁻¹)) * (1898495 : Fq)⁻¹ := by
  have f (k x y r : Fq) : k • (r • x - r ^ 2 • y) = (x * r - y * (r * r)) * k := by
    simp only [smul_eq_mul]; ring
  rw [Key.trits, if_pos c, places_eq (fun j => (∃ y, y ^ 3 = o j) ∧ o j ≠ 0) _ fun j hj => and_iff_right (c j hj), hL', if_pos hm]
  exact ⟨_, rfl, fun i => f _ _ _ _⟩
theorem take_second_spec {τ sq : ℕ → Fq} {o : ℕ → Fin 1 → Fq} (p : KeyCircuit) (outs : Slice shows.Out)
    (ht : Holds p.tape.val ((List.range 5920).map τ)) (hs : Holds p.squares.val ((List.range 5640).map sq))
    (hl : outs.val.length = 5640) (hv : p.void = false)
    (ho : ∀ t < 5640, ∃ w q, outs.val[t]! = .Opened w q ∧ Holds w.val (ofFn (o t))) :
    p.take_second outs ⦃ p' => p'.round = p.round ∧ p'.tape = p.tape ∧ p'.rho = p.rho ∧
      match Key.trits 5640 5632 (fun i => τ (264 + i)) sq fun i => Key.lane (o i) with
      | none => p'.void = true
      | some trit => p'.void = false ∧ Holds p'.s.val ((List.range 2816).map (Gyre.Circuit.small trit)) ⦄ := by
  have := Wide.max
  have := c_rho
  have tl : p.tape.val.length = 5920 := by simpa using ht.length
  have sl : p.squares.val.length = 5640 := by simpa using hs.length
  unfold KeyCircuit.take_second
  step with c_coef as ⟨a1, _⟩
  step as ⟨a2, _⟩
  step with c_coef as ⟨a3, _⟩
  step as ⟨a4, _⟩
  step with c_trit as ⟨a5, h5⟩
  step with pick_trits p outs a5 h5 (by omega) ho _ _ (with_capacity_val _) (with_capacity_val _) as ⟨x, r, l, hp⟩
  obtain ⟨⟨b, e, hb⟩, h2, h3⟩ := hp
  dsimp only at e hb h2 h3
  subst e
  generalize hL : List.filter _ (List.range 5640) = L at h2 h3
  have Lb : ∀ a ∈ L, a < 5640 := fun a ha => List.mem_range.1 (List.mem_of_mem_filter (hL ▸ ha))
  step with c_coef as ⟨a6, _⟩
  step as ⟨a7, _⟩
  have rl := h3.length
  rw [List.length_map, List.length_take] at rl
  have fin (h : ¬ Gyre.Circuit.AllCubes 5640 fun i => Key.lane (o i)) : b = true := hb.2 (.inr (by simpa [Gyre.Circuit.AllCubes] using h))
  split
  · refine (spec_ok _).2 ⟨rfl, rfl, rfl, ?_⟩
    unfold Key.trits
    split_ifs with c
    · rw [places_eq (fun j => (∃ y, y ^ 3 = Key.lane (o j)) ∧ Key.lane (o j) ≠ 0) _ fun j hj => and_iff_right (c j hj), hL, if_neg (by scalar_tac)]
      rfl
    · rfl
  have big : 5632 ≤ r.val.length := by scalar_tac
  step with inverses_spec r.deref (by rwa [deref_val]) (by rw [GyreHelped.Small, List.length_map, List.length_take]; omega) as ⟨sc, hsc⟩
  generalize hpl : List.take 5632 L = pl at h2 hsc
  have pll : pl.length = 5632 := by rw [← hpl, List.length_take]; omega
  have plb : ∀ a ∈ pl, a < 5640 := fun a ha => Lb a (List.mem_of_mem_take (hpl ▸ ha))
  have scl : sc.val.length = 5632 := by simpa [pll] using hsc.length
  have ll : l.val.length = 5632 := by rw [← nats_length, h2, pll]
  step with c_coef as ⟨a8, _⟩
  step as ⟨a9, _⟩
  step with c_coef as ⟨a10, _⟩
  step as ⟨a11, h11⟩
  obtain ⟨trit, htrit⟩ : ∃ trit : ℕ → Fq, ∀ i, trit i = (τ (264 + pl.getD i 0) * (Key.lane (o (pl.getD i 0)) ^ 1862315)⁻¹ -
    sq (pl.getD i 0) * ((Key.lane (o (pl.getD i 0)) ^ 1862315)⁻¹ * (Key.lane (o (pl.getD i 0)) ^ 1862315)⁻¹)) * (1898495 : Fq)⁻¹ :=
    ⟨_, fun _ => rfl⟩
  have l1 (v : alloc.vec.Vec U32) (hv : v.val = []) : KeyCircuit.take_second_loop1 ⟨0#usize, a11⟩ { p with void := b } l sc v ⦃ p' r =>
      p' = { p with void := b } ∧ Holds r.val ((List.range 5632).map trit) ⦄ := by
    unfold KeyCircuit.take_second_loop1
    refine spec_mono (append_loop' _ id (fun x => ({ p with void := b }, x)) (fun j s => Is s (trit j)) _ v ?_ ?_) ?_
    · intro i it it' x hi e hx
      have pi := nats_get h2 (i := i.val) (by omega)
      have pb : pl.getD i.val 0 < 5640 := by rw [List.getD_eq_getElem _ _ (by omega)]; exact plb _ (List.getElem_mem _)
      have si : Is sc.val[i.val]! (Key.lane (o (pl.getD i.val 0)) ^ 1862315)⁻¹ := by
        have := hsc.get (i := i.val) (by simp; omega)
        rwa [List.getElem_map, List.getElem_map, ← List.getD_eq_getElem _ 0] at this
      simp only [KeyCircuit.take_second_loop1.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, id]
      step with vec_get l i (by omega) as ⟨a, ha⟩
      have av : a.val = pl.getD i.val 0 := ha ▸ pi
      step as ⟨k, hk⟩
      step with vec_get p.tape k (by omega) as ⟨y, hy⟩
      step with vec_get l i (by omega) as ⟨a', ha'⟩
      have av' : a'.val = pl.getD i.val 0 := ha' ▸ pi
      step with vec_get p.squares a' (by omega) as ⟨z, hz⟩
      step with vec_get sc i (by omega) as ⟨c, hc⟩
      step with mul_is (show Is y (τ (264 + pl.getD i.val 0)) by
        rw [hy, show k.val = 264 + pl.getD i.val 0 by omega]; exact range_get ht (by omega)) (hc ▸ si) as ⟨d1, g1⟩
      step with mul_is (hc ▸ si) (hc ▸ si) as ⟨d2, g2⟩
      step with mul_is (show Is z (sq (pl.getD i.val 0)) by rw [hz, av']; exact range_get hs pb) g2 as ⟨d3, g3⟩
      step with sub_is g1 g3 as ⟨d4, g4⟩
      step with mul_is g4 (show Is INVERSE_ROOT (1898495 : Fq)⁻¹ by
        rw [show (1898495 : Fq)⁻¹ = (4954113 : ℕ) from (inv_eq_of_mul_eq_one_right (by decide +kernel))]
        exact is_lit _ _ (by simp [INVERSE_ROOT]) (by decide)) as ⟨d5, g5⟩
      step as ⟨x', hx'⟩
      exact ⟨d5, x', (htrit _).symm ▸ g5, hx', rfl⟩
    · intro it it' x e
      simp [KeyCircuit.take_second_loop1.body, e]
    · rintro _ ⟨x, m, rfl, g1, g2, g3⟩
      rw [hv, List.nil_append] at g1
      exact ⟨rfl, g1 ▸ holds_range (by omega) fun i hi => g3 i (by omega)⟩
  step with l1 _ (with_capacity_val _) as ⟨p', tr, ep, htr⟩
  subst ep
  have trl : tr.val.length = 5632 := by rw [htr.length, List.length_map, List.length_range]
  step with c_coef as ⟨a12, _⟩
  step with c_coef as ⟨a13, h13⟩
  have l2 (v : alloc.vec.Vec U32) (hv : v.val = []) : KeyCircuit.take_second_loop2 ⟨0#usize, a13⟩ v tr ⦃ r =>
      Holds r.val ((List.range 2816).map (Gyre.Circuit.small trit)) ⦄ := by
    unfold KeyCircuit.take_second_loop2
    refine spec_mono (push_loop _ (fun j s => Is s (Gyre.Circuit.small trit j)) _ v hv ?_ ?_) fun r h => holds_range (h.1.trans h13) (h13 ▸ h.2)
    · intro i it it' x hi e hx
      simp only [KeyCircuit.take_second_loop2.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
      step as ⟨k, hk⟩
      step with vec_get tr k (by omega) as ⟨y, hy⟩
      step with mul_is (show Is 3#u32 ((3 : ℕ) : Fq) from is_lit _ _ rfl (by decide)) (hy ▸ range_get htr (i := k.val) (by omega)) as ⟨d1, g1⟩
      step as ⟨k1, hk1⟩
      step as ⟨k2, hk2⟩
      step with vec_get tr k2 (by omega) as ⟨z, hz⟩
      step with add_is g1 (hz ▸ range_get htr (i := k2.val) (by omega)) as ⟨d2, g2⟩
      step as ⟨x', hx'⟩
      refine ⟨d2, x', ?_, hx', rfl⟩
      rw [Gyre.Circuit.small, nsmul_eq_mul, ← hk, show k.val + 1 = k2.val by omega]
      exact g2
    · intro it it' x e
      simp [KeyCircuit.take_second_loop2.body, e]
  step with l2 _ (with_capacity_val _) as ⟨s, hs'⟩
  rw [wipe_list (d := 0#u32) (fun _ => rfl)]
  simp only [bind_tc_ok, spec_ok, true_and]
  by_cases c : Gyre.Circuit.AllCubes 5640 fun i => Key.lane (o i)
  · obtain ⟨trit', e1, e2⟩ := trits_eq (m := 5632) (fun i => τ (264 + i)) sq _ c hL (by omega)
    rw [e1]
    refine ⟨by simpa [hv] using hb.not.2 (by simpa [hv, Gyre.Circuit.AllCubes] using c), ?_⟩
    refine (congrArg (Holds _) (List.map_congr_left fun j hj => ?_)).mp hs'
    have := List.mem_range.1 hj
    have e (i : ℕ) (hi : i < 5632) : trit i = trit' i := by
      rw [htrit, e2, ← hpl, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
    rw [Gyre.Circuit.small, Gyre.Circuit.small, e _ (by omega), e _ (by omega)]
  · rw [Key.trits, if_neg c]
    exact fin c
end Refine.GyreHelpedBatch
