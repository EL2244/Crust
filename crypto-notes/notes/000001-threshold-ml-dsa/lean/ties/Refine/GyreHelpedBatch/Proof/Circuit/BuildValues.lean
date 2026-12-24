import Refine.GyreHelpedBatch.Proof.Circuit.BuildCubes
/-! # Rounds 4 and 12: the values and the digits -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open _root_.GyreHelped.Engine.Circuit hiding Natural Tables Prepares Counts Reads Degrees Live Draws
open _root_.GyreHelped.Ahead (BitPlace TritPlace)
open List (ofFn)

open Aeneas.Std.WP
variable [Wide] {κ : ℕ} {t : Fq} {A : Mat} {kid : Bytes} {τ : ℕ → Fq} {an : Ans κ} {r ph : ℕ} {x : circuit.Attempts}

omit [Wide] in
theorem IsLin.bare {s n} {L : Lin κ Fq} (h : IsLin t s (0 + L) n) : IsLin t s L n := h.to (by simp) (by simp) le_rfl
/-- The sum of the 23 bits of the picked candidates. -/
theorem value_loop (h : Inv t A kid τ an r ph x) (hr : 0 < r) (body) (picks : Slice Usize) (sm : alloc.vec.Vec Bool) (c : Usize)
    (pick : Fin κ → Cand) (hp : Row' picks c.val pick) (hc : c.val < sm.val.length)
    (hsame : sm.val[c.val]! = true → ∀ u u', pick u = pick u')
    (turn : ∀ i it it' s, nextOf it = ok (some i, it') → body (it, s) = do
      let b ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) sm c
      let w ← 1#u32 <<< i
      let s' ← x.add_picked s picks b c i w
      ok (.cont (it', s')))
    (stop : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (.done (x, s))) (s : shows.Show) (hs : IsLin t s (0 : Lin κ Fq) 0) :
    loop body (⟨0#usize, circuit.WIDTH⟩, s) ⦃ y s' => y = x ∧ s'.kind = s.kind ∧ IsLin t s' (Lin.total ((List.finRange 23).map fun b =>
      pickedLin (fun p => fresh τ (.bit p)) (dlt an) pick b (2 ^ b.val))) (2 ^ 20) ⦄ := by
  refine list_loop _ (List.finRange 23) Fin.val _ _ (by simp) (range0 (val_fin _) width_val) (fun p u => u.kind = s.kind ∧
    IsLin t u (0 + Lin.total (p.map fun b => pickedLin (fun p => fresh τ (.bit p)) (dlt an) pick b (2 ^ b.val))) (128 * p.length))
    _ _ ⟨rfl, hs.to (by simp) (by simp) (by simp)⟩ ?_ ?_
  · rintro i it it' u p d hd hi e ⟨k1, h1⟩
    have hl : p.length < 23 := by simpa using hd.length_le
    rw [turn i it it' u e]
    refine spec_bind (at_spec sm c hc) fun b hb => spec_bind (pow_is i (hi ▸ d.2)) fun w hw => ?_
    refine spec_bind (add_picked_spec h hr h1 (by omega) picks b c i pick hp (hb ▸ hsame) d hi hw) fun u' hu => ?_
    rw [hi] at hu
    exact (spec_ok _).2 ⟨_, rfl, hu.2.trans k1, (IsLin.snoc (x := d) hu.1).to rfl rfl (by simp; omega)⟩
  · rintro it it' u e ⟨k1, h1⟩
    rw [stop it it' u e]
    exact (spec_ok _).2 ⟨_, rfl, rfl, k1, h1.bare.to rfl rfl (by simp)⟩

theorem values_spec' (h : Inv t A kid τ an 4 0 x) (hd : x.dests.val = []) : x.values ⦃ Made t A kid τ an 4 ⦄ := by
  have := n1_val; have := n2_val
  unfold circuit.Attempts.values
  step as ⟨_, _⟩; step as ⟨_, _⟩
  let S (p : Fin (5 * 256)) : Nm := .inl (.xi p)
  let T (p : NK) : Nm := .inl (.r p)
  let G (p : Fin (5 * 256)) : Nm := .inl (.short p)
  refine spec_bind (Pₘ := fun (z : circuit.Attempts × alloc.vec.Vec shows.Show) =>
    Acc t A τ an x z.1 z.2.val ((List.finRange _).map S)) ?_ ?_
  · unfold circuit.Attempts.values_loop0
    refine list_loop _ (List.finRange (5 * 256)) Fin.val _ _ (by simp) (range0 (val_fin _) n1_val)
      (fun p (s : circuit.Attempts × _) => Acc t A τ an x s.1 s.2.val (p.map S)) _ _ (acc_nil hd) ?_ ?_
    · rintro j it it' ⟨y, v⟩ p c hp hj e ha
      have hl : p.map S ++ [S c] <+: names 4 := by rw [names]; exact pre1 hp S _ _
      have hy := ha.inv h ((List.prefix_append ..).trans hl)
      simp only [circuit.Attempts.values_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (lin_new (κ := κ) (t := t) _) fun a ha' => ?_
      refine spec_bind (value_loop hy (by omega) _ _ y.same_xi j _ (hj ▸ row_xi hy (by omega) c)
        (by rw [hy.fix.len.2.2.2.2.2.2.2.2.2.2.1, hj]; exact c.2) (fun e u u' => by rw [hj] at e; rw [(hy.picked (by omega)).sameX c e u u'])
        (fun i it it' s e => by simp only [circuit.Attempts.values_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair])
        (fun it it' s e => by simp only [circuit.Attempts.values_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]) a ha'.1) ?_
      rintro ⟨_, s⟩ ⟨rfl, hk, hs⟩
      refine spec_bind (keep_sum_acc h.fix ha _ hl rfl hs (hk.trans ha'.2) (.Xi j) (by simp [code, slot, hj])) ?_
      rintro ⟨y', v'⟩ h'
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h'⟩
    · rintro it it' ⟨y, v⟩ e ha
      simp only [circuit.Attempts.values_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, ha⟩
  rintro ⟨y1, v1⟩ ha1
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Pₘ := fun (z : circuit.Attempts × alloc.vec.Vec shows.Show) =>
    Acc t A τ an x z.1 z.2.val ((List.finRange _).map S ++ lK.map T)) ?_ ?_
  · unfold circuit.Attempts.values_loop1
    refine list_loop _ lK Fin.val _ _ (by simp) (range0 map_lK n2_val)
      (fun p (s : circuit.Attempts × _) => Acc t A τ an x s.1 s.2.val ((List.finRange _).map S ++ p.map T)) _ _
      (by rw [List.map_nil, List.append_nil]; exact ha1) ?_ ?_
    · rintro j it it' ⟨y, v⟩ p c hp hj e ha
      have hl : (List.finRange _).map S ++ p.map T ++ [T c] <+: names 4 := by rw [names]; exact pre2 hp T _ _
      have hy := ha.inv h ((List.prefix_append ..).trans hl)
      simp only [circuit.Attempts.values_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (lin_new (κ := κ) (t := t) _) fun a ha' => ?_
      refine spec_bind (value_loop hy (by omega) _ _ y.same_r j _ (hj ▸ row_r hy (by omega) c)
        (by rw [hy.fix.len.2.2.2.2.2.2.2.2.2.2.2.1, hj]; exact c.2) (fun e u u' => by rw [hj] at e; rw [(hy.picked (by omega)).sameR c e u u'])
        (fun i it it' s e => by simp only [circuit.Attempts.values_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair])
        (fun it it' s e => by simp only [circuit.Attempts.values_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]) a ha'.1) ?_
      rintro ⟨_, s⟩ ⟨rfl, hk, hs⟩
      refine spec_bind (keep_sum_acc h.fix ha _ hl rfl hs (hk.trans ha'.2) (.R j) (by simp [code, slot, hj])) ?_
      rintro ⟨y', v'⟩ h'
      exact (spec_ok _).2 ⟨_, rfl, by rw [List.map_append, ← List.append_assoc]; exact h'⟩
    · rintro it it' ⟨y, v⟩ e ha
      simp only [circuit.Attempts.values_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, ha⟩
  rintro ⟨y2, v2⟩ ha2
  simp only [Std.uncurry_apply_pair]
  unfold circuit.Attempts.values_loop2
  refine list_loop _ (List.finRange (5 * 256)) Fin.val _ _ (by simp) (range0 (val_fin _) n1_val) (fun p (s : circuit.Attempts × _) =>
    Acc t A τ an x s.1 s.2.val ((List.finRange _).map S ++ lK.map T ++ p.map G)) _ _
    (by rw [List.map_nil, List.append_nil]; exact ha2) ?_ ?_
  · rintro j it it' ⟨y, v⟩ p c hp hj e ha
    have hl : (List.finRange _).map S ++ lK.map T ++ p.map G ++ [G c] <+: names 4 := by rw [names]; exact pre3 hp G _
    have hy := ha.inv h ((List.prefix_append ..).trans hl)
    simp only [circuit.Attempts.values_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (short_of_spec hy (by omega) j c hj) fun s hs => ?_
    refine spec_bind (keep_sum_acc h.fix ha _ hl rfl hs.1 hs.2 (.Short j) (by simp [code, slot, hj])) ?_
    rintro ⟨y', v'⟩ h'
    exact (spec_ok _).2 ⟨_, rfl, by rw [List.map_append, ← List.append_assoc]; exact h'⟩
  · rintro it it' ⟨y, v⟩ e ha
    simp only [circuit.Attempts.values_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, ha.done h (h.drawn (by omega)) fun c => absurd rfl c⟩

omit [Wide] in
theorem IsLin.less {s n} {L P Q : Lin κ Fq} (h : IsLin t s (L + P + (-1 : Fq) • Q) n) : IsLin t s (L + (P - Q)) n :=
  h.to (by simp) (by simp; ring) le_rfl
theorem digits_spec' (h : Inv t A kid τ an 12 0 x) (hd : x.dests.val = []) : x.digits ⦃ Made t A kid τ an 12 ⦄ := by
  unfold circuit.Attempts.digits circuit.Attempts.with_wrap circuit.Attempts.digits_loop0
  simp only [bind_tc_ok]
  refine list_loop _ lK Fin.val _ _ (by simp) (range0 map_lK n2_val)
    (fun p (s : circuit.Attempts × _) => Acc t A τ an x s.1 s.2.val (p.map (.inl <| .e ·))) _ _ (acc_nil hd) ?_ ?_
  · rintro j it it' ⟨y, v⟩ p c hp hj e ha
    have hl : p.map (.inl <| .e ·) ++ [.inl (.e c)] <+: names 12 := by simpa [names] using hp.map (Sum.inl <| Kept.e ·)
    have hy := ha.inv h ((List.prefix_append ..).trans hl)
    have := c.2
    simp only [circuit.Attempts.digits_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, if_true]
    refine spec_bind (lin_new (κ := κ) (t := t) _) fun a ha' => ?_
    let T (i : Fin 4) : Lin κ Fq := rBit τ an c ⟨i.val, by omega⟩ (2 ^ i.val) - bitL τ an (.u c i) (2 ^ i.val)
    refine spec_bind (Pₘ := fun (z : circuit.Attempts × shows.Show) => z.1 = y ∧ z.2.kind = .Keep ∧
      IsLin t z.2 (Lin.total ((List.finRange 4).map T)) 516) ?_ ?_
    · unfold circuit.Attempts.digits_loop0_loop0
      refine list_loop _ (List.finRange 4) Fin.val _ _ (by simp) rfl
        (fun p u => u.kind = .Keep ∧ IsLin t u (0 + Lin.total (p.map T)) (129 * p.length)) _ _
        ⟨ha'.2, ha'.1.to (by simp) (by simp) (by simp)⟩ ?_ ?_
      · rintro i it it' u q d hq hi e ⟨k1, h1⟩
        have hl : q.length < 4 := by simpa using hq.length_le
        have := d.2
        simp only [circuit.Attempts.digits_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
        refine spec_bind (at_spec _ j (by rw [hy.fix.len.2.2.2.2.2.2.2.2.2.2.2.1]; omega)) fun b hb => ?_
        refine spec_bind (pow_is i (by omega)) fun w hw => ?_
        refine spec_bind (add_picked_spec hy (by omega) h1 (by omega) _ b j i _ (hj ▸ row_r hy (by omega) c)
          (fun e u u' => by rw [hb, hj] at e; rw [(hy.picked (by omega)).sameR c e u u']) ⟨d.val, by omega⟩ hi hw) fun u1 hu1 => ?_
        step as ⟨i2, e2⟩
        step as ⟨i3, e3⟩
        step as ⟨i4, e4⟩
        step as ⟨i5, e5⟩
        refine spec_bind (pow_is i (by omega)) fun w' hw' => spec_bind (neg_is hw') fun m hm => ?_
        refine spec_bind (add_bit_spec hy (by omega) hu1.1 (by omega) (.u c d) i5 (by simp only [bi]; omega) hm) fun u2 hu2 => ?_
        rw [bitLin_neg, hi] at hu2
        exact (spec_ok _).2 ⟨_, rfl, hu2.2.trans (hu1.2.trans k1), (IsLin.snoc (T := T) (x := d) hu2.1.less).to rfl rfl (by simp; omega)⟩
      · rintro it it' u e ⟨k1, h1⟩
        simp only [circuit.Attempts.digits_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
        exact (spec_ok _).2 ⟨_, rfl, rfl, k1, h1.bare⟩
    rintro ⟨_, s⟩ ⟨rfl, hk, hs⟩
    simp only [Std.uncurry_apply_pair]
    step as ⟨i, e1⟩
    step as ⟨i1, e2⟩
    step as ⟨i2, e3⟩
    step as ⟨i3, e4⟩
    refine spec_bind (neg_is one_is) fun m hm => ?_
    refine spec_bind (add_bit_spec hy (by omega) hs (by omega) (.test c 1) i3 (by simp only [bi, Fin.val_one]; omega) hm) fun s1 hs1 => ?_
    step as ⟨k, f1⟩
    step as ⟨k1, f2⟩
    step as ⟨k2, f3⟩
    step as ⟨k3, f4⟩
    refine spec_bind (add_bit_spec hy (by omega) hs1.1 (by omega) (.test c 2) k3 (by simp only [bi, Fin.val_two]; omega)
      (is_lit (n := 16) rfl (by norm_num [q]))) fun s2 hs2 => ?_
    rw [bitLin_neg] at hs2
    refine spec_bind (keep_sum_acc h.fix ha _ hl rfl (hs2.1.to rfl rfl (by norm_num)) (hs2.2.trans (hs1.2.trans hk)) (.E j)
      (by simp [code, slot, hj])) ?_
    rintro ⟨y', v'⟩ h'
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h'⟩
  · rintro it it' ⟨y, v⟩ e ha
    simp only [circuit.Attempts.digits_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, ha.done h (h.drawn (by omega)) fun c => absurd rfl c⟩
end Refine.GyreHelpedBatch.Attempt
