import Refine.GlazeLasting.Proof.Setup.Rows.Second
/-! # The sums of steps 8 and 10, the element of the MAC check, and the laws of a sender -/
noncomputable section
namespace Refine.GlazeLasting.Setup.Rows
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open Glaze (F)
open Refine.MoulinUnaided (Elt Opens RowsOf Stores f3_add f3_sub f3_scale f3_zero fp_from_i64)
open Trees (vec_at vec_mut sl_at arr_at arr_mut get_set)
attribute [local irreducible] Glaze.Runs

theorem second_sum [Arith.Laws] [Code.Laws] {a s x t T} (j : Usize) (h : SecondIs a s x) (hj : j.val < a.N) (ht : IsTable t T) (lT : T.length = 686) :
    s.sum j t ⦃ r => IsCols r (x.sum j.val T) ⦄ := by
  obtain ⟨-, -, ⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, f1, f2, -⟩ := h
  have lf := f1.length_eq; have rows := ht.1; have lr := a1.1
  unfold setup.rows.Second.sum
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine spec_bind (Code.Laws.dot _ _ _ _ 0#usize a1 ht (by simp; omega) (by omega)) fun A hA => spec_bind (Code.Laws.dot _ _ _ _ 0#usize b1 ht (by simp; omega) (by omega))
    fun B hB => spec_bind (Code.Laws.dot _ _ _ _ s.lanes.rows c1 ht (by omega) (by omega)) fun D hD => ?_
  step as ⟨i, hi⟩
  refine spec_bind (Code.Laws.row _ _ i ht (by omega)) fun M hM => ?_
  rw [lr, a2] at hD
  rw [show i.val = 685 by omega] at hM
  have fa : AreZ s.factors.val[j.val]!.val [x.factors[j.val]!.1, x.factors[j.val]!.2] := by
    rw [getElem!_pos s.factors.val _ (by omega), getElem!_pos x.factors _ (by omega)]; exact List.Forall₂.get f1 (by omega) (by omega)
  unfold setup.rows.Second.sum_loop
  refine index_loop _ (fun k (r : Std.Array zq.Zq 31#usize) => ∀ c : Fin 31, IsZ r.val[c.val]! (if c.val < k then x.sum j.val T c else Code.dot x.masks T 683 c)) _ _ _ _ (by simp)
    (fun c => by simpa using hD.get c) ?_ ?_
  · intro c it it' r hc e hr
    rw [columns_val] at hc
    have hc' : c.val < (31#usize).val := hc
    have old := hr ⟨c.val, hc⟩
    rw [if_neg (by simp)] at old
    simp only [setup.rows.Second.sum_loop.body, e, bind_tc_ok, uncurry_apply_pair, arr_mut r c hc', vec_at s.factors j (by omega), arr_at A c hc', arr_at B c hc', arr_at M c hc',
      arr_at _ 0#usize (show (0#usize).val < (2#usize).val by decide), arr_at _ 1#usize (show (1#usize).val < (2#usize).val by decide),
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    refine spec_bind (Arith.Laws.mul (fa.get! (i := 0) (by simp)) (hA.get' hc)) fun z3 h3 => spec_bind (Arith.Laws.mul (fa.get! (i := 1) (by simp)) (hB.get' hc)) fun z6 h6 =>
      spec_bind (Arith.Laws.add h3 h6) fun z7 h7 => spec_bind (Arith.Laws.add h7 (hM.get' hc)) fun z9 h9 => spec_bind (Arith.Laws.add_assign old h9) fun z h =>
      (spec_ok _).2 ⟨_, rfl, fun d => ?_⟩
    rw [Array.set_val_eq, get_set _ _ _ _ (by simpa using hc)]
    split
    · next q =>
      obtain rfl : d = ⟨c.val, hc⟩ := Fin.ext q
      rw [if_pos (by simp)]
      exact h.congr (by simp only [Second.sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_assoc]; rfl)
    · exact (hr d).congr (if_congr (by omega) rfl rfl)
  · intro it it' r e hr
    simp only [setup.rows.Second.sum_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, IsCols.of_get fun c => (hr c).congr (if_pos (by rw [columns_val]; exact c.2))⟩

theorem scaled (m : Moulin.F) (w : ℤ) : m * algebraMap Moulin.Fp Moulin.F (w : Moulin.Fp) = (w : F) • m := by rw [Algebra.smul_def, mul_comm]
variable [X : glaze_lasting.Ext]
theorem element_law {a s x f y R first} {S : RowsOf 1 8204} (w : Slice I64) (h : SecondIs a s x) (hf : FirstIs f y) (hS : Stores R first S) (lw : w.length = 12) :
    s.element f R w ⦃ o => Opens o first S (fun _ => x.factor y) fun _ => x.constant (ints w.val) ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, m1, m2⟩ := h
  obtain ⟨half, eh, hh⟩ := half_eq
  have lm := m1.length_eq; have := big32; have := lanes12
  have lw : w.val.length = 12 := lw
  have mac (l : ℕ) (hl : l < 12) : Elt s.mac.val[l]! (x.mac.getD l 0) := by
    rw [getElem!_pos s.mac.val _ (by omega), List.getD_eq_getElem _ _ (by omega)]; exact List.Forall₂.get m1 (by omega) (by omega)
  have lo : (alloc.vec.Vec.len f.omega).val = 12 * 8192 := by rw [← hf.2.2.2.1, ← hf.2.2.1, nats_length]; simp
  unfold setup.rows.Second.element
  step as ⟨n, hn⟩
  have hn : n.val = 8192 := by rw [hn, lo, lanes12]
  refine spec_bind (alloc.vec.from_elem_spec _ moulin_core.field.F3.ZERO n rfl) fun z ⟨z1, z2⟩ => ?_
  refine spec_bind (Pₘ := fun (r : setup.rows.Second × moulin_core.field.F3 × alloc.vec.Vec moulin_core.field.F3) => r.1 = s ∧ Elt r.2.1 (x.constant (ints w.val)) ∧
    r.2.2.val.length = 8192 ∧ ∀ i < 8192, Elt r.2.2.val[i]! (∑ l ∈ range 12, ((y.w l i : ℤ) : F) • x.mac.getD l 0)) ?_ ?_
  · unfold setup.rows.Second.element_loop0
    refine index_loop _ (fun k (r : setup.rows.Second × moulin_core.field.F3 × alloc.vec.Vec moulin_core.field.F3) => r.1 = s ∧
      Elt r.2.1 (-∑ l ∈ range k, (((ints w.val)[l]! : ℤ) : F) • x.mac.getD l 0) ∧
      r.2.2.val.length = 8192 ∧ ∀ i < 8192, Elt r.2.2.val[i]! (∑ l ∈ range k, ((y.w l i : ℤ) : F) • x.mac.getD l 0)) _ _ _ _ (by simp)
      ⟨rfl, by simpa using f3_zero, hn ▸ z2, fun i hi => by rw [z1, getElem!_pos (List.replicate _ _) i (by rw [List.length_replicate]; omega), List.getElem_replicate]; exact f3_zero⟩ ?_ ?_
    · rintro l it it' ⟨s', c, v⟩ hl e ⟨es, h1, h2, h3⟩
      dsimp only at es h1 h2 h3; subst s'
      rw [lanes12] at hl
      simp only [setup.rows.Second.element_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (Pₘ := fun (r : setup.rows.Second × alloc.vec.Vec moulin_core.field.F3) => r.1 = s ∧ r.2.val.length = 8192 ∧
        ∀ i < 8192, Elt r.2.val[i]! (∑ l ∈ range (l.val + 1), ((y.w l i : ℤ) : F) • x.mac.getD l 0)) ?_ ?_
      · unfold setup.rows.Second.element_loop0_loop0
        refine index_loop _ (fun k (r : alloc.vec.Vec moulin_core.field.F3) => r.val.length = 8192 ∧
          ∀ i < 8192, Elt r.val[i]! (∑ l ∈ range (if i < k then l.val + 1 else l.val), ((y.w l i : ℤ) : F) • x.mac.getD l 0)) _ _ _ _ (by simp) ⟨h2, by simpa using h3⟩ ?_ ?_
        · rintro i it it' r hi e ⟨r1, r2⟩
          simp only [setup.rows.Second.element_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, Std.lift, eh, vec_at r i (by omega), vec_mut r i (by omega),
            vec_at s.mac l (by omega)]
          refine spec_bind (Usize.mul_spec (by rw [hn]; omega)) fun i1 e1 => spec_bind (Usize.add_spec (by rw [e1, hn]; omega)) fun i2 e2 => ?_
          rw [e1, hn] at e2
          refine spec_bind (omega_at hf (by omega)) fun o ⟨o1, o2⟩ => ?_
          have c1 : (UScalar.hcast .I64 o).val = o.val := by rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
          have c2 : (UScalar.hcast .I64 half).val = 2 ^ 23 := by rw [UScalar.hcast_val_eq, hh]; rfl
          step as ⟨d, hd⟩
          have old := r2 _ (hn ▸ hi)
          rw [if_neg (by simp)] at old
          refine spec_bind (fp_from_i64 d) fun u hu => spec_bind (f3_scale (mac _ hl) hu) fun p hp => spec_bind (f3_add old hp) fun q hq =>
            (spec_ok _).2 ⟨_, rfl, by simpa using r1, fun k hk => ?_⟩
          rw [alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
          split
          · subst k
            rw [if_pos (by omega), sum_range_succ, First.w, ← e2, ← o1, ← c1, ← c2, ← hd, ← scaled]; exact hq
          · exact (r2 k hk).congr (by rw [if_congr (show k < i.val ↔ k < i.val + 1 by omega) rfl rfl])
        · rintro it it' r e ⟨r1, r2⟩
          simp only [setup.rows.Second.element_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
          exact (spec_ok _).2 ⟨_, rfl, rfl, r1, fun i hi => (r2 i hi).congr (by rw [if_pos (by omega)])⟩
      rintro ⟨s', v'⟩ ⟨es, g1, g2⟩
      dsimp only at es g1 g2; subst s'
      simp only [uncurry_apply_pair, vec_at s.mac l (by omega), sl_at w l (by omega), bind_tc_ok]
      refine spec_bind (fp_from_i64 _) fun u hu => spec_bind (f3_scale (mac _ hl) hu) fun p hp => spec_bind (f3_sub h1 hp) fun q hq =>
        (spec_ok _).2 ⟨_, rfl, rfl, hq.congr ?_, g1, g2⟩
      rw [sum_range_succ, scaled, neg_add', show (ints w.val)[l.val]! = w.val[l.val]!.val by simp [ints, lw, hl]]
    · rintro it it' ⟨s', c, v⟩ e q
      simp only [setup.rows.Second.element_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [lanes12] at q⟩
  rintro ⟨s', c, v⟩ ⟨es, h1, h2, h3⟩
  dsimp only at es h1 h2 h3; subst s'
  simp only [uncurry_apply_pair, Std.lift, bind_tc_ok]
  refine spec_bind (extend_spec' _ (fun _ => rfl) v _ (by rw [deref_val]; omega)) fun u hu => MoulinUnaided.combine_spec hS (show List.Forall₂ _ _ _ by simpa using h1) (MoulinUnaided.Upto.elts ⟨?_, fun k _ => ?_⟩)
  · rw [hu, deref_val, List.length_append]; omega
  · have := k.2
    have e : (k.modNat : Fin 8204).val = k.val := Nat.mod_eq_of_lt (by omega)
    rw [hu, deref_val, MoulinUnaided.flat, Second.factor, e]
    split
    · rw [List.getElem!_append_left _ _ _ (by omega)]; exact h3 _ ‹_›
    · rw [List.getElem!_append_right _ _ _ (by omega), h2]; exact mac _ (by omega)

omit X in
theorem first_sum [Code.Laws] {f x t T} (h : FirstIs f x) (ht : IsTable t T) (l : T.length = 686) : f.sum t ⦃ r => IsCols r (x.sum T) ⦄ :=
  Code.Laws.dot _ _ _ _ 0#usize h.1 ht (by rw [List.length_map, h.2.1, l]; decide) (by rw [List.length_map, h.2.1]; norm_num)
omit X in
theorem claim : Rows.Claim := by
  intro _ w G O _ _ _ _ _ _ _ _
  constructor
  · intros; apply own_law <;> assumption
  · intros; apply commit_law w <;> assumption
  · intros; apply first_law; assumption
  · intros; apply first_sum <;> assumption
  · intros; apply claims_law <;> assumption
  · intros; apply second_law <;> assumption
  · intros; apply second_sum <;> assumption
  · intros; apply element_law <;> assumption
  · intros; apply hashes_law w <;> assumption
  · intros; apply lasting_law <;> assumption
end Refine.GlazeLasting.Setup.Rows
