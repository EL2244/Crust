import Refine.GlazeSamples.Proof.Values.Ranges
/-! # Limbs -/
noncomputable section
namespace Refine.GlazeSamples.Score.Val
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
open Glaze (F fp fourOf ip Canon roundedUp)
open GlazeJoined (Words adjoined residues low high)
open GlazeJoined.Prover hiding equal_spec
open GlazeLasting.Relation (leafOf LeafOk)
open MoulinUnaided.Wire (Holding)
open _root_.Refine.MoulinUnaided (Word fp_add fp_sub fp_mul fp_reduce fp_centred fp_zero secret_new secret_deref)
open Rust.Scalar

theorem down_len : ∀ (ws : List ℤ) (v : ℤ), ws ≠ [] → (down ws v).length = ws.length
  | [], _, h => absurd rfl h
  | [_], _, _ => rfl
  | w :: x :: rest, v, _ => by rw [down, List.length_cons, down_len (x :: rest) _ (by simp)]; rfl
theorem down_cons (w : ℤ) {l : List ℤ} (h : l ≠ []) (v : ℤ) : down (w :: l) v =
    let d : ℤ := ((List.range 3).countP fun t : ℕ => 3 * l.sum + t * w < v : ℕ); d :: down l (v - d * w) := by
  obtain ⟨x, rest, rfl⟩ := List.exists_cons_of_ne_nil h; rfl
theorem limbs_len {r : Range} (h : Fine r) (v : ℤ) : (r.limbs v).length = r.weights.length := by
  rw [Range.limbs, List.length_reverse, down_len _ _ (by simpa using h.1), List.length_reverse]
theorem down_neg : ∀ (ws : List ℤ) (v : ℤ), (∀ w ∈ ws, 0 < w) → v < 0 → (down ws v).getLast? = some v
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl
  | w :: x :: rest, v, h, hv => by
    have s : 0 ≤ (x :: rest).sum := List.sum_nonneg fun y m => (h y (List.mem_cons_of_mem _ m)).le
    have z : ((List.range 3).countP fun t : ℕ => 3 * (x :: rest).sum + t * w < v) = 0 := List.countP_eq_zero.2 fun t _ => by
      have := mul_nonneg (Int.natCast_nonneg t) (h w List.mem_cons_self).le; simp only [decide_eq_true_eq]; omega
    have ih := down_neg (x :: rest) v (fun y m => h y (List.mem_cons_of_mem _ m)) hv
    rw [down, z, Nat.cast_zero, zero_mul, sub_zero, List.getLast?_cons, ih]; rfl
/-- A value below the least one misses its range. -/
theorem holds_least {r : Range} (h : Fine r) {v : ℤ} (k : r.Holds v) : r.least ≤ v := by
  by_contra c
  have s : 0 ≤ r.weights.sum := List.sum_nonneg fun y m => (h.2.2.1 y m).1.le
  have := down_neg r.weights.reverse (v - r.least) (fun y m => (h.2.2.1 y (List.mem_reverse.1 m)).1) (by omega)
  have e := k.1
  rw [Range.limbs, if_neg (by omega), List.getElem!_eq_getElem?_getD, ← List.head?_eq_getElem?, List.head?_reverse, this] at e
  simp at e; omega
theorem sum_le {l : List ℤ} (h : ∀ w ∈ l, 0 < w ∧ w ≤ 2 ^ 32) : 0 ≤ l.sum ∧ l.sum ≤ l.length * 2 ^ 32 :=
  ⟨List.sum_nonneg fun y m => (h y m).1.le, by simpa using List.sum_le_card_nsmul l (2 ^ 32) fun y m => (h y m).2⟩
theorem take_sum (l : List ℤ) (i : ℕ) (h : i < l.length) : (l.take (i + 1)).sum = (l.take i).sum + l[i] := List.sum_take_succ l i h

theorem signed64 : GlazeJoined.Prover.Signed core.iter.range.StepI64 := signed_of _ (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl
theorem limb_loop (ws : alloc.vec.Vec I64) (v below : I64) (i : Usize) (hi : i.val < ws.val.length) (hw : 0 < ws.val[i.val].val ∧ ws.val[i.val].val ≤ 2 ^ 32)
    (hb : 0 ≤ below.val ∧ below.val ≤ 2 ^ 38) : relation.values.spell_loop1_loop0 ⟨0#i64, 3#i64⟩ ws v below i 0#i64 ⦃ d => 0 ≤ d.val ∧ d.val ≤ 3 ∧
      (|v.val| < 2 ^ 62 → d.val = ((List.range 3).countP fun t : ℕ => below.val + t * ws.val[i.val].val < v.val : ℕ)) ⦄ := by
  unfold relation.values.spell_loop1_loop0
  refine signed_loop signed64 _ (fun k (d : I64) => 0 ≤ d.val ∧ d.val ≤ k ∧
    (|v.val| < 2 ^ 62 → d.val = ((List.range k).countP fun t : ℕ => below.val + t * ws.val[i.val].val < v.val : ℕ))) _ _ _ 3 rfl rfl _ (by simp) ?_ ?_
  · rintro t k it it' d ht hk e ⟨h0, h1, h2⟩
    simp only [relation.values.spell_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨w, ew⟩
    rw [← ew] at hw h2 ⊢
    have p : 0 ≤ t.val * w.val ∧ t.val * w.val ≤ 2 * 2 ^ 32 := ⟨by rw [ht]; exact mul_nonneg (by omega) hw.1.le, by nlinarith⟩
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    refine spec_bind (above_spec v b) ?_
    rintro s ⟨c, es, ec⟩
    refine (spec_ok _).2 ?_
    have q := sub64 d s (by rw [es, abs_lt]; split <;> omega)
    refine ⟨_, rfl, by rw [q, es]; split <;> omega, by rw [q, es]; split <;> omega, fun g => ?_⟩
    have ec := ec g (by rw [abs_lt]; omega)
    rw [q, es, h2 g, List.range_succ, List.countP_append, List.countP_singleton, ← ht, ← ea, ← eb]
    by_cases k : c
    · simp [k, ec.1 k]
    · simp [k, mt ec.2 k]
  · rintro it it' d e h
    simp only [relation.values.spell_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

section
variable {v : alloc.vec.Vec I64} {ws : List ℤ} (ews : ws = ints v.val) (len : ws.length ≤ 16) (pos : ∀ x ∈ ws, 0 < x ∧ x ≤ 2 ^ 32)
include len pos in
theorem part (k : ℕ) : 0 ≤ (ws.take k).sum ∧ (ws.take k).sum ≤ 2 ^ 36 := by
  have := sum_le (l := ws.take k) fun y m => pos y (List.mem_of_mem_take m)
  have l : ((ws.take k).length : ℤ) ≤ 16 := by simp; omega
  exact ⟨this.1, by nlinarith⟩
include ews len pos
theorem sum_loop : relation.values.spell_loop0 ⟨0#usize, v.len⟩ v 0#i64 ⦃ b => b.val = 3 * ws.sum ⦄ := by
  have lw : ws.length = v.val.length := by simp [ews, ints]
  unfold relation.values.spell_loop0
  refine index_loop _ (fun k (b : I64) => b.val = 3 * (ws.take k).sum) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' b hi e h
    have hi : i.val < v.val.length := hi
    simp only [relation.values.spell_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨x, ex⟩
    have gx : x.val = ws[i.val] := by simp [ex, ews, ints]
    have := pos _ (gx ▸ List.getElem_mem (lw ▸ hi)); have := part len pos i.val
    step as ⟨y, ey⟩
    step as ⟨z, ez⟩
    exact ⟨_, rfl, by rw [ez, ey, h, take_sum _ _ (lw ▸ hi), gx]; ring⟩
  · rintro it it' b e h
    simp only [relation.values.spell_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lw])] at h⟩
theorem limbs_loop (n0 : 0 < ws.length) (first : Usize) (w : Slice U64) (A B C : List F) (hw : Holding w.val (A ++ B ++ C)) (ha : A.length = first.val)
    (hb : B.length = ws.length) (u below : I64) (eb : below.val = 3 * ws.sum) : relation.values.spell_loop1 ⟨1#usize, v.len⟩ first v w u below ⦃ w' u' =>
      ∃ D, D.length + 1 = ws.length ∧ Holding w'.val (A ++ (B.take 1 ++ D) ++ C) ∧
        (|u.val| ≤ 2 ^ 60 + 2 ^ 35 → |u'.val| < 2 ^ 61 ∧ ∃ Z, D = residues Z ∧ u'.val :: Z = (down ws.reverse u.val).reverse) ⦄ := by
  have lw : ws.length = v.val.length := by simp [ews, ints]
  unfold relation.values.spell_loop1
  refine index_loop _ (fun k (x : Slice U64 × I64 × I64) => 1 ≤ k ∧ x.2.2.val = 3 * (ws.take (ws.length + 1 - k)).sum ∧ ∃ D, D.length + 1 = k ∧
    Holding x.1.val (A ++ (B.take (ws.length + 1 - k) ++ D) ++ C) ∧ (|u.val| ≤ 2 ^ 60 + 2 ^ 35 → |x.2.1.val| ≤ 2 ^ 60 + 2 ^ 35 + k * 2 ^ 34 ∧ ∃ Z, D = residues Z ∧
      (down (ws.take (ws.length + 1 - k)).reverse x.2.1.val).reverse ++ Z = (down ws.reverse u.val).reverse)) _ _ _ _ (by simp; omega)
    ⟨le_rfl, by simpa using eb, [], rfl, by simpa [List.take_of_length_le hb.le] using hw, fun g => ⟨by dsimp only; simp; omega, [], rfl, by simp⟩⟩ ?_ ?_
  · rintro k it it' ⟨x, u1, b⟩ hk e ⟨k1, h1, D, lD, h2, h3⟩
    have hk : k.val < v.val.length := hk
    dsimp only at h1 h2 h3
    simp only [relation.values.spell_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift, moulin_core.field.Fp.residue]
    step as ⟨i, ei⟩
    have vi : i.val + k.val = ws.length := by simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at ei; omega
    rw [show ws.length + 1 - k.val = i.val + 1 by omega] at h1 h2 h3
    rw [show ws.length + 1 - (k.val + 1) = i.val by omega]
    have hi : i.val < ws.length := by omega
    step as ⟨y, ey⟩
    have gy : y.val = ws[i.val] := by simp [ey, ews, ints]
    have py := pos _ (gy ▸ List.getElem_mem hi); have := part len pos i.val
    rw [take_sum _ _ hi, ← gy] at h1
    step as ⟨y3, e3⟩
    step as ⟨b1, e1⟩
    have vb : b1.val = 3 * (ws.take i.val).sum := by omega
    step with limb_loop v u1 b1 i (by omega) (ey ▸ py) (by omega) as ⟨d, d0, d3, ed⟩
    step as ⟨y', ey'⟩
    rw [← ey] at ey' ed; subst y'
    have lx := held_len h2
    simp only [List.length_append, List.length_take, min_eq_left (show i.val + 1 ≤ B.length by omega)] at lx
    have := x.property
    step as ⟨j, ej⟩
    step as ⟨x', ex⟩
    have vd : ((IScalar.hcast .U64 d).val : ℤ) = d.val := hcastU d d0
    have wd : Word (IScalar.hcast .U64 d) (d.val : F) := by have := small_word (IScalar.hcast .U64 d) (by omega); rwa [← Int.cast_natCast, vd] at this
    refine ⟨_, rfl, by omega, vb, (d.val : F) :: D, by simp [lD], ?_, fun g => ?_⟩
    · have := held_set h2 j.val wd
      rw [ej, ← ha, set_mid _ _ _ _ (by simp; omega), take_succ' _ _ (by omega), List.append_assoc (B.take _), List.set_append_right _ _ (by simp)] at this
      rw [ex, Slice.set_val_eq, ej, ← ha]
      simpa [min_eq_left (show i.val ≤ B.length by omega)] using this
    · obtain ⟨bu, Z, eZ, hz⟩ := h3 g
      have bu := abs_le.1 bu
      have p : 0 ≤ d.val * y.val ∧ d.val * y.val ≤ 3 * 2 ^ 32 := ⟨mul_nonneg d0 py.1.le, mul_le_mul d3 py.2 py.1.le (by norm_num)⟩
      have m := mul64 d y (by rw [abs_lt]; omega)
      have q := sub64 u1 (core.num.I64.wrapping_mul d y) (by rw [m, abs_lt]; omega)
      have ed := ed (by rw [abs_lt]; omega)
      refine ⟨by dsimp only; rw [q, m, abs_le]; omega, d.val :: Z, eZ ▸ rfl, ?_⟩
      rw [take_succ' _ _ hi, List.reverse_append, List.reverse_singleton, List.singleton_append,
        down_cons _ (List.length_pos_iff.1 (by rw [List.length_reverse, List.length_take]; omega)), List.sum_reverse, ← vb, ← gy] at hz
      dsimp only at hz ⊢
      rw [← ed] at hz
      rw [← hz, q, m]; simp
  · rintro it it' ⟨x, u1, b⟩ e ⟨-, -, D, lD, h2, h3⟩
    simp only [relation.values.spell_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    have n : (v.len : Usize).val = ws.length := by simp [lw]
    rw [n, Nat.add_sub_cancel_left] at h2 h3
    refine (spec_ok _).2 ⟨_, rfl, D, n ▸ lD, h2, fun g => ?_⟩
    obtain ⟨bu, Z, z1, z2⟩ := h3 g
    refine ⟨by have := abs_le.1 bu; rw [abs_lt]; dsimp only at this ⊢; omega, Z, z1, ?_⟩
    rw [take_succ' _ 0 n0] at z2; exact z2
end

theorem spell_spec (value : I64) (r : relation.values.Range) (hr : Fine (rangeOf r)) (w : Slice U64) (A B C : List F) (hw : Holding w.val (A ++ B ++ C))
    (ha : A.length = r.first.val) (hb : B.length = (rangeOf r).weights.length) : relation.values.spell value r w ⦃ off w' => ∃ B', B'.length = B.length ∧
      Holding w'.val (A ++ B' ++ C) ∧ (|value.val| < 2 ^ 60 → B' = residues ((rangeOf r).limbs value.val) ∧ (off.val = 0 ↔ (rangeOf r).Holds value.val)) ⦄ := by
  obtain ⟨ne, len, pos, least, free⟩ := id hr
  simp only [rangeOf] at ne len pos least free hb
  obtain ⟨ws, ews⟩ : ∃ ws, ws = ints r.weights.val := ⟨_, rfl⟩
  rw [← ews] at ne len pos hb
  have n0 : 0 < ws.length := List.length_pos_iff.2 ne
  have least := abs_le.1 least
  unfold relation.values.spell
  simp only [lift, bind_tc_ok]
  refine spec_bind (sum_loop ews len pos) fun below eb => spec_bind (above_spec (core.num.I64.wrapping_sub value r.least) below) ?_
  rintro s ⟨c, es, ec⟩
  have all := part len pos ws.length; rw [List.take_length] at all
  have v1 : |value.val| < 2 ^ 60 → (core.num.I64.wrapping_sub (core.num.I64.wrapping_sub value r.least) (s &&& r.free)).val =
      if 3 * ws.sum < value.val - r.least.val then value.val - r.least.val - r.free.val else value.val - r.least.val := fun g => by
    have g := abs_lt.1 g
    have a := sub64 value r.least (by rw [abs_lt]; omega)
    have ec := ec (by rw [a, abs_lt]; omega) (by rw [abs_lt]; omega)
    have b := (sign_and es r.free).1
    rw [sub64 _ _ (by rw [a, b, abs_lt]; split <;> omega), a, b, if_congr ec rfl rfl, a, eb]; split <;> simp
  clear ec
  generalize core.num.I64.wrapping_sub (core.num.I64.wrapping_sub value r.least) (s &&& r.free) = v at v1 ⊢
  refine spec_bind (limbs_loop ews len pos n0 r.first w A B C hw ha hb v below eb) ?_
  rintro ⟨w1, v2⟩ ⟨D, lD, h1, h2⟩
  simp only [uncurry_apply_pair]
  refine spec_bind (residue_any v2) ?_
  rintro f ⟨u, hf, eu⟩
  have l1 := held_len h1
  simp only [List.length_append, List.length_take, min_eq_left (show 1 ≤ B.length by omega)] at l1
  step as ⟨w2, e2⟩
  step as ⟨q, eq⟩
  refine ⟨u :: D, by simp; omega, ?_, fun g => ?_⟩
  · have := held_set h1 r.first.val hf
    rw [← Nat.add_zero r.first.val, ← ha, set_mid _ _ _ _ (by simp; omega), take_succ' _ 0 (by omega)] at this
    rw [e2, Slice.set_val_eq, ← ha]; simpa using this
  · obtain ⟨b, Z, rfl, hz⟩ := h2 (by have := abs_lt.1 g; rw [v1 g, abs_le]; split <;> omega)
    have hz : v2.val :: Z = (rangeOf r).limbs value.val := by rw [hz, v1 g, ews]; rfl
    rw [Range.Holds, ← hz, eu b, hcast_zero, eq, shr_eq]
    exact ⟨rfl, by simp; omega⟩

end Refine.GlazeSamples.Score.Val
