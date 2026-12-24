import Refine.GlazeSamples.Proof.Values.Base
/-! # The values of a leaf, the shell and the form -/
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

/-- A loop that writes the list X at the places after A, one a turn. -/
theorem fill {β : Type} (body : Span × Slice U64 → Result (ControlFlow (Span × Slice U64) β)) (out : Slice U64 → β) (n : Usize) (w : Slice U64) (A X R : List F)
    (hn : X.length = n.val) (hr : n.val ≤ R.length) (hw : Holding w.val (A ++ R))
    (hs : ∀ (i : Usize) it it' (s : Slice U64), i.val < n.val → nextOf it = ok (some i, it') → A.length + i.val < s.length →
      body (it, s) ⦃ r => ∃ (j : Usize) (f : U64), j.val = A.length + i.val ∧ Word f X[i.val]! ∧ r = cont (it', s.set j f) ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (done (out s))) :
    loop body (⟨0#usize, n⟩, w) ⦃ r => ∃ s, r = out s ∧ Holding s.val (A ++ X ++ R.drop n.val) ⦄ := by
  refine index_loop _ (fun k (s : Slice U64) => Holding s.val (A ++ X.take k ++ R.drop k)) _ _ _ _ (by simp) (by simpa using hw) ?_ ?_
  · intro i it it' s hi e h
    have l := held_len h
    simp only [List.length_append, List.length_take, List.length_drop] at l
    refine spec_mono (hs i it it' s hi e (by simp only [Slice.length]; omega)) ?_
    rintro _ ⟨j, f, ej, hf, rfl⟩
    refine ⟨_, rfl, ?_⟩
    have := held_set h j.val hf
    rw [List.set_append_right _ _ (by simp; omega), List.drop_eq_getElem_cons (by omega),
      show j.val - (A ++ X.take i.val).length = 0 by simp; omega, List.set_cons_zero, getElem!_pos X _ (by omega)] at this
    rw [Slice.set_val_eq, take_succ' _ _ (by omega)]; simpa only [List.append_assoc, List.singleton_append] using this
  · intro it it' s e h
    rw [hd it it' s e]
    exact (spec_ok _).2 ⟨_, rfl, s, rfl, by rwa [List.take_of_length_le hn.le] at h⟩
theorem res_get (l : List I32) (i : ℕ) (h : i < l.length) : (residues (ints l))[i]! = (l[i].val : F) := by
  rw [getElem!_pos _ _ (by simpa [residues, ints] using h)]; simp [residues, ints]
theorem cast_res (x : I32) : relation.values.residue (IScalar.cast .I64 x) ⦃ r => Word r (x.val : F) ⦄ := by
  have := residue_spec (IScalar.cast .I64 x) (by have := bnd32 x; rw [cast64, abs_lt]; omega); rwa [cast64] at this
theorem lift_fp (x : glaze_proof.field.Fp) (h : Canon x) {β : Type} (k : U64 → Result β) {P : β → Prop} (hk : ∀ f, Word f (fp x) → k f ⦃ r => P r ⦄) :
    (do let i ← glaze_proof.field.Fp.to_u64 x; let f ← moulin_core.field.Fp.reduce i; k f) ⦃ r => P r ⦄ :=
  spec_bind (Glaze.to_u64_spec x h) fun i e => spec_bind (fp_reduce i) fun f hf => hk f (by rwa [e, ZMod.natCast_zmod_val] at hf)
theorem four_get (a : Std.Array glaze_proof.field.Fp 4#usize) (j : Fin 4) : fourOf a j = fp (a.val[j.val]'(by simp)) := by
  simp only [fourOf, Glaze.four]; rw [getElem!_pos _ _ (by simp), List.getElem_map]
theorem dim : relation.values.DIM.val = 257 := by simp [relation.values.DIM]
theorem leaf_len (kappa : Std.Array I32 128#usize) (x : glaze_lasting.relation.Pre) : (leafValues (ints kappa.val) (leafOf x)).length = 400 := by
  simp [leafValues, leafOf, residues, ints, bits]
theorem leaf_spec (kappa : Std.Array I32 128#usize) (x : glaze_lasting.relation.Pre) (w : Slice U64) (v : List F) (hx : LeafOk x) (hw : Holding w.val v) (hv : 400 ≤ v.length) :
    relation.values.leaf kappa x w ⦃ r => Holding r.val (leafValues (ints kappa.val) (leafOf x) ++ v.drop 400) ⦄ := by
  have D := dim
  have la : (residues (ints x.a.val)).length = 257 := by simp [residues, ints]
  have lk : (residues (ints kappa.val)).length = 128 := by simp [residues, ints]
  unfold relation.values.leaf relation.values.leaf_loop0 relation.values.leaf_loop1 relation.values.leaf_loop2 relation.values.leaf_loop3
  refine spec_bind (fill _ (x, ·) _ w [] (residues (ints x.a.val)) v (by omega) (by omega) hw (fun i it it' s hi e l => ?_) fun it it' s e => ?_) ?_
  · simp only [relation.values.leaf_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    have := s.property; have A : relation.values.at.A.val = 0 := by simp [relation.values.at.A]
    step as ⟨y, ey⟩
    step with cast_res y as ⟨f, hf⟩
    step as ⟨j, ej⟩
    step as ⟨s', es⟩
    exact ⟨j, f, by simpa [A] using ej, by rwa [res_get _ _ (by simp; omega), ← ey], by rw [es]⟩
  · simp only [relation.values.leaf_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
  rintro _ ⟨w1, rfl, h1⟩
  simp only [uncurry_apply_pair]
  rw [List.nil_append, D] at h1
  refine spec_bind (fill _ id _ w1 _ (residues (ints kappa.val)) _ lk (by simp; omega) h1 (fun i it it' s hi e l => ?_) fun it it' s e => ?_) ?_
  · simp only [relation.values.leaf_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    have := s.property; have A : relation.values.at.KAPPA.val = 257 := by simp [relation.values.at.KAPPA]
    simp only [Slice.length, la] at l
    step as ⟨y, ey⟩
    step with cast_res y as ⟨f, hf⟩
    step as ⟨j, ej⟩
    step as ⟨s', es⟩
    exact ⟨j, f, by omega, by rwa [res_get _ _ (by simpa using hi), ← ey], by rw [es]⟩
  · simp only [relation.values.leaf_loop1.body, e, bind_tc_ok, uncurry_apply_pair, id]
  rintro w2 ⟨_, rfl, h2⟩
  refine spec_bind (fill _ (x, ·) _ w2 _ (bits (leafOf x).j.1 ++ bits (leafOf x).j.2) _ (by simp [bits]) (by simp; omega) h2 (fun i it it' s hi e l => ?_) fun it it' s e => ?_) ?_
  · simp only [relation.values.leaf_loop2.body, e, bind_tc_ok, uncurry_apply_pair, lift, moulin_core.field.Fp.residue]
    have := s.property; have A : relation.values.at.BITS.val = 385 := by simp [relation.values.at.BITS]
    have hi : i.val < 10 := hi
    simp only [Slice.length, List.length_append, la, lk] at l ⊢
    step as ⟨q, eq⟩
    step as ⟨y, ey⟩
    step as ⟨m, em⟩
    step as ⟨z, ez⟩
    step as ⟨j, ej⟩
    step as ⟨s', es⟩
    refine ⟨j, _, by omega, ?_, by rw [es]⟩
    have vb : (UScalar.cast .U64 (z &&& 1#u8)).val = (y.val.testBit m.val).toNat := by
      rw [show (UScalar.cast .U64 (z &&& 1#u8)).val = (z &&& 1#u8).val by simp, UScalar.val_and, ez, Nat.testBit, Nat.and_comm]
      show _ &&& _ = _
      have := Nat.and_le_left (n := 1) (m := y.val >>> m.val)
      by_cases c : 1 &&& y.val >>> m.val = 0
      · exact c.trans (by rw [c]; rfl)
      · have c1 : 1 &&& y.val >>> m.val = 1 := by omega
        exact c1.trans (by rw [c1]; rfl)
    have wb := small_word (UScalar.cast .U64 (z &&& 1#u8)) (by rw [vb]; exact (Bool.toNat_le _).trans (by omega))
    rw [vb, ey, em] at wb
    have cs : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 := by omega
    rcases cs with k | k | k | k | k | k | k | k | k | k <;> simpa [k, eq, bits, leafOf, List.range_succ] using wb
  · simp only [relation.values.leaf_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
  rintro _ ⟨w3, rfl, h3⟩
  simp only [uncurry_apply_pair]
  refine lift_fp x.e (hx _ List.mem_cons_self) _ fun f hf => ?_
  have l3 := held_len h3
  have E : relation.values.at.E.val = 395 := by simp [relation.values.at.E]
  have lb (j : ℕ) : (bits j).length = 5 := by simp [bits]
  simp only [List.length_append, List.length_drop, la, lk, lb, List.drop_drop] at l3 h3
  step as ⟨w4, e4⟩
  have h4 := held_set h3 relation.values.at.E.val hf
  rw [List.set_append_right _ _ (by simp [la, lk, lb, E]), List.drop_eq_getElem_cons (by simp; omega), show _ - _ = 0 by simp [la, lk, lb, E], List.set_cons_zero,
    ← Slice.set_val_eq, ← e4, List.append_cons] at h4
  refine spec_mono (fill _ id _ w4 _ (List.ofFn (leafOf x).mu) _ (by simp) (by simp; omega) h4 (fun i it it' s hi e l => ?_) fun it it' s e => ?_) ?_
  · simp only [relation.values.leaf_loop3.body, e, bind_tc_ok, uncurry_apply_pair]
    have := s.property; have A : relation.values.at.MU.val = 396 := by simp [relation.values.at.MU]
    have hi : i.val < 4 := hi
    simp only [Slice.length, List.length_append, la, lk, lb, List.length_singleton] at l ⊢
    step as ⟨y, ey⟩
    refine lift_fp y (hx _ (List.mem_cons_of_mem _ (ey ▸ List.getElem_mem _))) _ fun g hg => ?_
    step as ⟨j, ej⟩
    step as ⟨s', es⟩
    refine ⟨j, g, by omega, ?_, by rw [es]⟩
    rw [show (leafOf x).mu = fourOf x.mu from rfl, getElem!_pos _ _ (by simpa using hi), List.getElem_ofFn, four_get, ← ey]; exact hg
  · simp only [relation.values.leaf_loop3.body, e, bind_tc_ok, uncurry_apply_pair, id]
  · rintro w5 ⟨_, rfl, h5⟩
    simpa [leafValues, leafOf] using h5

theorem table_le : (∀ s < 63, low[s]! < 2 ^ 15) ∧ ∀ s < 63, high[s]! < 2 ^ 15 := by
  unfold low high glaze.tables.LOW glaze.tables.HIGH; constructor <;> decide +kernel
def firstOf (s : Input) (x : GlazeLasting.Merged.Leaf) : ℕ := (x.j.1 + s.shifts.1) % 32
def shellOf (s : Input) (x : GlazeLasting.Merged.Leaf) : ℕ := if firstOf s x = 31 then 31 + (x.j.2 + s.shifts.2) % 32 else firstOf s x
theorem shell_lt (s x) : shellOf s x < 63 := by unfold shellOf firstOf; split <;> omega
theorem shell_spec (s : relation.Statement) (x : glaze_lasting.relation.Pre) : relation.values.shell s x ⦃ r => ints r.val =
    [if firstOf (input s) (leafOf x) = 31 then 1 else 0, (low[shellOf (input s) (leafOf x)]! : ℤ), (high[shellOf (input s) (leafOf x)]! : ℤ)] ⦄ := by
  have ls := shell_lt (input s) (leafOf x)
  unfold relation.values.shell
  simp only [lift, bind_tc_ok]
  have b8 (y : U8) : y.val < 2 ^ 8 := y.hBounds
  have low5 (a b : U8) : (core.num.I64.wrapping_add (UScalar.hcast .I64 a) (UScalar.hcast .I64 b) &&& 31#i64).val = ((a.val + b.val) % 32 : ℕ) := by
    have := b8 a; have := b8 b
    rw [and_low' _ _ (k := 5) (by simp) rfl, add64 _ _ (by rw [hcast8, hcast8, abs_lt]; omega), hcast8, hcast8]; simp
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  step as ⟨a', ea'⟩
  step as ⟨b', eb'⟩
  have v1 := low5 a b; have v2 := low5 a' b'
  have q1 : (a.val + b.val) % 32 = firstOf (input s) (leafOf x) := by simp [firstOf, leafOf, input, ea, eb]
  have q2 : (a'.val + b'.val) % 32 = ((leafOf x).j.2 + (input s).shifts.2) % 32 := by simp [leafOf, input, ea', eb']
  rw [q1] at v1; rw [q2] at v2
  generalize core.num.I64.wrapping_add (UScalar.hcast .I64 a) _ &&& 31#i64 = f1 at v1 ⊢
  generalize core.num.I64.wrapping_add (UScalar.hcast .I64 a') _ &&& 31#i64 = f2 at v2 ⊢
  step with equal_spec f1 31#i64 as ⟨top, et⟩
  have lt : firstOf (input s) (leafOf x) < 32 := Nat.mod_lt _ (by omega)
  have vt : top.val = if firstOf (input s) (leafOf x) = 31 then 1 else 0 := by rw [et, v1]; exact if_congr (by show (_ : ℤ) = 31 ↔ _; omega) rfl rfl
  have vn : (core.num.I64.wrapping_add f1 (core.num.I64.wrapping_mul top f2)).val = shellOf (input s) (leafOf x) := by
    have m := mul64 top f2 (by rw [vt, v2, abs_lt]; split <;> omega)
    rw [add64 _ _ (by rw [m, vt, v1, v2, abs_lt]; split <;> omega), m, vt, v1, v2, shellOf]; split <;> omega
  generalize core.num.I64.wrapping_add f1 _ = named at vn
  generalize shellOf _ _ = sh at ls vn
  rw [← vt]
  unfold relation.values.shell_loop
  have n63 : (Slice.len glaze.tables.LOW.to_slice).val = 63 := by simp
  refine index_loop _ (fun k (o : Std.Array I64 3#usize) => ints o.val = [top.val, if sh < k then (low[sh]! : ℤ) else 0, if sh < k then (high[sh]! : ℤ) else 0])
    _ _ _ _ (by simp) (by simp [ints]) ?_ ?_
  · intro i it it' o hi e h
    rw [n63] at hi
    obtain ⟨o0, o1, o2, eo⟩ := List.length_eq_three.1 o.property
    simp only [ints, eo, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    simp only [relation.values.shell_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step with equal_spec (UScalar.hcast .I64 i) named as ⟨u, eu⟩
    have vu : u.val = if i.val = sh then 1 else 0 := by rw [eu, hcastS _ (by omega), vn]; exact if_congr (by omega) rfl rfl
    have one (c : I64) (t : U32) (T : List ℕ) (ht : t.val = T[i.val]!) (b : ∀ s < 63, T[s]! < 2 ^ 15) (hc : c.val = if sh < i.val then (T[sh]! : ℤ) else 0) :
        (core.num.I64.wrapping_add c (core.num.I64.wrapping_mul u (UScalar.hcast .I64 t))).val = if sh < i.val + 1 then (T[sh]! : ℤ) else 0 := by
      have := b _ hi; have := b _ ls
      have m := mul64 u (UScalar.hcast .I64 t) (by rw [vu, hcast32, abs_lt]; split <;> omega)
      rw [add64 _ _ (by rw [m, vu, hcast32, hc, abs_lt]; split_ifs <;> omega), m, vu, hcast32, hc, ht]
      by_cases k : i.val = sh
      · simp [k]
      · split_ifs <;> omega
    step as ⟨c1, e1⟩
    step as ⟨t1, g1⟩
    step as ⟨p1, f1⟩
    step as ⟨c2, e2⟩
    step as ⟨t2, g2⟩
    step as ⟨p2, f2⟩
    refine ⟨_, rfl, ?_⟩
    have a1 := one c1 t1 low (by rw [g1, low, getElem!_pos _ _ (by simpa [nats] using hi)]; simp [nats]) table_le.1 (by rw [e1, ← h.2.1]; simp [eo])
    have a2 := one c2 t2 high (by rw [g2, high, getElem!_pos _ _ (by simpa [nats] using hi)]; simp [nats]) table_le.2 (by rw [e2, ← h.2.2]; simp [f1, eo])
    rw [← a1, ← a2, ← h.1, f2, f1]; simp [ints, eo]
  · intro it it' o e h
    simp only [relation.values.shell_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [ls] using h⟩

theorem form_spec (m : Slice I16) (k : Slice I64) (a : Std.Array I32 257#usize) (hm : m.length = 257 * 257) (hk : k.length = 257)
    (rows : ∀ t < 257, ∑ i ∈ range 257, |(ints m.val)[257 * t + i]!| < 2 ^ 16) : relation.values.form m k a ⦃ r => (∀ v ∈ ints a.val, |v| ≤ 2 ^ 13) →
      (∀ v ∈ ints k.val, |v| ≤ 2 ^ 21) → r.val = form (ints m.val) (ints k.val) (ints a.val) ∧ |r.val| ≤ 257 * 2 ^ 50 ⦄ := by
  have D := dim
  have big := usize_big
  have hm : m.val.length = 257 * 257 := hm
  have hk : k.val.length = 257 := hk
  unfold relation.values.form relation.values.form_loop0
  refine index_loop _ (fun j (o : I64) => (∀ v ∈ ints a.val, |v| ≤ 2 ^ 13) → (∀ v ∈ ints k.val, |v| ≤ 2 ^ 21) →
    o.val = ∑ t ∈ range j, (ints k.val)[t]! * ∑ i ∈ range 257, (ints m.val)[257 * t + i]! * (ints a.val)[i]! ∧ |o.val| ≤ j * 2 ^ 50) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro t it it' o ht e h
    rw [D] at ht
    simp only [relation.values.form_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨p, ep⟩
    step as ⟨t1, e1⟩
    step as ⟨q, eq⟩
    rw [D] at ep eq
    step as ⟨row, r1, r2⟩
    have lr : row.val.length = 257 := by have : row.val.length = q.val - p.val := r2; omega
    have inner : relation.values.form_loop0_loop0 ⟨0#usize, relation.values.DIM⟩ a row 0#i32 ⦃ s => (∀ v ∈ ints a.val, |v| ≤ 2 ^ 13) →
        s.val = ∑ i ∈ range 257, (ints m.val)[257 * t.val + i]! * (ints a.val)[i]! ∧ |s.val| ≤ 2 ^ 29 ⦄ := by
      unfold relation.values.form_loop0_loop0
      have upto (j : ℕ) (hj : j ≤ 257) : ∑ i ∈ range j, |(ints m.val)[257 * t.val + i]!| < 2 ^ 16 :=
        (sum_le_sum_of_subset_of_nonneg (range_mono hj) fun _ _ _ => abs_nonneg _).trans_lt (rows _ ht)
      refine index_loop _ (fun j (s : I32) => (∀ v ∈ ints a.val, |v| ≤ 2 ^ 13) → s.val = ∑ i ∈ range j, (ints m.val)[257 * t.val + i]! * (ints a.val)[i]! ∧
        |s.val| ≤ (∑ i ∈ range j, |(ints m.val)[257 * t.val + i]!|) * 2 ^ 13) _ _ _ _ (by simp) (by simp) ?_ ?_
      · intro i it it' s hi e h
        rw [D] at hi
        simp only [relation.values.form_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
        step as ⟨u, eu⟩
        step as ⟨y, ey⟩
        refine ⟨_, rfl, fun g => ?_⟩
        obtain ⟨h1, h2⟩ := h g
        have gu : (ints m.val)[257 * t.val + i.val]! = u.val := by
          rw [ints_get _ _ (by omega), eu]; simp only [r1, List.slice, List.getElem_take, List.getElem_drop]; congr 2; omega
        have gy : (ints a.val)[i.val]! = y.val := by rw [ints_get _ _ (by simp; omega), ey]
        have o : |u.val * y.val| ≤ |u.val| * 2 ^ 13 := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (g _ (ey ▸ mem_ints _ _ _)) (abs_nonneg _)
        have up := upto (i.val + 1) (by omega)
        have n0 : 0 ≤ ∑ i ∈ range i.val, |(ints m.val)[257 * t.val + i]!| := sum_nonneg fun _ _ => abs_nonneg _
        rw [sum_range_succ, gu] at up
        have mm := mul32 (IScalar.cast .I32 u) y (by rw [cast32]; omega)
        rw [cast32] at mm
        have tri := abs_add_le s.val (u.val * y.val)
        rw [add32 _ _ (by rw [mm]; omega), mm, sum_range_succ, sum_range_succ, gu, gy, ← h1]
        exact ⟨rfl, by omega⟩
      · intro it it' s e h
        simp only [relation.values.form_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
        refine (spec_ok _).2 ⟨_, rfl, fun g => ?_⟩
        have := rows _ ht; rw [D] at h
        exact ⟨(h g).1, by have := (h g).2; omega⟩
    step with inner as ⟨s, hs⟩
    step as ⟨y, ey⟩
    refine ⟨_, rfl, fun g g' => ?_⟩
    obtain ⟨⟨h1, h2⟩, s1, s2⟩ := And.intro (h g g') (hs g)
    have o' : |y.val * s.val| ≤ 2 ^ 50 := by
      rw [abs_mul]; exact (mul_le_mul (g' _ (ey ▸ mem_ints _ _ _)) s2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have mm := mul64 y (IScalar.cast .I64 s) (by rw [cast64]; omega)
    rw [cast64] at mm
    have tri := abs_add_le o.val (y.val * s.val)
    rw [add64 _ _ (by rw [mm]; omega), mm, sum_range_succ, ← h1, ← s1, ints_get _ _ (by omega), ← ey]
    exact ⟨rfl, by push_cast; omega⟩
  · intro it it' o e h
    simp only [relation.values.form_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [D] at h; exact h⟩

end Refine.GlazeSamples.Score.Val
