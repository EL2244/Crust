import Refine.Glaze.Proof.Sums.Open
/-! # The sums of the coordinator -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

/-! ## Cells -/
theorem add_cells_spec (hw : Words64) (acc : Slice U64) (reply : Slice U8) (bits : U32) (b1 : 1 ≤ bits.val) (b2 : bits.val ≤ 15)
    (hn : acc.length < 2 ^ 40) (ha : ∀ x < acc.length, (acc.val[x]!).val < 2 ^ bits.val) :
    session.add_cells acc reply bits ⦃ b r => match unpack bits.val acc.length (bytes reply.val) with
      | none => b = false
      | some v => b = true ∧ r.length = acc.length ∧ ∀ x < acc.length, (r.val[x]!).val = ((acc.val[x]!).val + v[x]!) % 2 ^ bits.val ⦄ := by
  unfold session.add_cells
  have pw : 2 ^ bits.val ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) b2
  step with unpack_bits_spec hw reply bits acc.len b1 (by omega) (by simpa using hn) as ⟨o, eo⟩
  rw [show acc.len.val = acc.length by simp] at eo
  rw [← eo]
  rcases o with _ | v
  · simp
  obtain ⟨v1, v2⟩ := unpack_shape eo.symm
  have lv : v.val.length = acc.val.length := by simpa using v1
  have all : session.add_cells_loop ⟨0#usize, acc.len⟩ acc bits v ⦃ r => r.length = acc.length ∧
      ∀ x < acc.length, (r.val[x]!).val = ((acc.val[x]!).val + (nats v.val)[x]!) % 2 ^ bits.val ⦄ := by
    unfold session.add_cells_loop
    refine index_loop _ (fun t r => r.length = acc.length ∧ ∀ x < acc.length, (r.val[x]!).val =
      if x < t then ((acc.val[x]!).val + (nats v.val)[x]!) % 2 ^ bits.val else (acc.val[x]!).val) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
    · rintro i it it' r hi e ⟨r1, r2⟩
      have hi : i.val < acc.val.length := by simpa using hi
      have hr := r2 _ hi
      have h1 := ha _ hi
      rw [if_neg (lt_irrefl _), getElem!_pos r.val _ (by scalar_tac)] at hr
      simp only [session.add_cells_loop.body, e, bind_tc_ok]
      step as ⟨u, eu⟩
      step as ⟨w, ew⟩
      have h2 := v2 _ (List.mem_map.2 ⟨w, ew ▸ List.getElem_mem _, rfl⟩)
      rw [← eu] at hr
      step as ⟨s, es⟩
      step as ⟨m, em, _⟩
      have em' : m.val = 2 ^ bits.val := by
        rw [em, Nat.shiftLeft_eq, one_mul]; exact Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega)
      have : 0 < m.val := by rw [em']; positivity
      step as ⟨z, ez⟩
      step as ⟨r', er⟩
      refine ⟨_, rfl, by simp [er, ← r1], fun x hx => ?_⟩
      rw [er, Slice.set_val_eq, list_set_get _ _ _ _ (by scalar_tac)]
      by_cases c : x = i.val
      · rw [if_pos c, if_pos (by omega), ez, es, em', hr, c, nats_get _ (by omega), getElem!_pos v.val _ (by omega), ew]
      · rw [if_neg c, r2 x hx]; split_ifs <;> omega
    · rintro it it' r e ⟨r1, r2⟩
      simp only [session.add_cells_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, r1, fun x hx => by rw [r2 x hx, if_pos (by simpa using hx)]⟩
  step with all as ⟨r, r1, r2⟩
  exact ⟨r1, r2⟩

theorem add_all_cells_spec (hw : Words64) (x : Slice (Slice U8)) (bits : U32) (b1 : 1 ≤ bits.val) (b2 : bits.val ≤ 15) (n : ℕ)
    (hn : n < 2 ^ 40) : ∀ (d : ℕ) (i : Usize) (acc : Slice U64), x.length - i.val = d → acc.length = n →
    (∀ j < n, (acc.val[j]!).val < 2 ^ bits.val) → session.add_all_cells acc x i bits ⦃ b r =>
      match ((parts x.val).drop i.val).mapM (unpack bits.val n) with
      | none => b = false
      | some v => b = true ∧ r.length = n ∧ ∀ j < n, (r.val[j]!).val = ((acc.val[j]!).val + (v.map (·[j]!)).sum) % 2 ^ bits.val ⦄ := by
  intro d
  induction d with
  | zero =>
    intro i acc hd h1 h2
    rw [session.add_all_cells, if_pos (by scalar_tac), List.drop_eq_nil_of_le (by simp [parts]; scalar_tac)]
    simp only [spec_ok]
    exact ⟨rfl, h1, fun j hj => (Nat.mod_eq_of_lt (h2 j hj)).symm⟩
  | succ d ih =>
    intro i acc hd h1 h2
    have hi : i.val < x.val.length := by scalar_tac
    rw [session.add_all_cells, if_neg (by scalar_tac), List.drop_eq_getElem_cons (by simpa [parts] using hi), List.mapM_cons]
    step as ⟨s, es⟩
    step as ⟨_, _⟩
    step with add_cells_spec hw acc s bits b1 b2 (by omega) (h1 ▸ h2) as ⟨b, r, h⟩
    rw [h1, show bytes s.val = (parts x.val)[i.val]'(by simpa [parts] using hi) by simp [parts, es]] at h
    generalize unpack bits.val n _ = o at h
    rcases o with _ | v
    · simp [show b = false from h]
    obtain ⟨rfl, r1, r2⟩ := h
    simp only [if_true]
    step as ⟨i', ei⟩
    refine spec_mono (ih i' r (by omega) r1 fun j hj => r2 j hj ▸ Nat.mod_lt _ (by positivity)) ?_
    rintro ⟨b, r'⟩ h
    rw [ei] at h
    generalize List.mapM (unpack bits.val n) _ = o at h
    rcases o with _ | w
    · exact h
    · exact ⟨h.1, h.2.1, fun j hj => by rw [h.2.2 j hj, r2 j hj, Nat.mod_add_mod, add_assoc]; rfl⟩

theorem sum_cells_spec (hw : Words64) (g) (hg : (setting g).Ok g) (x : Slice (Slice U8)) :
    session.sum_cells g x ⦃ r => r.map (bytes ·.val) = sumCells (setting g) (parts x.val) ⦄ := by
  unfold session.sum_cells sumCells
  obtain ⟨b1, b2⟩ : 1 ≤ g.row.cell_bits.val ∧ g.row.cell_bits.val ≤ 15 := hg.bits
  have pb : g.per_block.val ≤ 2 ^ 10 := hg.perBlock
  have big := hw.max
  step as ⟨rows, er⟩
  have er' : (setting g).k = rows.val := er.symm
  have h8 : rows.val ≤ 8 := by have := setting_kl g; omega
  have : g.per_block.val * rows.val ≤ 2 ^ 10 * 8 := Nat.mul_le_mul pb h8
  step as ⟨i, ei⟩
  step as ⟨n, en⟩
  have en' : n.val = g.per_block.val * (rows.val * 256) := by rw [en, ei, Nat.mul_assoc]
  simp only [Setting.cells, er', show (setting g).perBlock = g.per_block.val from rfl,
    show (setting g).bits = g.row.cell_bits.val from rfl, ← en']
  step with alloc.vec.from_elem_spec as ⟨acc, ea, la⟩
  have zero (j : ℕ) (hj : j < n.val) : (acc.slice.val[j]!).val = 0 := by
    rw [show acc.slice.val = acc.val from rfl, ea, getElem!_pos _ j (by simpa using hj)]; simp
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  step with add_all_cells_spec hw x g.row.cell_bits b1 b2 n.val (by omega) _ 0#usize acc.slice rfl la
    (fun j hj => by rw [zero j hj]; positivity) as ⟨b, r, h⟩
  rw [List.drop_zero] at h
  generalize List.mapM (unpack g.row.cell_bits.val n.val) _ = o at h
  rcases o with _ | v
  · simp [show b = false from h]
  obtain ⟨rfl, r1, r2⟩ := h
  simp only [if_true]
  have c : (UScalar.cast .Usize g.row.cell_bits).val = g.row.cell_bits.val := by scalar_tac
  have : n.val * g.row.cell_bits.val ≤ 2 ^ 21 * 15 := Nat.mul_le_mul (by omega) b2
  step as ⟨i3, _⟩
  step as ⟨i4, _⟩
  have er : nats r.val = (List.range n.val).map fun j => (v.map (·[j]!)).sum % 2 ^ g.row.cell_bits.val :=
    nats_ext r1 fun j hj => by rw [r2 j hj, zero j hj, zero_add]
  step with pack_bits_spec hw (alloc.vec.Vec.deref ⟨r⟩) g.row.cell_bits (alloc.vec.Vec.with_capacity U8 i4) b1 (by omega)
    (fun y hy => by
      rw [deref_val, vec_mk_val, er] at hy
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
      exact Nat.mod_lt _ (by positivity))
    (by simp only [alloc.vec.Vec.length, Slice.length, with_capacity_val, deref_val, vec_mk_val, List.length_nil] at r1 ⊢; omega) as ⟨out, eo⟩
  rw [deref_val, vec_mk_val, er] at eo
  exact congrArg some eo

/-! ## Links -/
theorem add_links_spec (hw : Words64) (sum : Slice Fp) (reply : Slice U8) (hn : sum.length < 2 ^ 40) (hs : Canons sum.val) :
    session.add_links sum reply ⦃ b r => match ((Parse.elements sum.length).all (bytes reply.val)).toOption with
      | none => b = false
      | some v => b = true ∧ r.length = sum.length ∧ Canons r.val ∧ ∀ x < sum.length, fp r.val[x]! = fp sum.val[x]! + v[x]! ⦄ := by
  unfold session.add_links Parse.all
  step with reader_new_spec' reply as ⟨r, _, _, hl⟩
  step with fps_spec hw hl sum.len (by simp only [Slice.len_val]; omega) as ⟨y, r', h⟩
  replace h := h.2
  dsimp only at h
  rw [show sum.len.val = sum.length by simp] at h
  generalize e0 : (Parse.elements sum.length).run (bytes reply.val) = o at h
  rcases o with _ | ⟨v, rest⟩
  · rw [show y = .Err .Malformed from h]; exact (spec_ok _).2 rfl
  obtain ⟨a, rfl, ha, hl'⟩ := h
  have la : a.val.length = sum.val.length := ha.length.trans (elements_length e0)
  have all : session.add_links_loop ⟨0#usize, sum.len⟩ sum r' a ⦃ z s i => s = r'.b ∧ i = r'.at ∧ z.length = sum.length ∧ Canons z.val ∧
      ∀ x < sum.length, fp z.val[x]! = fp sum.val[x]! + v[x]! ⦄ := by
    unfold session.add_links_loop
    refine index_loop _ (fun t z => z.length = sum.length ∧ Canons z.val ∧ ∀ x < sum.length, fp z.val[x]! =
      fp sum.val[x]! + if x < t then v[x]! else 0) _ _ _ _ (by simp) ⟨rfl, hs, by simp⟩ ?_ ?_
    · rintro i it it' z hi e ⟨z1, z2, z3⟩
      have hi : i.val < sum.val.length := by simpa using hi
      have hz : i.val < z.val.length := by scalar_tac
      simp only [session.add_links_loop.body, e, bind_tc_ok]
      step as ⟨u, back, eu, eb⟩
      step as ⟨w, ew⟩
      have cu : Canon u := eu ▸ z2.get hz
      have cw : Canon w := ew ▸ ha.canon (la ▸ hi)
      step as ⟨s, s1, s2⟩
      refine ⟨_, rfl, by simp [eb, ← z1], fun y hy => ?_, fun x hx => ?_⟩
      · rw [eb, Slice.set_val_eq] at hy
        exact (List.mem_or_eq_of_mem_set hy).elim (z2 y) (· ▸ s1)
      · rw [eb, Slice.set_val_eq, list_set_get _ _ _ _ hz]
        by_cases c : x = i.val
        · have := z3 _ hi
          rw [if_neg (lt_irrefl _), add_zero, getElem!_pos z.val _ hz] at this
          rw [if_pos c, if_pos (by omega), s2, eu, this, ew, ha.get (la ▸ hi), c, List.getElem!_eq_getElem?_getD,
            List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]; rfl
        · rw [if_neg c, z3 x hx]; congr 1; split_ifs <;> first | rfl | omega
    · rintro it it' z e ⟨z1, z2, z3⟩
      simp only [session.add_links_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, rfl, rfl, z1, z2, fun x hx => by rw [z3 x hx, if_pos (by simpa using hx)]⟩
  step with all as ⟨z, s, i, es, ei, z1, z2, z3⟩
  subst es ei
  step with done_spec hl' as ⟨d, ed⟩
  subst ed
  rcases rest with _ | ⟨_, _⟩
  · simp only [if_true, core.result.Result.is_ok, bind_tc_ok, spec_ok]
    exact ⟨rfl, z1, z2, z3⟩
  · simp only [reduceCtorEq, if_false, core.result.Result.is_ok, bind_tc_ok, spec_ok]
    rfl

theorem add_all_links_spec (hw : Words64) (x : Slice (Slice U8)) (n : ℕ) (hn : n < 2 ^ 40) :
    ∀ (d : ℕ) (i : Usize) (sum : Slice Fp), x.length - i.val = d → sum.length = n → Canons sum.val →
    session.add_all_links sum x i ⦃ b r =>
      match ((parts x.val).drop i.val).mapM fun y => ((Parse.elements n).all y).toOption with
      | none => b = false
      | some v => b = true ∧ r.length = n ∧ Canons r.val ∧ ∀ j < n, fp r.val[j]! = fp sum.val[j]! + (v.map (·[j]!)).sum ⦄ := by
  intro d
  induction d with
  | zero =>
    intro i sum hd h1 h2
    rw [session.add_all_links, if_pos (by scalar_tac), List.drop_eq_nil_of_le (by simp [parts]; scalar_tac)]
    simp only [spec_ok]
    exact ⟨rfl, h1, h2, fun j _ => (add_zero _).symm⟩
  | succ d ih =>
    intro i sum hd h1 h2
    have hi : i.val < x.val.length := by scalar_tac
    rw [session.add_all_links, if_neg (by scalar_tac), List.drop_eq_getElem_cons (by simpa [parts] using hi), List.mapM_cons]
    step as ⟨s, es⟩
    step as ⟨_, _⟩
    step with add_links_spec hw sum s (by omega) h2 as ⟨b, r, h⟩
    rw [h1, show bytes s.val = (parts x.val)[i.val]'(by simpa [parts] using hi) by simp [parts, es]] at h
    generalize ((Parse.elements n).all _).toOption = o at h
    rcases o with _ | v
    · simp [show b = false from h]
    obtain ⟨rfl, r1, r2, r3⟩ := h
    simp only [if_true]
    step as ⟨i', ei⟩
    refine spec_mono (ih i' r (by omega) r1 r2) ?_
    rintro ⟨b, r'⟩ h
    rw [ei] at h
    generalize List.mapM (fun y => ((Parse.elements n).all y).toOption) _ = o at h
    rcases o with _ | w
    · exact h
    · exact ⟨h.1, h.2.1, h.2.2.1, fun j hj => by rw [h.2.2.2 j hj, r3 j hj, add_assoc]; rfl⟩

theorem sum_links_spec (hw : Words64) (n : Usize) (x : Slice (Slice U8)) (hn : n.val < 2 ^ 26) :
    session.sum_links n x ⦃ r => r.map (bytes ·.val) = sumLinks n.val (parts x.val) ⦄ := by
  unfold session.sum_links sumLinks
  have big := hw.max
  step as ⟨z, z1, z2⟩
  step as ⟨m, em⟩
  step with alloc.vec.from_elem_spec glaze_proof.field.Fp.Insts.CoreCloneClone z m rfl as ⟨sum, es, ls⟩
  have zero (j : ℕ) (hj : j < m.val) : fp sum.slice.val[j]! = 0 := by
    rw [show sum.slice.val = sum.val from rfl, es, getElem!_pos _ j (by simpa using hj)]; simpa using z2
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  step with add_all_links_spec hw x m.val (by omega) _ 0#usize sum.slice rfl ls
    (fun w hw => (List.eq_of_mem_replicate (es ▸ show w ∈ sum.val from hw)) ▸ z1) as ⟨b, r, h⟩
  rw [List.drop_zero] at h
  rw [← em]
  generalize List.mapM (fun y => ((Parse.elements m.val).all y).toOption) _ = o at h
  rcases o with _ | v
  · simp [show b = false from h]
  obtain ⟨rfl, r1, r2, r3⟩ := h
  simp only [if_true]
  have six : session.FP_BYTES.val = 6 := by simp [session.FP_BYTES]
  step as ⟨i1, _⟩
  step as ⟨i2, _⟩
  step with put_fps_spec hw (alloc.vec.Vec.with_capacity U8 i2) (alloc.vec.Vec.deref ⟨r⟩) (by simpa using r2)
    (by simp only [alloc.vec.Vec.length, Slice.length, with_capacity_val, deref_val, vec_mk_val, List.length_nil] at r1 ⊢; omega) as ⟨out, eo⟩
  have er : r.val.map fp = (List.range m.val).map fun j => (v.map (·[j]!)).sum := by
    refine List.ext_getElem (by simpa using r1) fun j j1 j2 => ?_
    have hj : j < r.val.length := by simpa using j1
    have := r3 j (r1 ▸ hj)
    rw [zero j (r1 ▸ hj), zero_add, getElem!_pos r.val j hj] at this
    rw [List.getElem_map, List.getElem_map, List.getElem_range, this]
  rw [deref_val, vec_mk_val, er] at eo
  exact congrArg some eo

theorem sums : Sums := fun g hw hg =>
  ⟨sum_cells_spec hw g hg, sum_links_spec hw,
    fun id set b s seeds hs => spec_mono (open_sums_spec hw g hg id set b s seeds hs) fun _ h => h.1,
    in_window_spec g hg, group_digest_spec g (by simpa [setting] using hg.lengths.1)⟩

end Refine.Glaze
