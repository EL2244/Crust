import Refine.Glaze.Proof.Draw
import Refine.Glaze.Proof.Pack
import Refine.Glaze.Proof.Link
/-! # The opened sums of cells -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
open Mldsa (set_get)

theorem list_set_get {T : Type} [Inhabited T] (l : List T) (i : ℕ) (v : T) (j : ℕ) (h : i < l.length) :
    (l.set i v)[j]! = if j = i then v else l[j]! := by
  split_ifs with c
  · subst c; simp_lists
  · simp_lists
theorem nats_get {ty : UScalarTy} (l : List (UScalar ty)) {i : ℕ} (h : i < l.length) : (nats l)[i]! = (l[i]!).val := by
  rw [nats, map_get _ _ h, getElem!_pos l i h]
theorem range_get {α : Type} [Inhabited α] (f : ℕ → α) {n i : ℕ} (h : i < n) : ((List.range n).map f)[i]! = f i := by
  rw [map_get _ _ (by simpa using h), List.getElem_range]
theorem nats_ext {ty : UScalarTy} {l : List (UScalar ty)} {n : ℕ} {f : ℕ → ℕ} (hn : l.length = n) (h : ∀ j < n, (l[j]!).val = f j) :
    nats l = (List.range n).map f := by
  refine List.ext_getElem (by simp [hn]) fun j j1 j2 => ?_
  have hj : j < l.length := by simpa using j1
  rw [List.getElem_map, List.getElem_range, ← h j (hn ▸ hj), getElem!_pos l j hj]; simp [nats]
/-- Rows of 256 cells, read row after row. -/
theorem cellsOf_ext (l : List (Std.Array U16 256#usize)) (f : ℕ → ℕ)
    (h : ∀ r < l.length, ∀ i < 256, ((l[r]!).val[i]!).val = f (r * 256 + i)) : cellsOf l = (List.range (l.length * 256)).map f := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [cellsOf, List.flatMap_append, List.flatMap_singleton, List.length_append, List.length_singleton, Nat.succ_mul, List.range_add,
      List.map_append, List.map_map, ← cellsOf, ih fun r hr i hi => ?_]
    · congr 1
      refine nats_ext (by simp) fun i hi => ?_
      have := h l.length (by simp) i hi
      rwa [getElem!_pos (l ++ [a]) _ (by simp), List.getElem_concat_length rfl] at this
    · have := h r (by simp; omega) i hi
      rwa [getElem!_pos (l ++ [a]) _ (by simp; omega), List.getElem_append_left hr, ← getElem!_pos l r hr] at this

theorem add_pad_spec (n : Usize) (sum : Vec U32) (pad : Vec U16) (h1 : sum.length = n.val) (h2 : pad.length = n.val)
    (h : ∀ x < n.val, (sum.val[x]!).val + (pad.val[x]!).val < 2 ^ 32) :
    session.open_sums_loop0_loop0_loop0 ⟨0#usize, n⟩ sum pad ⦃ r => r.length = n.val ∧
      ∀ x < n.val, (r.val[x]!).val = (sum.val[x]!).val + (pad.val[x]!).val ⦄ := by
  unfold session.open_sums_loop0_loop0_loop0
  refine index_loop _ (fun t r => r.length = n.val ∧ ∀ x < n.val, (r.val[x]!).val =
    (sum.val[x]!).val + if x < t then (pad.val[x]!).val else 0) _ _ _ _ (by simp) ⟨h1, by simp⟩ ?_ ?_
  · rintro i it it' r hi e ⟨r1, r2⟩
    simp only [session.open_sums_loop0_loop0_loop0.body, e, bind_tc_ok, lift]
    have hr := r2 _ hi
    have hh := h _ hi
    rw [if_neg (lt_irrefl _), getElem!_pos r.val _ (by scalar_tac)] at hr
    rw [getElem!_pos pad.val _ (by scalar_tac)] at hh
    step as ⟨u, eu⟩
    step as ⟨w, back, ew, eb⟩
    have cu : (UScalar.cast .U32 u).val = u.val := by simp
    step as ⟨z, ez⟩
    refine ⟨_, rfl, by simp [eb, ← r1], fun x hx => ?_⟩
    rw [eb, alloc.vec.Vec.set_val_eq, list_set_get _ _ _ _ (by scalar_tac)]
    by_cases c : x = i.val
    · rw [if_pos c, if_pos (by omega), ez, cu, ew, hr, eu, c, getElem!_pos pad.val _ (by scalar_tac)]; rfl
    · rw [if_neg c, r2 x hx]; split_ifs <;> omega
  · rintro it it' r e ⟨r1, r2⟩
    simp only [session.open_sums_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, r1, fun x hx => by rw [r2 x hx, if_pos hx]⟩

theorem cellPad_length (H pool party block seed k n bits) : (cellPad H pool party block seed k n bits).length = n := by simp [cellPad]
theorem cellPad_lt (H pool party block seed k n bits) {x} (hx : x < n) : (cellPad H pool party block seed k n bits)[x]! < 2 ^ bits := by
  rw [cellPad, range_get _ hx]; exact Nat.mod_lt _ (by positivity)

theorem pads_spec (hw : Words64) (g : session.Group) (hb : g.row.cell_bits.val ≤ 15) (pool) (set : Slice Usize) (block : Usize)
    (pads : Slice Seed) (rows k n : Usize) (hk : rows.val ≤ 8) (hs : set.length < 2 ^ 16) (hp : pads.length = set.length)
    (hn : n.val = set.length) (sum : Vec U32) (h1 : sum.length = rows.val * 256) (h0 : ∀ x < rows.val * 256, (sum.val[x]!).val = 0) :
    session.open_sums_loop0_loop0 g ⟨0#usize, n⟩ pool set block pads rows k sum ⦃ r => r.length = rows.val * 256 ∧
      ∀ x < rows.val * 256, (r.val[x]!).val = ∑ l ∈ Finset.range set.length, (cellPad cshake (bytes pool.val) (nats set.val)[l]!
        block.val (strs pads.val)[l]! k.val (rows.val * 256) g.row.cell_bits.val)[x]! ⦄ := by
  unfold session.open_sums_loop0_loop0
  refine index_loop _ (fun t r => r.length = rows.val * 256 ∧ ∀ x < rows.val * 256, (r.val[x]!).val = ∑ l ∈ Finset.range t,
    (cellPad cshake (bytes pool.val) (nats set.val)[l]! block.val (strs pads.val)[l]! k.val (rows.val * 256) g.row.cell_bits.val)[x]! ∧
      (r.val[x]!).val ≤ t * 2 ^ 15) _ _ _ _ (by simp) ⟨h1, fun x hx => by rw [h0 x hx]; simp⟩ ?_ ?_
  · rintro l it it' r hl e ⟨r1, r2⟩
    have l1 : l.val < set.val.length := by scalar_tac
    have l2 : l.val < pads.val.length := by simp only [Slice.length] at hp; omega
    simp only [session.open_sums_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨j, ej⟩
    step as ⟨s, es⟩
    step as ⟨pad, ep⟩
    rw [ej, es, show (set.val[l.val]).val = (nats set.val)[l.val]! from (map_get _ _ l1).symm,
      show bytes (pads.val[l.val]).val = (strs pads.val)[l.val]! from (map_get (fun a : Seed => bytes a.val) _ l2).symm] at ep
    have lp : pad.length = rows.val * 256 := by simpa [cellPad_length] using congrArg List.length ep
    have pw : 2 ^ g.row.cell_bits.val ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) hb
    have vp (x : ℕ) (hx : x < rows.val * 256) : (pad.val[x]!).val < 2 ^ 15 := by
      rw [← nats_get _ (lt_of_lt_of_eq hx lp.symm), ep]; exact (cellPad_lt _ _ _ _ _ _ _ _ hx).trans_le pw
    step as ⟨m, em⟩
    step with add_pad_spec m r pad (by omega) (by omega) (fun x hx => by
      have := (r2 x (by omega)).2; have := vp x (by omega); simp only [Slice.length] at hs; omega) as ⟨r', a1, a2⟩
    refine ⟨_, rfl, by omega, fun x hx => ?_⟩
    have := (r2 x hx).2
    have := vp x hx
    rw [a2 x (by omega), Finset.sum_range_succ, ← ep, nats_get _ (lt_of_lt_of_eq hx lp.symm), ← (r2 x hx).1]
    exact ⟨rfl, by omega⟩
  · rintro it it' r e ⟨r1, r2⟩
    simp only [session.open_sums_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, r1, fun x hx => hn ▸ (r2 x hx).1⟩

/-- A cell less its pad, modulo m. -/
def less (m v s : ℕ) : ℕ := (v + m - s % m) % m
theorem less_eq {m : ℕ} (hm : 0 < m) (v s : ℕ) : less m v s = (((v : ℤ) - s) % m).toNat := by
  have := Nat.mod_lt s hm
  have e : ((less m v s : ℕ) : ℤ) = ((v : ℤ) - s) % m := by
    rw [less, Int.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, Int.natCast_mod, Int.sub_emod, Int.add_emod_right, Int.emod_emod,
      ← Int.sub_emod]
  rw [← e, Int.toNat_natCast]

theorem row_spec (hw : Words64) (rows : Usize) (m : U32) (vals : Vec U64) (k : Usize) (cells : Vec (Std.Array U16 256#usize))
    (sum : Vec U32) (r : Usize) (hr : r.val < rows.val) (h8 : rows.val ≤ 8) (m0 : 0 < m.val) (m1 : m.val ≤ 2 ^ 15)
    (hk : (k.val + 1) * (rows.val * 256) ≤ vals.length) (hv : ∀ v ∈ nats vals.val, v < m.val) (hc : cells.length = rows.val)
    (hs : sum.length = rows.val * 256) :
    session.open_sums_loop0_loop1_loop0 ⟨0#usize, 256#usize⟩ rows m vals k cells sum r ⦃ c => c.length = rows.val ∧
      (∀ j ≠ r.val, c.val[j]! = cells.val[j]!) ∧ ∀ i < 256, ((c.val[r.val]!).val[i]!).val =
        less m.val (vals.val[k.val * (rows.val * 256) + (r.val * 256 + i)]!).val (sum.val[r.val * 256 + i]!).val ⦄ := by
  unfold session.open_sums_loop0_loop1_loop0
  refine index_loop _ (fun t c => c.length = rows.val ∧ (∀ j ≠ r.val, c.val[j]! = cells.val[j]!) ∧ ∀ i < t, ((c.val[r.val]!).val[i]!).val =
    less m.val (vals.val[k.val * (rows.val * 256) + (r.val * 256 + i)]!).val (sum.val[r.val * 256 + i]!).val) _ _ _ _ (by simp)
    ⟨hc, fun _ _ => rfl, nofun⟩ ?_ ?_
  · rintro i it it' c hi e ⟨c1, c2, c3⟩
    have hi : i.val < 256 := hi
    have := vals.property
    simp only [alloc.vec.Vec.length] at hk hs c1
    rw [Nat.succ_mul] at hk
    have : k.val * rows.val * 256 = k.val * (rows.val * 256) := Nat.mul_assoc ..
    simp only [session.open_sums_loop0_loop1_loop0.body, e, bind_tc_ok, lift]
    step as ⟨i1, e1⟩
    step as ⟨x, ex⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨v, ev⟩
    have hvm := hv _ (List.mem_map.2 ⟨v, ev ▸ List.getElem_mem _, rfl⟩)
    have cv : (UScalar.cast .U32 v).val = v.val := by scalar_tac
    step as ⟨i7, e7⟩
    step as ⟨s, es⟩
    step as ⟨i9, e9⟩
    have := Nat.mod_lt s.val m0
    step as ⟨i10, e10, _⟩
    step as ⟨i11, e11⟩
    have := Nat.mod_lt i10.val m0
    have c11 : (UScalar.cast .U16 i11).val = i11.val := by scalar_tac
    step as ⟨a, back, ea, eb⟩
    step as ⟨a', ea'⟩
    have hr' : r.val < c.val.length := by omega
    refine ⟨_, rfl, by simp [eb, c1], fun j hj => ?_, fun j hj => ?_⟩
    · rw [eb, alloc.vec.Vec.set_val_eq, list_set_get _ _ _ _ hr', if_neg hj, c2 j hj]
    · rw [eb, alloc.vec.Vec.set_val_eq, list_set_get _ _ _ _ hr', if_pos rfl, ea', set_get a i _ j (by simpa using hi)]
      split_ifs with h
      · have p1 : k.val * (rows.val * 256) + (r.val * 256 + i.val) = i4.val := by rw [e4, e3, e2, ex, e1, Nat.mul_assoc]
        have p2 : r.val * 256 + i.val = x.val := by rw [ex, e1]
        rw [c11, e11, e10, e7, e9, cv, h, p1, p2, getElem!_pos vals.val _ (by omega), getElem!_pos sum.val _ (by omega), ← ev, ← es, less]
      · rw [← c3 j (by omega), ea, getElem!_pos c.val _ hr']
  · rintro it it' c e h
    simp only [session.open_sums_loop0_loop1_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

theorem rows_spec (hw : Words64) (rows : Usize) (m : U32) (vals : Vec U64) (k : Usize) (cells : Vec (Std.Array U16 256#usize))
    (sum : Vec U32) (h8 : rows.val ≤ 8) (m0 : 0 < m.val) (m1 : m.val ≤ 2 ^ 15)
    (hk : (k.val + 1) * (rows.val * 256) ≤ vals.length) (hv : ∀ v ∈ nats vals.val, v < m.val) (hc : cells.length = rows.val)
    (hs : sum.length = rows.val * 256) :
    session.open_sums_loop0_loop1 ⟨0#usize, rows⟩ rows m vals k cells sum ⦃ c => c.length = rows.val ∧ cellsOf c.val =
      (List.range (rows.val * 256)).map fun x => less m.val (vals.val[k.val * (rows.val * 256) + x]!).val (sum.val[x]!).val ⦄ := by
  unfold session.open_sums_loop0_loop1
  refine index_loop _ (fun t c => c.length = rows.val ∧ ∀ r < t, ∀ i < 256, ((c.val[r]!).val[i]!).val =
    less m.val (vals.val[k.val * (rows.val * 256) + (r * 256 + i)]!).val (sum.val[r * 256 + i]!).val) _ _ _ _ (by simp) ⟨hc, nofun⟩ ?_ ?_
  · rintro r it it' c hr e ⟨c1, c2⟩
    simp only [session.open_sums_loop0_loop1.body, e, bind_tc_ok]
    step with row_spec hw rows m vals k c sum r hr h8 m0 m1 hk hv c1 hs as ⟨c', d1, d2, d3⟩
    refine ⟨_, rfl, d1, fun j hj i hi => ?_⟩
    by_cases h : j = r.val
    · rw [h, d3 i hi]
    · rw [d2 j h, c2 j (by omega) i hi]
  · rintro it it' c e ⟨c1, c2⟩
    simp only [session.open_sums_loop0_loop1.body, e, bind_tc_ok]
    refine ⟨_, rfl, c1, ?_⟩
    rw [← c1] at c2
    have := cellsOf_ext c.val (fun x => less m.val (vals.val[k.val * (c.length * 256) + x]!).val (sum.val[x]!).val) c2
    rwa [show c.val.length = rows.val from c1, c1] at this

theorem open_sums_spec (hw : Words64) (g) (hg : (setting g).Ok g) (id) (set : Slice Usize) (b : Usize) (sums : Slice U8)
    (seeds : Slice Seed) (hs : set.length < 2 ^ 16) : session.open_sums g id set b sums seeds ⦃ r =>
      r.map (·.val.map fun x => cellsOf x.val) =
        openSums cshake (setting g) (bytes id.val) (nats set.val) b.val (bytes sums.val) (strs seeds.val) ∧
      ∀ v ∈ r, v.length = g.per_block.val ∧ ∀ x ∈ v.val, x.length = (setting g).k ∧
        ∀ c ∈ cellsOf x.val, c < 2 ^ (setting g).bits ⦄ := by
  unfold session.open_sums openSums
  obtain ⟨b1, b2⟩ : 1 ≤ g.row.cell_bits.val ∧ g.row.cell_bits.val ≤ 15 := hg.bits
  have pb : g.per_block.val ≤ 2 ^ 10 := hg.perBlock
  have big := hw.max
  step as ⟨rows, er⟩
  have er' : (setting g).k = rows.val := er.symm
  have h8 : rows.val ≤ 8 := by have := setting_kl g; omega
  have pw : 2 ^ g.row.cell_bits.val ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) b2
  step as ⟨m, em, _⟩
  have em' : m.val = 2 ^ g.row.cell_bits.val := by
    rw [em, Nat.shiftLeft_eq, one_mul]; exact Nat.mod_eq_of_lt (by simp only [U32.size, U32.numBits, UScalarTy.numBits]; omega)
  have : g.per_block.val * rows.val ≤ 2 ^ 10 * 8 := Nat.mul_le_mul pb h8
  step as ⟨i, ei⟩
  step as ⟨n, en⟩
  have en' : n.val = g.per_block.val * (rows.val * 256) := by rw [en, ei, Nat.mul_assoc]
  step as ⟨o, eo⟩
  simp only [Setting.cells, er', show (setting g).perBlock = g.per_block.val from rfl,
    show (setting g).bits = g.row.cell_bits.val from rfl, ← en', ← eo]
  rcases o with _ | vals
  · simp
  obtain ⟨v1, v2⟩ := unpack_shape eo.symm
  simp only [branch_some, bind_tc_ok, Option.map_some, Option.bind_eq_bind, Option.bind_some]
  split
  · rename_i h
    have : ¬ (strs seeds.val).length = (nats set.val).length := by simpa [strs] using h
    simp only [guard, if_neg this, spec_ok]
    exact ⟨rfl, nofun⟩
  rename_i h
  have hp : seeds.length = set.length := by simpa using h
  have hp' : (strs seeds.val).length = (nats set.val).length := by simpa [strs] using hp
  let F : ℕ → List ℕ := fun k => (List.range (rows.val * 256)).map fun x =>
    ((((nats vals.val)[k * (rows.val * 256) + x]! : ℤ) - ∑ l ∈ Finset.range (nats set.val).length,
      ((cellPad cshake (bytes id.val) (nats set.val)[l]! b.val (strs seeds.val)[l]! k (rows.val * 256) g.row.cell_bits.val)[x]! : ℤ)) %
        2 ^ g.row.cell_bits.val).toNat
  have all : session.open_sums_loop0 g ⟨0#usize, g.per_block⟩ id set b seeds rows m vals (alloc.vec.Vec.with_capacity _ g.per_block) ⦃ v =>
      v.val.map (fun x => cellsOf x.val) = (List.range g.per_block.val).map F ∧ ∀ x ∈ v.val, x.length = rows.val ⦄ := by
    unfold session.open_sums_loop0
    refine index_loop _ (fun t v => v.val.map (fun x => cellsOf x.val) = (List.range t).map F ∧ ∀ x ∈ v.val, x.length = rows.val)
      _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
    · rintro k it it' v hk e ⟨w1, w2⟩
      have lv : v.val.length = k.val := by simpa using congrArg List.length w1
      simp only [session.open_sums_loop0.body, e, bind_tc_ok]
      have copy : (core.clone.CloneArray 256#usize core.clone.CloneU16).clone (Array.repeat 256#usize 0#u16) = ok (Array.repeat 256#usize 0#u16) := by
        obtain ⟨a', e, h⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU16 (Array.repeat 256#usize 0#u16) fun _ _ => rfl)
        exact e.trans (congrArg ok h.symm)
      step with alloc.vec.from_elem_spec _ _ _ copy as ⟨cells, ec, _⟩
      step as ⟨c, ec'⟩
      step with alloc.vec.from_elem_spec as ⟨sum, es, _⟩
      step with pads_spec hw g b2 id set b seeds rows k seeds.len h8 hs hp (by simpa using hp) sum (by simp [es, ec'])
        (fun x hx => by rw [es, getElem!_pos _ x (by simpa [ec'] using hx)]; simp) as ⟨s, s1, s2⟩
      have hk' : (k.val + 1) * (rows.val * 256) ≤ vals.length := by
        rw [show vals.length = n.val by simpa using v1, en']; exact Nat.mul_le_mul_right _ hk
      step with rows_spec hw rows m vals k cells s h8 (by rw [em']; positivity) (by omega) hk' (em' ▸ v2) (by simp [ec]) s1 as ⟨y, y1, y2⟩
      step as ⟨v', ev⟩
      refine ⟨_, rfl, ?_, fun x hx => ?_⟩
      · rw [ev, List.map_append, w1, List.range_succ, List.map_append, List.map_singleton, List.map_singleton, y2]
        congr 2
        refine List.map_congr_left fun x hx => ?_
        have hx := List.mem_range.1 hx
        rw [Nat.succ_mul] at hk'
        rw [less_eq (by rw [em']; positivity), s2 x hx, em', nats_get _ (by simp only [alloc.vec.Vec.length] at hk'; omega)]
        simp
      · rw [ev, List.mem_append, List.mem_singleton] at hx
        exact hx.elim (w2 x) (· ▸ y1)
    · rintro it it' v e h
      simp only [session.open_sums_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, h⟩
  step with all as ⟨v, w1, w2⟩
  refine ⟨by simp [guard, hp', w1], ?_⟩
  rintro _ ⟨⟩
  refine ⟨by simpa using congrArg List.length w1, fun x hx => ⟨w2 x hx, fun c hc => ?_⟩⟩
  have : cellsOf x.val ∈ (List.range g.per_block.val).map F := w1 ▸ List.mem_map.2 ⟨x, hx, rfl⟩
  obtain ⟨k, -, e⟩ := List.mem_map.1 this
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 (e ▸ hc)
  rw [Int.toNat_lt (Int.emod_nonneg _ (by positivity))]
  exact_mod_cast Int.emod_lt_of_pos _ (by positivity)

end Refine.Glaze
