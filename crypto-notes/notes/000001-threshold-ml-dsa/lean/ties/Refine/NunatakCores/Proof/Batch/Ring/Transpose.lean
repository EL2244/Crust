import Refine.NunatakCores.Proof.Batch.Ring.Base
import Refine.NunatakCores.Proof.Batch.Ring.Adjoint
/-! # The transpose of the matrix -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open Fips204 (Rq ntt intt)
open Refine.Mldsa (IsMatrix AllRed vq rq read_spec set_get rq_ext fv)

theorem red_at {l : List U32} (h : Red l) (i : ℕ) : (l[i]!).val < q := by
  by_cases c : i < l.length
  · rw [getElem!_pos l i c]; exact h _ (List.getElem_mem c)
  · rw [getElem!_neg l i c]; decide
theorem red_of_under {a : Mldsa.Poly} (h : Mldsa.Red a) : Red a.val := fun x hx => by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have : a.val.length = 256 := a.property
  have := h j (by omega)
  rwa [getElem!_pos a.val j hj] at this
theorem conjugate_spec (a : Slice U32) (hl : 256 ≤ a.val.length) (hr : Red a.val) :
    batch.conjugate a ⦃ r => Mldsa.Red r ∧ rq r = conj (Vector.ofFn fun i => res a.val[i.val]!) ⦄ := by
  unfold batch.conjugate batch.conjugate_loop
  step as ⟨x, hx⟩
  have hx' : x = a.val[0]! := by rw [hx, getElem!_pos]
  refine spec_mono (fill_loop _ (fun j (v : U32) => v.val < q ∧ res v = -res a.val[256 - j]!) _ _ _ (by decide) (by decide) ?_ ?_) ?_
  · intro i it it' y h1 h2 e _ _
    have h1 : 1 ≤ i.val := h1
    have h2 : i.val < 256 := h2
    unfold batch.conjugate_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨z, hz⟩
    have hz' : z = a.val[256 - i.val]! := by rw [hz, getElem!_pos a.val _ (by omega)]; simp only [hj]
    refine spec_bind (Mldsa.sub_spec _ z (by decide) (hz' ▸ red_at hr _)) fun v ⟨v0, v1⟩ => ?_
    step as ⟨y', ey⟩
    exact ⟨v, v0, by rw [← hz']; exact v1.trans (by simp [res]), by rw [ey]⟩
  · intro it it' y e
    unfold batch.conjugate_loop.body
    simp [e]
  · rintro r ⟨h1, h0⟩
    have z : r.val[0]! = a.val[0]! := by
      rw [h0 0 (Or.inl (by decide)), ← hx', Array.repeat_val]; rfl
    refine ⟨fun j hj => ?_, Vector.ext fun j hj => ?_⟩
    · by_cases c : j = 0
      · subst c; rw [z]; exact red_at hr 0
      · exact (h1 j (by show 1 ≤ j; omega) hj).1
    · simp only [rq, conj, Vector.getElem_ofFn]
      by_cases c : j = 0
      · subst c; rw [z]; exact (if_pos rfl).symm
      · rw [if_neg (fun e => c (congrArg Fin.val e)), getElem!_pos (Vector.ofFn _) (256 - j) (by omega), Vector.getElem_ofFn]
        exact (h1 j (by show 1 ≤ j; omega) hj).2

theorem hats_spec (w : Slice U32) (h : Array Mldsa.Poly 6#usize) (hw : 1536 ≤ w.val.length) (hr : Red w.val) :
    batch.transposed_loop0 ⟨0#usize, 6#usize⟩ w h ⦃ r => ∀ i : Fin 6, Mldsa.Red r.val[i.val]! ∧
      rq r.val[i.val]! = ntt (conj (polysAt 6 ((w.val.map res).take 1536) 0)[i]) ⦄ := by
  unfold batch.transposed_loop0
  refine spec_mono (fill_loop _ (fun j (v : Mldsa.Poly) => Mldsa.Red v ∧
    rq v = ntt (conj (Vector.ofFn fun i => res w.val[256 * j + i.val]!))) _ _ _ (by decide) (by decide) ?_ ?_) ?_
  · intro i it it' y _ h2 e _ _
    have h2 : i.val < 6 := h2
    have := @usize_big
    unfold batch.transposed_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨s, hs⟩
    have es : s.val = w.val.drop (256 * i.val) := by rw [hs, hj]
    refine spec_bind (conjugate_spec s (by rw [es, List.length_drop]; omega) (fun x hx => hr x (List.mem_of_mem_drop (es ▸ hx))))
      fun a ⟨a0, a1⟩ => ?_
    step as ⟨y1, e1⟩
    step as ⟨a', back, ea, eb⟩
    have ea' : a' = a := by rw [ea]; simp [e1]
    subst ea'
    refine spec_bind (Mldsa.ntt_spec a' a0) fun b ⟨b0, b1⟩ => ?_
    simp only [spec_ok]
    refine ⟨b, b0, ?_, ?_⟩
    · rw [b1, a1]
      refine congrArg (fun v => ntt (conj v)) (congrArg Vector.ofFn (funext fun t => ?_))
      rw [es, List.getElem!_eq_getElem?_getD, List.getElem?_drop, ← List.getElem!_eq_getElem?_getD]
    · rw [eb, e1]
      exact congrArg (fun z => ControlFlow.cont (it', z)) (Std.Array.ext _ _ (by simp))
  · intro it it' y e
    unfold batch.transposed_loop0.body
    simp [e]
  · rintro r ⟨h1, -⟩ i
    obtain ⟨a, b⟩ := h1 i.val (Nat.zero_le _) i.isLt
    refine ⟨a, b.trans (congrArg (fun v => ntt (conj v)) (Vector.ext fun t ht => ?_))⟩
    have := i.isLt
    simp only [polysAt, byPlace, Fin.getElem_fin, Vector.getElem_ofFn, Nat.mul_zero, Nat.zero_add]
    rw [getElem!_pos w.val _ (by omega), getElem!_pos _ (256 * i.val + t) (by simp; omega), List.getElem_take, List.getElem_map]

/-- The word of the matrix in row r, column s and slot i, and the word of a transform. -/
def entry (a : mldsa.ring.Matrix) (h : Array Mldsa.Poly 6#usize) (s i r : ℕ) : ℕ :=
  ((((a.rows.val[r]!).val[s]!).val[i]!).val) * ((h.val[r]!).val[i]!).val
theorem row_spec (a : mldsa.ring.Matrix) (h : Array Mldsa.Poly 6#usize) (s r : Usize) (y : Array U64 256#usize) (hs : s.val < 5) (hr : r.val < 6)
    (hb : ∀ i < 256, (y.val[i]!).val + entry a h s.val i r.val < 2 ^ 64) :
    batch.transposed_loop1_loop0_loop0 ⟨0#usize, 256#usize⟩ a h s y r ⦃ a' z => a' = a ∧
      ∀ i < 256, (z.val[i]!).val = (y.val[i]!).val + entry a h s.val i r.val ⦄ := by
  unfold batch.transposed_loop1_loop0_loop0
  refine index_loop _ (fun k (z : Array U64 256#usize) => ∀ i < 256,
    (z.val[i]!).val = (y.val[i]!).val + if i < k then entry a h s.val i r.val else 0) _ _ _ _ (by decide) (fun i _ => by simp) ?_ ?_
  · intro i it it' z hi e hz
    have hi : i.val < 256 := hi
    unfold batch.transposed_loop1_loop0_loop0.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (read_spec a.rows r (by show _ < 8; omega)) fun a1 e1 => spec_bind (read_spec a1 s (by show _ < 7; omega)) fun _ _ => ?_
    refine spec_bind (read_spec a.rows r (by show _ < 8; omega)) fun a2 e2 => spec_bind (read_spec a2 s (by show _ < 7; omega)) fun a3 e3 => ?_
    refine spec_bind (read_spec a3 i hi) fun x ex => spec_bind (read_spec h r hr) fun a4 e4 => spec_bind (read_spec a4 i hi) fun u eu => ?_
    have ee : x.val * u.val = entry a h s.val i.val r.val := by rw [entry, ex, e3, e2, eu, e4]
    have hb := hb i.val hi
    have hzi := hz i.val hi
    rw [if_neg (lt_irrefl _), Nat.add_zero] at hzi
    have c1 : (UScalar.cast .U64 x).val = x.val := by scalar_tac
    have c2 : (UScalar.cast .U64 u).val = u.val := by scalar_tac
    have mx : U64.max = 2 ^ 64 - 1 := by scalar_tac
    refine spec_bind (U64.mul_spec (by rw [c1, c2, ee, mx]; omega)) fun m em => spec_bind (read_spec z i hi) fun o eo => ?_
    rw [c1, c2, ee] at em
    refine spec_bind (U64.add_spec (by rw [eo, hzi, em, mx]; omega)) fun t et => ?_
    step as ⟨z', ez⟩
    refine ⟨z', rfl, fun j hj => ?_⟩
    rw [ez, set_get z i t j hi]
    by_cases c : j = i.val
    · subst c; rw [if_pos rfl, if_pos (by omega), et, eo, hzi, em]
    · rw [if_neg c, hz j hj]; congr 1; split_ifs <;> first | rfl | omega
  · intro it it' z e hz
    unfold batch.transposed_loop1_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, rfl, fun i hi => by rw [hz i hi, if_pos (by exact hi)]⟩
theorem rows_spec (a : mldsa.ring.Matrix) (h : Array Mldsa.Poly 6#usize) (s : Usize) (hs : s.val < 5)
    (hb : ∀ i < 256, ∀ r < 6, entry a h s.val i r < 2 ^ 46) :
    batch.transposed_loop1_loop0 ⟨0#usize, 6#usize⟩ a h s (Array.repeat 256#usize 0#u64) ⦃ a' z => a' = a ∧
      ∀ i < 256, (z.val[i]!).val = ∑ r ∈ Finset.range 6, entry a h s.val i r ⦄ := by
  unfold batch.transposed_loop1_loop0
  refine index_loop _ (fun k (z : mldsa.ring.Matrix × Array U64 256#usize) => z.1 = a ∧ ∀ i < 256,
    (z.2.val[i]!).val = ∑ r ∈ Finset.range k, entry a h s.val i r ∧ (z.2.val[i]!).val ≤ k * 2 ^ 46) _ _ _ _ (by decide) ?_ ?_ ?_
  · refine ⟨rfl, fun i hi => ?_⟩
    have one (n : ℕ) (x : U64) (h : i < n) : (List.replicate n x)[i]! = x := by simp [h]
    have : (Array.repeat 256#usize 0#u64).val[i]! = 0#u64 := by rw [Array.repeat_val]; exact one _ _ hi
    exact ⟨congrArg UScalar.val this, (congrArg UScalar.val this).le⟩
  · rintro r it it' ⟨_, z⟩ hr e ⟨rfl, hz⟩
    have hr : r.val < 6 := hr
    unfold batch.transposed_loop1_loop0.body
    simp only [e, bind_tc_ok]
    refine spec_bind (row_spec _ h s r z hs hr fun i hi => ?_) ?_
    · have := (hz i hi).2; have := hb i hi r.val hr; dsimp only at *; omega
    rintro ⟨_, z'⟩ ⟨rfl, hz'⟩
    refine (spec_ok _).2 ⟨_, rfl, rfl, fun i hi => ?_⟩
    have := hz i hi; have := hb i hi r.val hr; have := hz' i hi
    dsimp only at *
    rw [Finset.sum_range_succ]; omega
  · rintro it it' ⟨_, z⟩ e ⟨rfl, hz⟩
    unfold batch.transposed_loop1_loop0.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, rfl, fun i hi => (hz i hi).1⟩
theorem scale_spec (y : Array U64 256#usize) (s : Mldsa.Poly) (hb : ∀ i < 256, (y.val[i]!).val < 2 ^ 52) :
    batch.transposed_loop1_loop1 ⟨0#usize, 256#usize⟩ y s ⦃ r => Mldsa.Red r ∧
      rq r = Vector.ofFn fun i => -eighth * ((y.val[i.val]!).val : Fq) ⦄ := by
  unfold batch.transposed_loop1_loop1
  refine spec_mono (fill_loop _ (fun j (v : U32) => v.val < q ∧ res v = -eighth * ((y.val[j]!).val : Fq)) _ _ _ (by decide) (by decide) ?_ ?_) ?_
  · intro i it it' z _ hi e _ _
    have hi : i.val < 256 := hi
    unfold batch.transposed_loop1_loop1.body
    simp only [e, bind_tc_ok]
    refine spec_bind (read_spec y i hi) fun x ex => spec_bind (Mldsa.reduce_spec x (ex ▸ hb _ hi)) fun u eu => ?_
    have hQ : mldsa.ring.Q.val = 8380417 := by unfold mldsa.ring.Q; rfl
    have hE : batch.EIGHTH.val = 7332865 := by unfold batch.EIGHTH; rfl
    step as ⟨c, ec⟩
    rw [hQ, hE] at ec
    refine spec_bind (Mldsa.mul_spec u c (by rw [eu]; exact Nat.mod_lt _ (by decide)) (by rw [ec]; decide)) fun v ⟨v0, v1⟩ => ?_
    step as ⟨z', ez⟩
    refine ⟨v, v0, ?_, by rw [ez]⟩
    have k : ((8380417 - 7332865 : ℕ) : Fq) = -eighth := by rw [eighth_eq]; decide +kernel
    refine v1.trans ?_
    rw [eu, ec, ← ex, mul_comm]
    exact congrArg₂ (· * ·) k (ZMod.natCast_mod ..)
  · intro it it' z e
    unfold batch.transposed_loop1_loop1.body
    simp [e]
  · rintro r ⟨h1, -⟩
    refine ⟨fun j hj => (h1 j (Nat.zero_le _) hj).1, Vector.ext fun j hj => ?_⟩
    simp only [rq, Vector.getElem_ofFn]
    exact (h1 j (Nat.zero_le _) hj).2

theorem map_res (a : Mldsa.Poly) : a.val.map res = (List.range 256).map fun j => (rq a)[j]! := by
  have : a.val.length = 256 := a.property
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  have hj : j < 256 := by simpa using h2
  simp only [List.getElem_map, List.getElem_range]
  rw [getElem!_pos (rq a) j hj, rq, Vector.getElem_ofFn, getElem!_pos a.val j (by omega)]; rfl
theorem range_place {n : ℕ} (v : Vector Rq n) (s : ℕ) : (List.range (256 * (s + 1))).map (place v) =
    (List.range (256 * s)).map (place v) ++ (List.range 256).map fun j => (v[s]!)[j]! := by
  rw [Nat.mul_succ, List.range_add, List.map_append, List.map_map]
  refine congrArg _ (List.map_congr_left fun j hj => ?_)
  have hj := List.mem_range.1 hj
  simp only [Function.comp, place]
  rw [show (256 * s + j) / 256 = s by omega, show (256 * s + j) % 256 = j by omega]

@[step] theorem transposed_spec (W : Words64) {A : Mat} (a : mldsa.ring.Matrix) (w : Slice U32) (out : alloc.vec.Vec U32) (ha : IsMatrix a A)
    (hw : 1536 ≤ w.val.length) (hr : Red w.val) (ho : out.val.length < 2 ^ 32) (hor : Red out.val) :
    batch.transposed a w out ⦃ r => HoldsQ r.val (out.val.map res ++ transposed A ((w.val.map res).take 1536)) ⦄ := by
  unfold batch.transposed
  refine spec_bind (hats_spec w _ hw hr) fun h hh => ?_
  have hl : ((w.val.map res).take 1536).length = 1536 := by simp; omega
  simp only [transposed, hl, Nat.div_self (by decide : 0 < 1536), List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, flat]
  generalize polysAt 6 ((w.val.map res).take 1536) 0 = V at hh
  generalize hX : (Vector.ofFn fun s : Fin 5 => conj (intt (Vector.ofFn fun i => -eighth * ∑ r : Fin 6, A[r][s][i] * (ntt (conj V[r]))[i]))) = X
  have um := Keys.umax W
  unfold batch.transposed_loop1
  refine index_loop _ (fun k (z : mldsa.ring.Matrix × alloc.vec.Vec U32) => z.1 = a ∧ z.2.val.length = out.val.length + 256 * k ∧
    HoldsQ z.2.val (out.val.map res ++ (List.range (256 * k)).map (place X))) _ _ _ _ (by decide) ⟨rfl, rfl, hor, by simp⟩ ?_ ?_
  · rintro s it it' ⟨_, z⟩ hs e ⟨rfl, zl, z0, z1⟩
    have hs : s.val < 5 := hs
    dsimp only at zl z0 z1 ha
    have cell (r : ℕ) (hr : r < 6) (i : ℕ) (hi : i < 256) := And.intro ((ha.2.2.2.2 ⟨r, hr⟩).1.2 s.val hs i hi) ((hh ⟨r, hr⟩).1 i hi)
    have hb (i : ℕ) (hi : i < 256) (r : ℕ) (hr : r < 6) : entry _ h s.val i r < 2 ^ 46 :=
      (Nat.mul_lt_mul'' (cell r hr i hi).1 (cell r hr i hi).2).trans (by decide)
    unfold batch.transposed_loop1.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (rows_spec _ h s hs hb) ?_
    rintro ⟨_, y⟩ ⟨rfl, hy⟩
    refine spec_bind (scale_spec y _ fun i hi => ?_) fun u ⟨u0, u1⟩ => spec_bind (Mldsa.intt_spec u u0) fun t ⟨t0, t1⟩ => ?_
    · have := Finset.sum_le_card_nsmul (Finset.range 6) _ (2 ^ 46) fun r hr => (hb i hi r (Finset.mem_range.1 hr)).le
      rw [hy i hi]; exact this.trans_lt (by rw [Finset.card_range]; decide)
    have tl : t.val.length = 256 := t.property
    refine spec_bind (conjugate_spec t.to_slice (by simp) (by simpa using red_of_under t0)) fun c ⟨c0, c1⟩ => ?_
    have cl : c.val.length = 256 := c.property
    refine spec_bind (extend_spec' _ (fun _ => rfl) z c.to_slice (by simp; omega)) fun z' ez => ?_
    simp only [spec_ok]
    rw [to_slice_val] at ez c1
    refine ⟨_, rfl, rfl, by rw [ez, List.length_append]; omega, ?_, ?_⟩
    · intro x hx
      rw [ez] at hx
      exact (List.mem_append.1 hx).elim (z0 x) (red_of_under c0 x)
    · have ec : rq c = X[s.val]! := by
        rw [getElem!_pos X s.val hs, ← hX, Vector.getElem_ofFn, c1]
        refine congrArg conj (t1.trans (congrArg intt (u1.trans (congrArg Vector.ofFn (funext fun i => ?_)))))
        rw [hy i.val i.isLt, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun r => ((entry _ h s.val i.val r : ℕ) : Fq)) 6]
        refine congrArg _ (Finset.sum_congr rfl fun r _ => ?_)
        rw [← (hh r).2, ← (ha.2.2.2.2 r).2, entry, Nat.cast_mul]
        simp only [vq, rq, Fin.getElem_fin, Vector.getElem_ofFn]
      show z'.val.map res = _
      rw [ez, List.map_append, z1, range_place, List.append_assoc, map_res, ec]
  · rintro it it' ⟨_, z⟩ e ⟨rfl, -, hz⟩
    unfold batch.transposed_loop1.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, hz⟩

end Refine.NunatakCores.Prep
