import Refine.NunatakCores.Statement.Import
import Refine.NunatakCores.Proof.Keys.Read
/-! # Tools for the owner's tests and a holder's string -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open nunatak_cores.key (Group Share)
open nunatak_cores.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA skDecode power2Round modq matrixVectorNTT ntt intt)
open Refine.Mldsa (vq AllRed IsMatrix IsSecret Gives used matrixOf read)

open Keys
namespace Taken
theorem poly_ne (a b : Mldsa.Poly) (ha : Mldsa.Red a) (hb : Mldsa.Red b) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU32 a b ⦃ r => (r = true ↔ Mldsa.rq a ≠ Mldsa.rq b) ⦄ := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU32 a.to_slice b.to_slice
    fun x y => by simp)
  have e' : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 a b = ok r := by
    rw [← e]; simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
  have same : a.to_slice = b.to_slice ↔ Mldsa.rq a = Mldsa.rq b := by
    rw [Slice.eq_iff, to_slice_val, to_slice_val]
    refine ⟨fun h => by rw [Aeneas.Std.Array.ext _ _ h], fun h => ?_⟩
    have la : a.val.length = 256 := a.property
    have lb : b.val.length = 256 := b.property
    refine List.ext_getElem (la.trans lb.symm) fun j h1 h2 => ?_
    have hj : j < 256 := la ▸ h1
    have := congrArg (fun v : Rq => (v[j]'hj).val) h
    simp only [Mldsa.rq, Vector.getElem_ofFn, ZMod.val_natCast, Nat.mod_eq_of_lt (ha j hj), Nat.mod_eq_of_lt (hb j hj)] at this
    rw [← getElem!_pos a.val j h1, ← getElem!_pos b.val j h2]
    exact UScalar.eq_of_val_eq this
  simp only [core.array.equality.PartialEqArray.ne, e', bind_tc_ok, spec_ok, decide_eq_true_eq, h, same]
theorem norm_small (v : List Mldsa.Poly) (n : ℕ) (h : AllRed v n) : Fips204.norm (Fips204.centre (vq v n)) < 2 ^ 31 := by
  have all (l : List ℕ) (m : ℕ) (hm : m < 2 ^ 31) (hl : ∀ i ∈ l, i < n) :
      l.foldl (fun m i => max m (Mldsa.norm1 (Fips204.centre (vq v n))[i]!)) m < 2 ^ 31 := by
    induction l generalizing m with
    | nil => exact hm
    | cons i l ih =>
      have hi := hl i List.mem_cons_self
      refine ih _ (max_lt hm ?_) fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have := Mldsa.centre1_small _ (h.2 i hi)
      rw [getElem!_pos _ i hi, Fips204.centre, Vector.getElem_map, Mldsa.vq_getElem v n i hi]
      exact this.trans_lt (by decide)
  rw [Mldsa.norm_eq]
  exact all _ _ (by norm_num) fun i hi => List.mem_range.1 hi
theorem loop_spec (a z : Array Mldsa.Poly 8#usize) (t : Array Mldsa.Poly 6#usize) (ha : AllRed a.val 6) (hz : AllRed z.val 6)
    (ht : AllRed t.val 6) : nunatak_cores.import.group_of_loop ⟨0#usize, 6#usize⟩ a z t false ⦃ r d => AllRed r.val 6 ∧
      vq r.val 6 = Fips204.add (vq t.val 6) (vq a.val 6) ∧
      (d = true ↔ vq z.val 6 ≠ modq ((vq r.val 6).map (·.map fun x => (power2Round x).2))) ⦄ := by
  unfold nunatak_cores.import.group_of_loop
  let sum (i : ℕ) : Rq := Vector.zipWith (· + ·) (Mldsa.rq t.val[i]!) (Mldsa.rq a.val[i]!)
  refine index_loop _ (fun k (x : Array Mldsa.Poly 6#usize × Bool) => (∀ i < k, Mldsa.Red x.1.val[i]! ∧ Mldsa.rq x.1.val[i]! = sum i) ∧
    (∀ i, k ≤ i → x.1.val[i]! = t.val[i]!) ∧
    (x.2 = true ↔ ∃ i < k, Fips204.toRq ((sum i).map fun x => (power2Round x).2) ≠ Mldsa.rq z.val[i]!)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨x, d⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < 6 := by simpa using hi
    dsimp only at h1 h2 h3
    simp only [nunatak_cores.import.group_of_loop.body, e, bind_tc_ok, ct.open_slice, lift]
    step as ⟨u, back, hu, hb⟩
    step with Mldsa.read_spec as ⟨v, hv⟩
    obtain rfl : u = t.val[i.val]! := by rw [← h2 _ le_rfl, hu, getElem!_pos]
    have := ht.2 _ hi
    have : Mldsa.Red v := hv ▸ ha.2 _ hi
    step as ⟨w, w1, w2⟩
    have g (j : ℕ) : (back w).val[j]! = if j = i.val then w else x.val[j]! := by rw [hb]; exact Mldsa.set_get x i w j hi
    step with Mldsa.read_spec as ⟨y1, hy1⟩
    step with Mldsa.read_spec as ⟨y2, hy2⟩
    step with Mldsa.read_spec as ⟨y3, hy3⟩
    obtain rfl : y3 = w := by rw [hy3, g, if_pos rfl]
    step with Mldsa.power2rounds_spec y3 w1 as ⟨hi1, lo, p1, p2, p3, p4⟩
    step with Mldsa.lifted_spec lo (p3.trans_lt (by decide)) as ⟨l, l1, l2⟩
    step with Mldsa.read_spec as ⟨y4, hy4⟩
    step with poly_ne l y4 l1 (hy4 ▸ hz.2 _ hi) as ⟨b, hb'⟩
    have ew : Mldsa.rq y3 = sum i.val := by rw [w2, hv]
    refine ⟨_, rfl, fun j hj => ?_, fun j hj => ?_, ?_⟩
    · dsimp only
      rw [g]
      split
      · rename_i c; exact ⟨w1, c ▸ ew⟩
      · exact h1 j (by omega)
    · dsimp only
      rw [g, if_neg (by omega)]; exact h2 j (by omega)
    · dsimp only
      rw [Bool.or_eq_true, h3, hb', l2, p4, ew, hy4]
      refine ⟨?_, fun ⟨j, hj, c⟩ => ?_⟩
      · rintro (⟨j, hj, c⟩ | c)
        exacts [⟨j, by omega, c⟩, ⟨_, by omega, c⟩]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c' | rfl
        exacts [.inl ⟨j, c', c⟩, .inr c]
  · rintro it it' ⟨x, d⟩ e ⟨h1, -, h3⟩
    dsimp only at h1 h3
    simp only [nunatak_cores.import.group_of_loop.body, e, bind_tc_ok]
    have ev : vq x.val 6 = Fips204.add (vq t.val 6) (vq a.val 6) := Mldsa.vq_ext fun j hj => by
      rw [(h1 j hj).2, Fips204.add, Vector.getElem_zipWith, Mldsa.vq_getElem, Mldsa.vq_getElem]
    refine (spec_ok _).2 ⟨_, rfl, ⟨by simp, fun j hj => (h1 j hj).1⟩, ev, h3.trans ?_⟩
    have cell (j : ℕ) (hj : j < 6) : (modq ((vq x.val 6).map (·.map fun x => (power2Round x).2)))[j] =
        Fips204.toRq ((sum j).map fun x => (power2Round x).2) := by
      rw [modq, Vector.getElem_map, Vector.getElem_map, Mldsa.vq_getElem, (h1 j hj).2]
    refine ⟨fun ⟨j, hj, c⟩ E => c ?_, fun c => ?_⟩
    · rw [← cell j hj, ← E]; exact Mldsa.vq_getElem z.val 6 j hj
    · by_contra n
      refine c (Mldsa.vq_ext fun j hj => ?_)
      rw [cell j hj]
      by_contra m
      exact n ⟨j, hj, fun E => m E.symm⟩
theorem pieces (l : List U8) (h : 4645 ≤ l.length) : l = l.take 4580 ++ [l[4580]!] ++ l.slice 4581 4645 ++ l.drop 4645 := by
  have one (i : ℕ) (hi : i < l.length) : l.take (i + 1) = l.take i ++ [l[i]!] := by
    rw [List.take_succ_eq_append_getElem hi, getElem!_pos l i hi]
  have run (i j : ℕ) (hij : i ≤ j) : l.take j = l.take i ++ l.slice i j := by
    rw [List.slice, ← List.take_add, Nat.add_sub_cancel' hij]
  rw [← one 4580 (by omega), ← run _ _ (by omega), List.take_append_drop]
theorem name_eq (l : List U8) : bytes (l.slice 4581 4645) = ((bytes l).drop 4581).take 64 := by
  rw [List.slice, bytes_take, bytes_drop]
theorem at_eq (l : List U8) (h : 4645 ≤ l.length) : ((bytes l)[4580]!).val = (l[4580]!).val := by
  rw [getElem!_pos (bytes l) 4580 (by simp; omega), getElem!_pos l 4580 (by omega)]; simp [bytes]
theorem brought {p owner setup j pk} {l : List U8} {sh : Share} (h : Brings p owner setup j pk (bytes l) sh) :
    groupBytes sh.group = bytes (l.take 4580) ∧ vectors sh = bytes (l.drop 4645) := by
  obtain ⟨f, -, -, hl, e⟩ := h
  rw [bytes_length] at hl
  have c := congrArg bytes (pieces l hl)
  simp only [bytes_append] at c
  obtain ⟨e, e4⟩ := List.append_inj (e.symm.trans c) (by simp [groupBytes_length f.group, List.slice]; omega)
  obtain ⟨e, -⟩ := List.append_inj e (by simp [groupBytes_length f.group]; omega)
  obtain ⟨e1, -⟩ := List.append_inj e (by simp [groupBytes_length f.group]; omega)
  exact ⟨e1, e4⟩
theorem vec_eq (v : alloc.vec.Vec U8) (s : Slice U8) : alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global core.cmp.PartialEqU8 v s =
    ok (decide (v.val = s.val)) := by
  unfold alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq
  split
  · rw [core.cmp.listEq_lawful _ fun x y => by simp]
  · rename_i hl
    rw [decide_eq_false fun e => hl (by rw [e])]
end Taken

end Refine.NunatakCores.Proof
