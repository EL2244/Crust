import Refine.GlazeJoined.Statement.WideMet
import Refine.GlazeJoined.Witness.Keys
/-! # Members that entries takes at 13 of 19, and what the test on keys gives each member -/
noncomputable section
namespace Refine.GlazeJoined.Held
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes)
open Fips204 (R)
open Mldsa (par)
open Glaze (Words64 Small Ints Vec ip text strs setOf ip_get)
open Glaze.Dealer (polys Matrix KeyIs)
open glaze.dealer (Member)

theorem parted : Parted := by
  intro r M hs ⟨sym, nz, nd⟩ a ha
  generalize hk : (fun a b : Member => (strs a.pairs.val)[b.id.val]!) = key at sym nz nd
  have ek (a b : Member) : (strs a.pairs.val)[b.id.val]! = key a b := by rw [← hk]
  obtain ⟨ni, -, cut⟩ := List.nodup_append.1 nd
  obtain ⟨rows, cross⟩ := List.nodup_flatMap.1 ni
  have row (i j : ℕ) (h : i ≤ j) (hj : j < M.length) : key M[i] M[j] ∈ (M.drop i).map (key M[i]) :=
    List.mem_map_of_mem (List.mem_iff_getElem.2 ⟨j - i, by simp; omega, by simp [Nat.add_sub_cancel' h]⟩)
  have seat (i : ℕ) (hi : i < M.length) : (M[i], i) ∈ M.zipIdx := List.mem_iff_getElem.2 ⟨i, by simpa using hi, by simp⟩
  have down (i j k l : ℕ) (h : i < k) (hij : i ≤ j) (hkl : k ≤ l) (hj : j < M.length) (hl : l < M.length) : key M[i] M[j] ≠ key M[k] M[l] := fun e => by
    have := List.pairwise_iff_getElem.1 cross i k (by simp; omega) (by simp; omega) h
    simp only [List.getElem_zipIdx, Function.onFun, zero_add] at this
    exact this (row i j hij hj) (e ▸ row k l hkl hl)
  have up (i j k l : ℕ) (hij : i ≤ j) (hkl : k ≤ l) (hj : j < M.length) (hl : l < M.length) (e : key M[i] M[j] = key M[k] M[l]) : i = k ∧ j = l := by
    rcases lt_trichotomy i k with h | rfl | h
    · exact absurd e (down i j k l h hij hkl hj hl)
    · have := (List.Nodup.getElem_inj_iff (rows _ (seat i (by omega))) (i := j - i) (j := l - i) (hi := by simp; omega) (hj := by simp; omega)).1
        (by simpa [Nat.add_sub_cancel' hij, Nat.add_sub_cancel' hkl] using e)
      exact ⟨rfl, by omega⟩
    · exact absurd e.symm (down k l i j h hkl hij hl hj)
  have turn (i j : ℕ) (hi : i < M.length) (hj : j < M.length) : key M[i] M[j] = key M[j] M[i] := sym _ (List.getElem_mem _) _ (List.getElem_mem _)
  have one (i j k : ℕ) (hi : i < M.length) (hj : j < M.length) (hk : k < M.length) (e : key M[i] M[j] = key M[i] M[k]) : j = k := by
    rcases le_total i j with a | a <;> rcases le_total i k with b | b
    · exact (up i j i k a b hj hk e).2
    · have := up i j k i a b hj hi (e.trans (turn i k hi hk)); omega
    · have := up j i i k a b hi hk ((turn j i hj hi).trans e); omega
    · exact (up j i k i a b hi hi ((turn j i hj hi).trans (e.trans (turn i k hi hk)))).1
  have inside (i j : ℕ) (hi : i < M.length) (hj : j < M.length) : key M[i] M[j] ∈ M.zipIdx.flatMap fun (a, i) => (M.drop i).map (key a) := by
    rcases le_total i j with a | a
    · exact List.mem_flatMap.2 ⟨_, seat i hi, row i j a hj⟩
    · exact turn j i hj hi ▸ List.mem_flatMap.2 ⟨_, seat j hj, row j i a hi⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have sz := hs _ ha
  have lp : (strs M[i].pairs.val).length = M[i].pairs.length := by simp [strs]
  have all : (ids M).filter (· < (strs M[i].pairs.val).length) = ids M :=
    List.filter_eq_self.2 fun j hj => by have := sz.2.2.1 j hj; have := sz.2.2.2.2.2.1; simp only [decide_eq_true_eq]; omega
  refine ⟨fun j hj ne e => ?_, ?_⟩
  · by_cases m : j ∈ ids M
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 m
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
      rw [ek, ek] at e
      obtain rfl := one i k i hi hk hi e
      exact ne rfl
    · refine cut _ (inside i i hi hi) _ (List.mem_flatMap.2 ⟨_, ha, List.mem_map.2 ⟨j, List.mem_filter.2 ⟨List.mem_range.2 (lp ▸ hj), by simpa using m⟩, rfl⟩⟩) ?_
      rw [e, ek]
  rw [all, ids, List.map_map]
  refine ⟨fun z => ?_, List.pairwise_iff_getElem.2 fun j k hj hk lt e => ?_⟩
  · obtain ⟨b, hb, e⟩ := List.mem_map.1 z
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    rw [Function.comp, ek] at e
    exact nz (List.mem_append_left _ (e ▸ inside i k hi hk))
  · simp only [List.getElem_map, Function.comp, ek] at e
    exact lt.ne (one i j k hi (by simpa using hj) (by simpa using hk) e)

theorem wideMet : WideMet := by
  intro hw r f hr hp hf num
  have all : ∀ x ∈ allRows, x.1[0]! = 202 → x.1[4]! = 13 ∧ x.1[5]! = 19 ∧ x.1[6]! = 13 ∧ x.2[0]! = 0 ∧ 9 ≤ x.1[2]! ∧ x.1[2]! ≤ 7200 ∧ 9 ≤ x.1[3]! ∧ x.1[3]! ≤ 7200 := by
    decide +kernel
  obtain ⟨u, v, w⟩ : ∃ u v, ints r.core.widths.val = [u, v] := List.length_eq_two.1 (by simp)
  have := all _ hr.1 (by simp [columns, num])
  simp only [columns, w, List.cons_append, List.nil_append, List.getElem!_cons_succ, List.getElem!_cons_zero] at this
  obtain ⟨t5, n5, s5, g0⟩ : r.core.t.val = 13 ∧ r.core.n.val = 19 ∧ r.core.signers.val = 13 ∧ groupSize r = 0 := ⟨by omega, by omega, by omega, this.2.2.2.1⟩
  obtain ⟨-, -, -, -, u1, u2, v1, v2⟩ := this
  have pl := polys_le r.core
  have D1 : scaleOf r = 420 := by rw [scaleOf, t5, n5]; decide
  obtain ⟨a, b, c, κ, γ, ec, -, -, ok', thick⟩ := rest_met hr hf
  obtain ⟨C, row, serves⟩ := alone_spec hr
  set P := par (setOf r.core.format)
  set x := lones P.l (polys r.core) a b
  let all (c : I64) := lones P.l (polys r.core) c c
  have lx : x.val.length = polys r.core := by rw [lones_val a b pl.2]; simp
  have la (c) : (all c).val.length = polys r.core := by rw [lones_val c c pl.2]; simp
  have ga (c) (j) (hj : j < polys r.core) : ip (all c).val[j]! = const c.val := by rw [lones_get _ _ pl.2 j hj, ite_self]
  obtain ⟨p, -, pf, kp, -, -, o1, o2⟩ := spec_imp_exists (of_key_spec hw r.core.format (Array.repeat 32#usize 0#u8) (all 815#i64).deref (by simp [la]; rfl)
    fun y hy v hv => (lones_le (m := 1000) (a := 815#i64) (b := 815#i64) pl.2 (by decide) (by decide) y (by simpa using hy) v hv).trans_lt (by norm_num))
  rw [deref_val] at o1 o2
  set t := image (Mldsa.matrixOf P Fips204.real Mldsa.used _) fun j => ip (all 815#i64).val[j]!
  have l1 : P.k ≤ p.t1.val.length := kp.t1.1.1
  have same (i) (hi : i < P.k) : (p.t1.val.take P.k)[i]! = p.t1.val[i]! := by simp [List.getElem?_take_of_lt hi]
  have l0 : p.t0.val.length = P.k := by simpa using congrArg List.length o2
  have t0 (i : ℕ) (hi : i < P.k) (j : ℕ) (hj : j < 256) : (ip p.t0.val[i]!)[j] = (Fips204.power2Round t[i][j]).2 := by
    have := congrArg (·[i]!) o2
    rw [Glaze.Nonce.map_ip _ _ (by omega), getElem!_pos (Vector.toList _) i (by simpa using hi), Vector.getElem_toList, Vector.getElem_map] at this
    rw [this, Vector.getElem_map]
  let p' : glaze.fips.Public := { p with format := r.core.format, t1 := .from (p.t1.val.take P.k) (by have := p.t1.property; simp) }
  let keys (i : ℕ) := keyed 19 fun j => 1 + max i j * (max i j + 1) / 2 + min i j
  let m (i : Usize) : Member := ⟨i, all (if i.val = 0 then 342300#i64 else 0#i64), x, c, keys i.val⟩
  let M := [0#usize, 1#usize, 2#usize, 3#usize, 4#usize, 5#usize, 6#usize, 7#usize, 8#usize, 9#usize, 10#usize, 11#usize, 12#usize].map m
  have iM : ids M = List.range 13 := rfl
  have each (y) (hy : y ∈ M) : ∃ i : Usize, i.val < 13 ∧ y = m i := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    exact ⟨i, by clear hy; revert i; decide, rfl⟩
  have lk (i : Usize) : (m i).pairs.length = 19 := by
    simpa [strs] using congrArg List.length (keyed_strs (fun j => 1 + max i.val j * (max i.val j + 1) / 2 + min i.val j) (show 19 ≤ 25 by omega))
  have out : outside M = M.flatMap fun a => [13, 14, 15, 16, 17, 18].map ((strs a.pairs.val)[·]!) := List.flatMap_congr fun y hy => by
    obtain ⟨i, -, rfl⟩ := each y hy
    rw [lk, iM]; congr 1
  have low (j : ℕ) (w : ℤ) (h : 9 ≤ w ∧ w ≤ 7200) : floor r j w ≤ j * 815 ^ 2 ∧ 0 < floor r 1 w := by
    rw [floor, floor, if_pos (by omega), if_pos (by omega)]
    have s1 : 81 ≤ w * w := by nlinarith
    have s2 : w * w ≤ 7200 * 7200 := by nlinarith
    have j0 : (0 : ℤ) ≤ j := Int.natCast_nonneg j
    refine ⟨Int.ediv_le_of_le_mul (by norm_num) (by nlinarith), ?_⟩
    rw [mul_assoc]; push_cast; omega
  refine ⟨alone r, p', Mldsa.matrixOf P Fips204.real Mldsa.used _, (all 0#i64).val, M, .replicate 13 (const κ), C, row,
    ⟨kp.pk, kp.matrix, ⟨⟨by simp [p']; exact ⟨le_rfl, l1⟩, fun i hi => ?_⟩, ?_⟩, kp.tr, kp.rho⟩, ?_, by rw [out]; simp [M], fun i hi => ?_⟩
  · rw [alloc.vec.Vec.from_val, same i hi]; exact kp.t1.1.2 i hi
  · refine .trans (congrArg Vector.ofFn (funext fun i => ?_)) kp.t1.2
    rw [alloc.vec.Vec.from_val, same _ i.isLt]
  swap
  · rw [w]; obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    exacts [(low 1 u ⟨u1, u2⟩).2, (low 1 v ⟨v1, v2⟩).2]
  unfold entries
  refine (if_pos ⟨serves _ (by rw [iM, s5]; rfl), g0, ⟨rfl, by simp [p', l1, P], l0, rows_all.2 fun i hi j hj => ?_⟩, ⟨by simp; omega, ?_⟩, fun y hy => ?_, ?_,
    fun j => ip (all 815#i64).val[j]!, fun j hj i => ?_, ?_, ?_⟩).trans ?_
  · simp only [M, m, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, ok', if_neg thick]; rfl
  · have := Fips204.power2Round_spec t[i][j]
    rw [← ip_get _ j hj, t0 i (l0 ▸ hi) j hj]; dsimp only at this; omega
  · rintro _ ⟨⟩
    exact ⟨la _, fun y hy z hz => (lones_le (m := 0) (a := 0#i64) (b := 0#i64) pl.2 (by decide) (by decide) y hy z hz).trans_lt (by norm_num)⟩
  · obtain ⟨i, hi, rfl⟩ := each y hy
    refine ⟨⟨List.mem_range.2 hi, iM ▸ List.pairwise_lt_range, fun i hi => by have := List.mem_range.1 (iM ▸ hi); omega, la _, lx, (lk i).trans n5.symm, ec⟩,
      lones_le pl.2 ?_ ?_, fun e => by have := congrArg UScalar.val e; omega⟩ <;> split <;> decide
  · refine ⟨fun y hy z hz => ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := each y hy
      obtain ⟨j, hj, rfl⟩ := each z hz
      simp only [m, keys, keyed_strs _ (show 19 ≤ 25 by omega)]
      generalize i.val = i, j.val = j at hi hj
      revert j; revert i; decide +kernel
    · rw [out]
      simp only [M, m, keys, List.map_cons, List.map_nil, keyed_strs _ (show 19 ≤ 25 by omega), List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons,
        List.flatMap_nil, List.drop_succ_cons, List.drop_zero, zero_add, Nat.reduceAdd]
      decide +kernel
  · simp only [M, m, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ga _ j hj, const_fin, D1, Option.elim_some]
    by_cases z : i = 0
    · simp only [if_pos z]; decide +kernel
    · simp only [if_neg z]; decide +kernel
  · have lk' : polys r.core = P.l + P.k := rfl
    have sum (n o : ℕ) (h : o + n ≤ polys r.core) : ∑ j ∈ range n, Glaze.sq (ip (all 815#i64).val[o + j]!).toList = n * 815 ^ 2 := by
      rw [sum_congr rfl fun j hj => by rw [ga _ _ (by have := mem_range.1 hj; omega), const_sq], sum_const, card_range, nsmul_eq_mul]; rfl
    have s0 := sum P.l 0 (by omega)
    simp only [zero_add] at s0
    simp only [w, List.getElem!_cons_succ, List.getElem!_cons_zero]
    exact ⟨(low _ u ⟨u1, u2⟩).1.trans_eq s0.symm, (low _ v ⟨v1, v2⟩).1.trans_eq (sum P.k P.l (by omega)).symm⟩
  · have back := (Glaze.Steer.pk_back P (bytes (Array.repeat 32#usize 0#u8).val) (by simp) (t.map (·.map fun x => (Fips204.power2Round x).1)) fun k i => by
      have := Fips204.power2Round_spec t[k.val][i.val]
      simp only [Fin.getElem_fin, Vector.getElem_map]; dsimp only at this; omega).1
    refine Vector.ext fun i hi => Vector.ext fun j hj => ?_
    have : ((t[i][j]).val : ℤ) = (Fips204.power2Round t[i][j]).1 * 2 ^ 13 + (Fips204.power2Round t[i][j]).2 := (Fips204.power2Round_spec t[i][j]).1
    have e : (Fips204.pkDecode P (text p.pk)).2 = t.map (·.map fun x => (Fips204.power2Round x).1) := by rw [o1]; exact congrArg Prod.snd back
    show t[i][j] = (Fips204.modq (.ofFn fun i : Fin P.k => .ofFn fun c => 2 ^ 13 * (Fips204.pkDecode P (text p.pk)).2[i][c] + (ip p.t0.val[i.val]!)[c]))[i][j]
    simp only [Fips204.modq, Fips204.toRq, Vector.getElem_map, Vector.getElem_ofFn, Fin.getElem_fin, e, t0 i hi j hj]
    rw [mul_comm, ← this, Int.cast_natCast, ZMod.natCast_zmod_val]

end Refine.GlazeJoined.Held
