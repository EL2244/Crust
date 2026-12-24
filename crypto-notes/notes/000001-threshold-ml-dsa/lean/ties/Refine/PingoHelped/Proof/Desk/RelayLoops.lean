import Refine.PingoHelped.Proof.Desk.RelaySizes
import Rust.PingoHelped.Funs
/-! # The sums of the relay -/
noncomputable section
namespace Refine.PingoHelped.Rl
open Refine.Pingo Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical
open Common (Bytes)
open glaze_helped.pingo.engine.Relay.impl
abbrev Text := alloc.vec.Vec U8
abbrev xor' : Bytes → Bytes → Bytes := List.zipWith (· ^^^ ·)

theorem zip_step (y z : List U8) (i : ℕ) (hi : i < y.length) (hz : i < z.length) :
    (List.zipWith (· ^^^ ·) (y.take i) z ++ y.drop i).set i (y[i] ^^^ z[i]) = List.zipWith (· ^^^ ·) (y.take (i + 1)) z ++ y.drop (i + 1) := by
  have l1 : (List.zipWith (· ^^^ ·) (y.take i) z).length = i := by simp; omega
  rw [List.set_append_right _ _ l1.le, l1, Nat.sub_self, List.drop_eq_getElem_cons hi, List.set_cons_zero, List.take_succ_eq_append_getElem hi]
  refine List.ext_getElem (by simp; omega) fun k h1 h2 => ?_
  simp only [List.getElem_append, List.getElem_zipWith, List.length_zipWith, List.length_take, List.length_append, List.getElem_take,
    List.length_cons, List.length_nil, List.getElem_cons, List.getElem_drop]
  split_ifs <;> first | rfl | omega | (congr 2; omega)
theorem zip_get (y z : List U8) (i : ℕ) (hi : i < y.length) (hz : i < z.length) (h) :
    (List.zipWith (· ^^^ ·) (y.take i) z ++ y.drop i)[i]'h = y[i] := by
  have l1 : (List.zipWith (· ^^^ ·) (y.take i) z).length = i := by simp; omega
  rw [List.getElem_append_right l1.le]; simp [l1]

variable (m : Slice Text)
theorem sum_one (y : Text) (j : Usize) (hj : j.val < m.length) (hy : (m.val[j.val]).length = y.length) :
    round_loop0_loop1_loop0 ⟨0#usize, y.len⟩ m y j ⦃ r => r.val = List.zipWith (· ^^^ ·) y.val (m.val[j.val]).val ⦄ := by
  unfold round_loop0_loop1_loop0
  have hy : (m.val[j.val]).val.length = y.val.length := hy
  refine index_loop _ (fun k (r : Text) => r.val = List.zipWith (· ^^^ ·) (y.val.take k) (m.val[j.val]).val ++ y.val.drop k) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e h
    have hi : i.val < y.val.length := by simpa using hi
    have rl : r.val.length = y.val.length := by rw [h]; simp; omega
    simp only [round_loop0_loop1_loop0.body, e, bind_tc_ok, lift]
    step as ⟨v, hv⟩
    subst hv
    step as ⟨a, ha⟩
    step as ⟨b, back, hb, hback⟩
    refine ⟨_, rfl, ?_⟩
    have : b = y.val[i.val] := by rw [hb]; simp only [h]; exact zip_get _ _ _ hi (by omega) _
    rw [hback, alloc.vec.Vec.set_val_eq, this, ha, h]; exact zip_step _ _ _ hi (by omega)
  · intro it it' r e h
    simp only [round_loop0_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hy] using h⟩
theorem sum_all (t : Usize) (ht : t.val = m.length) (y : Text) (h : ∀ x ∈ m.val, x.length = y.length) :
    round_loop0_loop1 ⟨0#usize, t⟩ m y ⦃ r => bytes r.val = (owned m.val).foldl xor' (bytes y.val) ⦄ := by
  unfold round_loop0_loop1
  refine index_loop _ (fun k (r : Text) => r.length = y.length ∧ bytes r.val = (owned (m.val.take k)).foldl xor' (bytes y.val)) _ _ _ _
    (by simp) ⟨rfl, by simp [owned]⟩ ?_ ?_
  · rintro j it it' r hj e ⟨h1, h2⟩
    have hj : j.val < m.val.length := by show _ < m.length; omega
    have g := h _ (List.getElem_mem hj)
    simp only [round_loop0_loop1.body, e, bind_tc_ok]
    step with sum_one m r j hj (g.trans h1.symm) as ⟨r', hr⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · show r'.val.length = _
      rw [hr, List.length_zipWith, show (m.val[j.val]).val.length = r.val.length from g.trans h1.symm, min_self]; exact h1
    · rw [hr, bytes_xor, h2, List.take_succ_eq_append_getElem hj, owned, owned, List.map_append, List.foldl_append]; rfl
  · rintro it it' r e ⟨-, h2⟩
    simp only [round_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le ht.ge] at h2⟩

/-- The part of message j for place v. -/
def part (x : List Bytes) (j v : ℕ) : Bytes := (x[j]!.drop (32 * if v < j then v else v - 1)).take 32
def Rows (T : ℕ) (r : List Text) (y : ℕ → Bytes) : Prop := r.length = T ∧ ∀ v (h : v < r.length), r[v].length = 32 ∧ bytes r[v].val = y v

theorem toward_one {T y} (r : alloc.vec.Vec Text) (hr : Rows T r.val y) (j a v : Usize) (hj : j.val < m.length) (hv : v.val < T)
    (ha : 32 * a.val + 32 ≤ (m.val[j.val]).length) : round_loop0_loop0_loop0_loop0 ⟨0#usize, 32#usize⟩ m r j a v ⦃ r' =>
      Rows T r'.val (Function.update y v.val (xor' (y v.val) (((bytes (m.val[j.val]).val).drop (32 * a.val)).take 32))) ⦄ := by
  unfold round_loop0_loop0_loop0_loop0
  have ha : 32 * a.val + 32 ≤ (m.val[j.val]).val.length := ha
  have vl : v.val < r.val.length := hr.1 ▸ hv
  have l32 : (r.val[v.val]).val.length = 32 := (hr.2 _ vl).1
  have := (m.val[j.val]).property
  set z := ((m.val[j.val]).val.drop (32 * a.val)).take 32 with hz
  have zl : z.length = 32 := by simp [hz]; omega
  refine index_loop _ (fun k (s : alloc.vec.Vec Text) => ∃ u : Text, s.val = r.val.set v.val u ∧
    u.val = List.zipWith (· ^^^ ·) ((r.val[v.val]).val.take k) z ++ (r.val[v.val]).val.drop k) _ _ _ _ (by simp) ⟨r.val[v.val], by simp, by simp⟩ ?_ ?_
  · rintro i it it' s hi e ⟨u, h1, h2⟩
    have hi : i.val < 32 := by simpa using hi
    have sl : s.val.length = r.val.length := by simp [h1]
    have ul : u.val.length = 32 := by rw [h2]; simp; omega
    simp only [round_loop0_loop0_loop0_loop0.body, e, bind_tc_ok, lift]
    step as ⟨w, hw⟩
    subst hw
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨c, hc⟩
    step as ⟨u', back, hu, hback⟩
    obtain rfl : u' = u := by rw [hu]; simp [h1]
    step as ⟨b, back', hb, hback'⟩
    refine ⟨_, rfl, back' (b ^^^ c), by rw [hback, alloc.vec.Vec.set_val_eq, h1, List.set_set], ?_⟩
    have eb : b = (r.val[v.val]).val[i.val] := by rw [hb]; simp only [h2]; exact zip_get _ _ _ (by omega) (by omega) _
    have ec : c = z[i.val] := by rw [hc]; simp [hz, e2, e1]
    rw [hback', alloc.vec.Vec.set_val_eq, eb, ec, h2]; exact zip_step _ _ _ (by omega) (by omega)
  · rintro it it' s e ⟨u, h1, h2⟩
    simp only [round_loop0_loop0_loop0_loop0.body, e, bind_tc_ok]
    rw [show (32#usize).val = 32 from rfl, List.take_of_length_le l32.le, List.drop_of_length_le l32.le, List.append_nil] at h2
    refine (spec_ok _).2 ⟨_, rfl, by simp [h1, hr.1], fun w hw => ?_⟩
    simp only [h1] at hw ⊢
    by_cases c : v.val = w
    · subst c
      rw [List.getElem_set_self, Function.update_self, h2, bytes_xor, (hr.2 _ vl).2]
      exact ⟨by show u.val.length = 32; rw [h2]; simp [l32, zl], by simp [hz, bytes, List.map_take, List.map_drop]⟩
    · rw [List.getElem_set_ne c, Function.update_of_ne (Ne.symm c)]; exact hr.2 _ _
theorem Rows.congr {T r y y'} (h : Rows T r y) (e : ∀ v < T, y v = y' v) : Rows T r y' :=
  ⟨h.1, fun v hv => e v (h.1 ▸ hv) ▸ h.2 v hv⟩
theorem toward_each {T y} (hT : T ≤ 17) (r : alloc.vec.Vec Text) (hr : Rows T r.val y) (j t : Usize) (hj : j.val < m.length) (hm : m.length = T)
    (ht : t.val + 1 = T) (hx : (m.val[j.val]).length = 32 * t.val) : round_loop0_loop0_loop0 ⟨0#usize, t⟩ m r j ⦃ r' =>
      Rows T r'.val fun v => if v = j.val then y v else xor' (y v) (part (owned m.val) j.val v) ⦄ := by
  unfold round_loop0_loop0_loop0
  have big := @usize_big
  have oj : (owned m.val)[j.val]! = bytes (m.val[j.val]).val := by rw [getElem!_pos _ _ (by simpa [owned] using hj)]; simp [owned]
  refine index_loop _ (fun k (s : alloc.vec.Vec Text) => Rows T s.val fun v =>
    if v ≠ j.val ∧ (if v < j.val then v else v - 1) < k then xor' (y v) (part (owned m.val) j.val v) else y v) _ _ _ _ (by simp) (by simpa using hr) ?_ ?_
  · intro a it it' s ha e h
    simp only [round_loop0_loop0_loop0.body, e, bind_tc_ok]
    have pick : (if a < j then ok a else a + 1#usize : Result Usize) ⦃ v => v.val = if a.val < j.val then a.val else a.val + 1 ⦄ := by
      split
      · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 rfl
      · rw [if_neg (by scalar_tac)]; step as ⟨v, hv⟩; exact hv
    step with pick as ⟨v, hv⟩
    step with toward_one m s h j a v hj (by split at hv <;> omega) (by omega) as ⟨s', hs⟩
    refine ⟨_, rfl, hs.congr fun w _ => ?_⟩
    have back : (if v.val < j.val then v.val else v.val - 1) = a.val ∧ v.val ≠ j.val := by split at hv <;> split <;> omega
    by_cases c : w = v.val
    · subst c
      rw [Function.update_self, if_neg (by omega), if_pos ⟨back.2, by omega⟩, part, oj, back.1]
    · rw [Function.update_of_ne c]
      refine if_congr (and_congr_right fun n => ?_) rfl rfl
      split at hv <;> split <;> omega
  · intro it it' s e h
    simp only [round_loop0_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h.congr fun v hv => ?_⟩
    have : j.val < T := hm ▸ hj
    by_cases c : v = j.val
    · simp [c]
    · rw [if_neg c, if_pos ⟨c, by split <;> omega⟩]
theorem toward_all {T} (hT : 1 ≤ T ∧ T ≤ 17) (z : Bytes) (r : alloc.vec.Vec Text) (hr : Rows T r.val fun _ => z) (t : Usize) (ht : t.val = T) (hm : m.length = T)
    (hx : ∀ x ∈ m.val, x.length = 32 * (T - 1)) : round_loop0_loop0 ⟨0#usize, t⟩ t m r ⦃ r' => owned r'.val =
      (List.range T).map fun v => (((List.range T).filter (· ≠ v)).map fun j => part (owned m.val) j v).foldl xor' z ⦄ := by
  unfold round_loop0_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec Text) => Rows T s.val fun v =>
    (((List.range k).filter (· ≠ v)).map fun j => part (owned m.val) j v).foldl xor' z) _ _ _ _ (by simp) (by simpa using hr) ?_ ?_
  · intro j it it' s hj e h
    have hj' : j.val < m.val.length := by show _ < m.length; omega
    simp only [round_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step with toward_each m hT.2 s h j i hj' hm (by omega) (by rw [hx _ (List.getElem_mem hj')]; congr 1; omega) as ⟨s', hs⟩
    refine ⟨_, rfl, hs.congr fun v _ => ?_⟩
    rw [List.range_succ, List.filter_append, List.map_append, List.foldl_append]
    by_cases c : v = j.val
    · simp [c]
    · simp [c, Ne.symm c]
  · intro it it' s e h
    simp only [round_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [owned, h.1]) fun v h1 h2 => ?_⟩
    simp only [owned, List.getElem_map, List.getElem_range]
    rw [ht] at h
    exact (h.2 v _).2

end Refine.PingoHelped.Rl
