import Refine.GlazeLasting.Proof.Many.Kept
import Refine.GlazeLasting.Proof.Sponges.Round
import Refine.GlazeLasting.Proof.Use.Arith
import Refine.Mldsa.Proof.Wipe
/-! # Draws from up to four streams side by side -/
noncomputable section
namespace Refine.GlazeLasting.Many
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting
open Common (Bytes)
open Fips204 Fips204.Keccak Mldsa
open Glaze (Flow Runs loop_turn loop_div)
open GlazeJoined.Tree (W get_W)
open Sponges

theorem load_spec (starts : Slice zq.many.Start) (h : starts.length ≤ 4) (s : lanes.Sponges 4#usize) :
    zq.many.fill_loop0 ⟨0#usize, starts.len⟩ starts s ⦃ r => ∀ l < starts.length, stateAt r.state l = st starts.val[l]! ⦄ := by
  unfold zq.many.fill_loop0
  refine index_loop _ (fun k (q : lanes.Sponges 4#usize) => ∀ l < k, ∀ w < 25, V q.state w l = W starts.val[l]! w) _ _ _ _ (by simp)
    (fun l h => by simp at h) ?_ ?_
  · rintro l it it' q hl e h2
    have hl' : l.val < starts.val.length := by simpa using hl
    simp only [zq.many.fill_loop0.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun (r : lanes.Sponges 4#usize) => ∀ w j, V r.state w j = if w < 25 ∧ j = l.val then W starts.val[l.val]! w else V q.state w j) ?_
      fun r hr => (spec_ok _).2 ⟨r, rfl, fun j hj w hw => ?_⟩
    · unfold zq.many.fill_loop0_loop0
      refine index_loop _ (fun k (r : lanes.Sponges 4#usize) => ∀ w j, V r.state w j = if w < k ∧ j = l.val then W starts.val[l.val]! w else V q.state w j)
        _ _ _ _ (by simp) (fun w j => by simp) ?_ ?_
      · rintro w it it' r hw e g
        have hw' : w.val < 25 := by simpa using hw
        simp only [zq.many.fill_loop0_loop0.body, e, bind_tc_ok]
        step as ⟨x, hx⟩
        step with get_W x w (by simpa using hw') as ⟨u, hu⟩
        refine put_V r.state w l (by simpa using hw') (by simp at h ⊢; omega) _ _ _ fun bk y hy => (spec_ok _).2 ⟨_, rfl, fun m j => ?_⟩
        show V (bk y) m j = _
        rw [hy, g, hu, hx, ← getElem!_pos starts.val l.val hl']
        split_ifs <;> first | rfl | omega | (congr 1; omega)
      · rintro it it' r e g
        simp only [zq.many.fill_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨r, rfl, g⟩
    · rw [hr]
      split_ifs with c
      · rw [c.2]
      · exact h2 j (by omega) w hw
  · rintro it it' q e h2
    simp only [zq.many.fill_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨q, rfl, fun l hl => Round.lane_ext fun w hw => ?_⟩
    rw [lane_at _ _ _ hw, h2 l (by simpa using hl) w hw, Round.lane_st _ _ hw]; rfl

theorem word_bytes (A : State) (w : ℕ) : le 8 (lane A w).toNat = read (readByte A) (8 * w) 8 := by
  refine List.ext_getElem (by simp [Mldsa.read]) fun i h1 h2 => ?_
  have : i < 8 := by simpa using h1
  simp only [Mldsa.read, List.getElem_ofFn, le, List.getElem_map, List.getElem_range]
  rw [readByte, show (8 * w + i) / 8 = w by omega, show (8 * w + i) % 8 = i by omega, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow_mul]
  rfl
theorem read_add (f : Flow) (a n k : ℕ) : read f a (n + k) = read f a n ++ read f (a + n) k := by
  simp [Mldsa.read, List.ofFn_add, Nat.add_assoc]
theorem setSlice_eq {α : Type} (l s : List α) (i : ℕ) (h : i + s.length ≤ l.length) : l.setSlice! i s = l.take i ++ (s ++ l.drop (i + s.length)) := by
  simp [List.setSlice!, Nat.min_eq_left (show s.length ≤ l.length - i by omega)]
theorem setSlice_get {α : Type} [Inhabited α] (l s : List α) (i : ℕ) (h : i + s.length ≤ l.length) (p : ℕ) :
    (l.setSlice! i s)[p]! = if i ≤ p ∧ p < i + s.length then s[p - i]! else l[p]! := by
  rw [setSlice_eq l s i h]
  have e : (l.take i).length = i := by simp; omega
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append, e, List.getElem?_take, List.getElem?_drop]
  split_ifs <;> first | rfl | omega | (congr 2; omega)
theorem block_spec (s : lanes.Sponges 4#usize) (b : Array U8 136#usize) (l : Usize) (hl : l.val < 4) :
    zq.many.fill_loop1_loop0_loop0 ⟨0#usize, 17#usize⟩ s b l ⦃ s' r => s' = s ∧ bytes r.val = read (readByte (stateAt s.state l.val)) 0 136 ⦄ := by
  unfold zq.many.fill_loop1_loop0_loop0
  refine index_loop _ (fun k (r : Array U8 136#usize) => (bytes r.val).take (8 * k) = read (readByte (stateAt s.state l.val)) 0 (8 * k))
    _ _ _ _ (by simp) rfl ?_ ?_
  · rintro w it it' r hw e g
    have hw' : w.val < 17 := by simpa using hw
    simp only [zq.many.fill_loop1_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨x, back, hx, hx', hb⟩
    refine get_V s.state w l (by simp; omega) (by simpa using hl) _ _ fun u hu => ?_
    simp only [lift, bind_tc_ok]
    step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    have ey : bytes y.val = read (readByte (stateAt s.state l.val)) (8 * w.val) 8 := by
      rw [hy, to_slice_val, u64_to_le, ← word_bytes, lane_at _ _ _ (by omega), ← hu]; rfl
    have ly : y.val.length = 8 := by rw [← bytes_length, ey, read_length]
    have lr : r.val.length = 136 := by simp
    rw [hb, setSlice_eq _ _ _ (by omega), show 8 * (w.val + 1) = 8 * w.val + 8 by omega, read_add, ← g, Nat.zero_add, ← ey, ← List.append_assoc,
      bytes_append, List.take_left' (by simp only [bytes_length, List.length_append, List.length_take]; omega), bytes_append, bytes_take, hi]
  · rintro it it' r e g
    simp only [zq.many.fill_loop1_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, (List.take_of_length_le (by simp)).symm.trans g⟩

theorem flat_are {c : ℕ} : ∀ {y : List (List ZQ)} {m : ℕ} {x : List zq.Zq}, y.length = m → m * c ≤ x.length → (∀ v ∈ y, v.length = c) →
    (∀ l < m, ∀ i < c, IsZ x[l * c + i]! (y[l]!)[i]!) → AreZ (x.take (m * c)) y.flatten
  | [], _, _, rfl, _, _, _ => by simpa using AreZ.empty
  | v :: y, _, x, rfl, hx, hv, h => by
    have lv := hv v (by simp)
    rw [List.length_cons, Nat.succ_mul] at hx ⊢
    rw [Nat.add_comm, List.take_add, List.flatten_cons]
    refine AreZ.append (.of_get (by simp; omega) fun i hi => ?_) (flat_are rfl (by simp; omega) (fun w hw => hv w (by simp [hw])) fun l hl i hi => ?_)
    · have hi : i < c := by simp at hi; omega
      simpa [List.getElem!_eq_getElem?_getD, List.getElem?_take, hi] using h 0 (by simp) i hi
    · have := h (l + 1) (by simpa using hl) i hi
      rw [Nat.succ_mul] at this
      simpa [List.getElem!_eq_getElem?_getD, show c + (l * c + i) = l * c + c + i by omega] using this

/-- Lane l has read K l candidates. -/
structure Has (fs : List Flow) (c : ℕ) (out0 : List zq.Zq) (K : ℕ → ℕ) (out : List zq.Zq) (d : Array Usize 4#usize) (left : ℕ) : Prop where
  len : out.length = out0.length
  count : ∀ l < fs.length, d.val[l]!.val = min c (kept fs[l]! (K l)).length
  zero : ∀ l, fs.length ≤ l → l < 4 → d.val[l]!.val = 0
  held : ∀ l < fs.length, ∀ i < d.val[l]!.val, IsZ out[l * c + i]! (kept fs[l]! (K l))[i]!
  rest : ∀ p, fs.length * c ≤ p → out[p]! = out0[p]!
  sum : left + (d.val[0]!.val + d.val[1]!.val + d.val[2]!.val + d.val[3]!.val) = fs.length * c

variable [Arith.Laws] {fs : List Flow} {count : Usize} {out0 : List zq.Zq}
theorem lanes_spec (n : Usize) (hn : n.val = fs.length) (hm : fs.length ≤ 4) (ho : fs.length * count.val ≤ out0.length) (k : ℕ)
    (s : lanes.Sponges 4#usize) (hs : ∀ l < fs.length, read (readByte (stateAt s.state l)) 0 136 = read fs[l]! (136 * k) 136)
    (out : Slice zq.Zq) (d) (b) (eight) (left : Usize) (h : Has fs count.val out0 (fun _ => 8 * k) out.val d left.val) :
    zq.many.fill_loop1_loop0 ⟨0#usize, n⟩ count out s d b eight left ⦃ r =>
      r.2.1 = s ∧ Has fs count.val out0 (fun _ => 8 * (k + 1)) r.1.val r.2.2.1 r.2.2.2.2.2.val ⦄ := by
  unfold zq.many.fill_loop1_loop0
  refine index_loop _ (fun j (q : Slice zq.Zq × lanes.Sponges 4#usize × Array Usize 4#usize × Array U8 136#usize × Array zq.Zq 8#usize × Usize) =>
    q.2.1 = s ∧ Has fs count.val out0 (fun l => if l < j then 8 * (k + 1) else 8 * k) q.1.val q.2.2.1 q.2.2.2.2.2.val) _ _ _ _ (by simp)
    ⟨rfl, by simpa using h⟩ ?_ ?_
  · rintro l it it' ⟨o, s', d, b, eight, left⟩ hl e ⟨rfl, g⟩
    dsimp only at g hs
    have hl' : l.val < fs.length := by omega
    simp only [zq.many.fill_loop1_loop0.body, e, bind_tc_ok]
    step with block_spec s' b l (by omega) as ⟨s1, b1, e1, e2⟩
    rw [hs _ hl'] at e2
    simp only [lift, bind_tc_ok, Array.to_slice_mut]
    step with Arith.Laws.keep b1.to_slice eight.to_slice 0#usize (by simp) as ⟨kp, s2, k1, x, k2, k3⟩
    simp only [to_slice_val, e2] at k1 k2 k3
    have k8 := keptZ_le fs[l.val]! (136 * k)
    have blk := kept_block fs[l.val]! k
    generalize keptZ (read fs[l.val]! (136 * k) 136) = z at *
    have cnt := g.count _ hl'
    simp only [Nat.lt_irrefl, if_false] at cnt
    have rm := (room (d := fun j => d.val[j]!.val) hm (fun j hj => by rw [g.count j hj]; omega) g.zero g.sum).1 _ hl'
    have top : out0.length ≤ Usize.max := by rw [← g.len]; exact o.property
    have mul : (l.val + 1) * count.val ≤ fs.length * count.val := Nat.mul_le_mul_right _ hl'
    rw [Nat.succ_mul] at mul
    have dl : d.val[l.val]'(by simp; omega) = d.val[l.val]! := (getElem!_pos d.val l.val (by simp; omega)).symm
    step as ⟨i, hi⟩
    rw [dl] at hi
    subst hi
    step as ⟨due, hdue⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    rw [dl] at hi2
    subst hi2
    step as ⟨p, hp⟩
    have lx := k2.length
    have l2 : s2.val.length = 8 := by rw [k3]; simp; omega
    have e8 : (eight.from_slice s2).val = s2.val := by simp only [Array.from_slice]; rw [dif_pos (show s2.val.length = (8#usize).val from l2)]; simp
    refine spec_bind (Pₘ := fun q => q.1 = eight.from_slice s2 ∧ q.2.val = min kp.val due.val) (by split <;> exact (spec_ok _).2 ⟨rfl, by scalar_tac⟩) ?_
    rintro ⟨_, t⟩ ⟨rfl, ht⟩
    dsimp only at ht ⊢
    have lo := g.len
    step as ⟨i3, hi3⟩
    step as ⟨s3, back, t1, t2, t3⟩
    step as ⟨s4, u1, u2⟩
    step with core.slice.Slice.copy_from_slice.step_spec zq.Zq.Insts.CoreMarkerCopy s3 s4 (by omega) as ⟨s5, u3⟩
    step as ⟨i4, hi4⟩
    rw [dl] at hi4
    subst hi4
    step as ⟨i5, hi5⟩
    step as ⟨a, ha⟩
    step as ⟨left1, hleft⟩
    have e4 : s5.val = x.take t.val := by
      rw [u3, u1, to_slice_val, e8, k3]; simp [List.slice, List.take_append_of_le_length (show t.val ≤ x.length by omega)]
    have l5 : s5.val.length = t.val := by rw [e4]; simp; omega
    have eo : ∀ q, (back s5).val[q]! = if p.val ≤ q ∧ q < p.val + t.val then x[q - p.val]! else o.val[q]! := fun q => by
      rw [t3, Slice.setSlice!_val, setSlice_get _ _ _ (by omega), l5, e4]
      split_ifs with c
      · simp [List.getElem!_eq_getElem?_getD, show q - p.val < t.val by omega]
      · rfl
    have ea : ∀ j, a.val[j]!.val = if j = l.val then d.val[l.val]!.val + t.val else d.val[j]!.val := fun j => by
      rw [ha, Array.set_val_eq]
      by_cases c : j = l.val
      · subst c; rw [if_pos rfl, getElem!_pos _ _ (by simp; omega), List.getElem_set_self, hi5]
      · rw [if_neg c]; simp [List.getElem!_eq_getElem?_getD, Ne.symm c]
    refine ⟨_, rfl, e1, by rw [← lo]; show (back s5).val.length = _; rw [t3]; simp, fun j hj => ?_, fun j h1 h2 => ?_, fun j hj i hi => ?_, fun q hq => ?_, ?_⟩
    · show a.val[j]!.val = _
      rw [ea]
      by_cases c : j = l.val
      · subst c; simp only [if_true, Nat.lt_succ_self, blk, List.length_append]; omega
      · rw [if_neg c, g.count j hj]; congr 3; exact if_congr (by omega) rfl rfl
    · show a.val[j]!.val = _
      rw [ea, if_neg (by omega), g.zero j h1 h2]
    · show IsZ (back s5).val[_]! _
      replace hi : i < a.val[j]!.val := hi
      rw [ea] at hi
      rw [eo]
      by_cases c : j = l.val
      · subst c
        simp only [if_true, Nat.lt_succ_self, blk] at hi ⊢
        split_ifs with c'
        · have e : d.val[l.val]!.val = (kept fs[l.val]! (8 * k)).length := by omega
          rw [show (kept fs[l.val]! (8 * k) ++ z)[i]! = z[l.val * count.val + i - p.val]! by
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem!_eq_getElem?_getD (l := z)]; congr 2; omega]
          exact k2.get! (by omega)
        · have := g.held _ hl' i (by omega)
          simp only [Nat.lt_irrefl, if_false] at this
          rwa [show (kept fs[l.val]! (8 * k) ++ z)[i]! = (kept fs[l.val]! (8 * k))[i]! by
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]]
      · rw [if_neg c] at hi
        have cj := g.count j hj
        have : ¬ (p.val ≤ j * count.val + i ∧ j * count.val + i < p.val + t.val) := by
          rcases Nat.lt_or_gt_of_ne c with c | c
          · have := Nat.mul_le_mul_right count.val (show j + 1 ≤ l.val from c); rw [Nat.succ_mul] at this; omega
          · have := Nat.mul_le_mul_right count.val (show l.val + 1 ≤ j from c); rw [Nat.succ_mul] at this; omega
        rw [if_neg this, show (if j < l.val + 1 then 8 * (k + 1) else 8 * k) = if j < l.val then 8 * (k + 1) else 8 * k from if_congr (by omega) rfl rfl]
        exact g.held j hj i hi
    · show (back s5).val[q]! = _
      rw [eo, if_neg (by omega), g.rest q hq]
    · show left1.val + (a.val[0]!.val + a.val[1]!.val + a.val[2]!.val + a.val[3]!.val) = _
      have := g.sum
      rw [ea, ea, ea, ea]
      have l4 : l.val = 0 ∨ l.val = 1 ∨ l.val = 2 ∨ l.val = 3 := by omega
      rcases l4 with c | c | c | c <;> simp only [c, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, Nat.reduceEqDiff, if_true, if_false] <;> omega
  · rintro it it' ⟨o, s', d, b, eight, left⟩ e ⟨rfl, g⟩
    simp only [zq.many.fill_loop1_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, g.len, fun l hl => ?_, g.zero, fun l hl => ?_, g.rest, g.sum⟩
    · simpa [hn, hl] using g.count l hl
    · simpa [hn, hl] using g.held l hl

abbrev Turn := Slice zq.Zq × lanes.Sponges 4#usize × Array Usize 4#usize × Array U8 136#usize × Array zq.Zq 8#usize × Usize
/-- After k blocks. -/
def After (starts : Slice zq.many.Start) (fs : List Flow) (c : ℕ) (out0 : List zq.Zq) (k : ℕ) (q : Turn) : Prop :=
  (∀ l < fs.length, stateAt q.2.1.state l = (keccakP 24)^[k] (st starts.val[l]!)) ∧ Has fs c out0 (fun _ => 8 * k) q.1.val q.2.2.1 q.2.2.2.2.2.val
theorem turn_spec {starts : Slice zq.many.Start} (hf : List.Forall₂ IsStart starts.val fs) (hm : fs.length ≤ 4) (ho : fs.length * count.val ≤ out0.length)
    {k} {q : Turn} (h : After starts fs count.val out0 k q) :
    zq.many.fill_loop1.body starts count q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 ⦃ r =>
      if q.2.2.2.2.2.val = 0 then r = .done (q.1, q.2.2.2.1, q.2.2.2.2.1) else ∃ q', r = .cont q' ∧ After starts fs count.val out0 (k + 1) q' ⦄ := by
  obtain ⟨o, s, d, b, eight, left⟩ := q
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2 ⊢
  unfold zq.many.fill_loop1.body
  split
  · refine spec_bind (whole_spec s) fun s1 e1 => ?_
    have e : ∀ l < fs.length, stateAt s1.state l = (keccakP 24)^[k + 1] (st starts.val[l]!) := fun l hl => by
      rw [e1 l (by simp; omega), h1 l hl, Function.iterate_succ_apply']
    refine spec_bind (lanes_spec starts.len (by simpa using hf.length_eq) hm ho k s1 (fun l hl => ?_) o d b eight left h2) ?_
    · have g : IsStart starts.val[l]! fs[l]! := by
        rw [getElem!_pos fs l hl, getElem!_pos _ l (hf.length_eq ▸ hl)]; exact hf.get _ hl
      refine congrArg List.ofFn (funext fun j => ?_)
      have := j.isLt
      rw [g, e l hl, show (136 * k + j.val) / 136 = k by omega, show (136 * k + j.val) % 136 = 0 + j.val by omega]
    · rintro ⟨o', s', d', b', e', left'⟩ ⟨rfl, g⟩
      refine (spec_ok _).2 ?_
      rw [if_neg (by scalar_tac)]
      exact ⟨_, rfl, e, g⟩
  · exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)])

theorem fill_spec (starts : Slice zq.many.Start) (count : Usize) (out : Slice zq.Zq) (hf : List.Forall₂ IsStart starts.val fs) (hm : starts.length ≤ 4)
    (ho : starts.length * count.val ≤ out.length) : Runs (zq.many.fill starts count out) (fs.mapM (drawsQ · count.val)) fun r y =>
      r.length = out.length ∧ AreZ (r.val.take (starts.length * count.val)) y.flatten ∧ (∀ v ∈ y, v.length = count.val) ∧
        r.val.drop (starts.length * count.val) = out.val.drop (starts.length * count.val) := by
  have n : starts.length = fs.length := hf.length_eq
  have top : out.length ≤ Usize.max := out.property
  unfold zq.many.fill
  simp only [lanes.Sponges.empty, bind_tc_ok]
  refine Runs.step ?_
  step as ⟨left, hleft⟩
  simp only [Slice.len_val] at hleft
  refine Runs.step (spec_mono (load_spec starts hm _) fun s hs => ?_)
  rw [n] at hm ho hleft hs ⊢
  have h0 : After starts fs count.val out.val 0 (out, s, Array.repeat 4#usize 0#usize, Array.repeat 136#usize 0#u8, Array.repeat 8#usize zq.Zq.ZERO, left) := by
    have z : ∀ l < 4, ((Array.repeat 4#usize 0#usize).val[l]!).val = 0 := by decide
    exact ⟨hs, rfl, fun l hl => by rw [z l (by omega)]; simp [kept], fun l _ hl => z l hl, fun l hl i hi => by rw [z l (by omega)] at hi; omega,
      fun _ _ => rfl, by rw [z 0 (by omega), z 1 (by omega), z 2 (by omega), z 3 (by omega)]; exact hleft⟩
  have full {k} {q : Turn} (h : After starts fs count.val out.val k q) :
      q.2.2.2.2.2.val = 0 ↔ ∀ l < fs.length, count.val ≤ (kept fs[l]! (8 * k)).length := by
    have := room (d := fun j => q.2.2.1.val[j]!.val) hm (fun j hj => by rw [h.2.count j hj]; omega) h.2.zero h.2.sum
    exact ⟨fun e l hl => by have := this.1 l hl; have := h.2.count l hl; omega, fun e => this.2 fun l hl => by have := e l hl; have := h.2.count l hl; omega⟩
  have mem {k} (e : ∀ l < fs.length, count.val ≤ (kept fs[l]! (8 * k)).length) : fs.mapM (drawsQ · count.val) = some (fs.map fun f => (kept f (8 * k)).take count.val) :=
    mapM_of fun f hf => by obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hf; exact drawsQ_of (by simpa [hl] using e l hl)
  unfold zq.many.fill_loop1
  generalize (out, s, Array.repeat 4#usize 0#usize, Array.repeat 136#usize 0#u8, Array.repeat 8#usize zq.Zq.ZERO, left) = q0 at h0 ⊢
  cases ey : fs.mapM (drawsQ · count.val) with
  | none =>
    rw [loop_div _ (fun q => ∃ k, After starts fs count.val out.val k q) ?_ q0 ⟨0, h0⟩]
    · show _ = _; simp
    · rintro q ⟨k, h⟩
      refine spec_mono (turn_spec hf hm ho h) fun r hr => ?_
      rw [if_neg fun c => by simp [mem ((full h).1 c)] at ey] at hr
      obtain ⟨q', rfl, g⟩ := hr
      exact ⟨q', rfl, k + 1, g⟩
  | some y =>
    obtain ⟨K, hK⟩ := all_enough (mapM_some ey)
    have run : ∀ t k (q : Turn), K ≤ k + t → After starts fs count.val out.val k q →
        loop (fun (out1, sponges1, done2, bytes1, eight1, left1) => zq.many.fill_loop1.body starts count out1 sponges1 done2 bytes1 eight1 left1) q ⦃ r =>
          ∃ k q, After starts fs count.val out.val k q ∧ q.2.2.2.2.2.val = 0 ∧ r.1 = q.1 ⦄ := by
      intro t
      induction t with
      | zero =>
        intro k q hk h
        have c := (full h).2 fun l hl => hK _ (by simp [hl]) _ (by omega)
        rw [loop_turn]
        refine spec_bind (turn_spec hf hm ho h) fun r hr => ?_
        rw [if_pos c] at hr
        subst hr
        exact (spec_ok _).2 ⟨k, q, h, c, rfl⟩
      | succ t ih =>
        intro k q hk h
        rw [loop_turn]
        refine spec_bind (turn_spec hf hm ho h) fun r hr => ?_
        split_ifs at hr with c
        · subst hr; exact (spec_ok _).2 ⟨k, q, h, c, rfl⟩
        · obtain ⟨q', rfl, g⟩ := hr
          exact ih _ q' (by omega) g
    refine Runs.some (spec_bind (run K 0 q0 (by omega) h0) ?_)
    rintro ⟨o, b, eight⟩ ⟨k, q, h, c, e⟩
    show spec (do let _ ← Array.Insts.ZeroizeZeroize.zeroize _ b; let _ ← Array.Insts.ZeroizeZeroize.zeroize _ eight; ok o) _
    dsimp only at e
    obtain ⟨_, e1⟩ := array_zeroize_returns (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) b
    obtain ⟨_, e2⟩ := array_zeroize_returns (zeroize.Zeroize.Blanket zq.Zq.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨Array.repeat 3#usize 0#u64, by
      simp [zeroize.Zeroize.Blanket.zeroize, zq.Zq.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default]; rfl⟩) eight
    rw [e1, e2]
    simp only [bind_tc_ok, spec_ok]
    have all := (full h).1 c
    rw [mem all] at ey
    obtain rfl := Option.some.inj ey
    have len : ∀ v ∈ fs.map fun f => (kept f (8 * k)).take count.val, v.length = count.val := by
      intro v hv
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hv
      obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hf
      have := all l hl
      rw [getElem!_pos fs l hl] at this
      simpa using this
    have lo := h.2.len
    subst e
    refine ⟨lo, ?_, len, List.ext_getElem (by simp [lo]) fun i h1 h2 => ?_⟩
    · refine flat_are (by simp) (lo ▸ ho) len fun l hl i hi => ?_
      have := h.2.held l hl i (by have := h.2.count l hl; have := all l hl; omega)
      simpa [hl, List.getElem!_eq_getElem?_getD, List.getElem?_take, hi] using this
    · have := h.2.rest (fs.length * count.val + i) (by omega)
      simp only [List.length_drop] at h1 h2
      rw [getElem!_pos q.1.val _ (by omega), getElem!_pos out.val _ (by omega)] at this
      simpa using this

end Refine.GlazeLasting.Many
