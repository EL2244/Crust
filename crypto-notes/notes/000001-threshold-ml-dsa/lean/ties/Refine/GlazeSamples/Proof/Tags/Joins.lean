import Refine.GlazeSamples.Proof.Tags.Sums
import Refine.MoulinCore.Proof.Field.Fp
/-! # Joined tags, keys and digits -/
noncomputable section
namespace Refine.GlazeSamples.Tags
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
open Glaze (F)
open GlazeLasting (ZQ IsZ IsSum)
open Refine.MoulinUnaided (Word)
set_option maxRecDepth 4000
set_option exponentiation.threshold 400

theorem All.holds {α β : Type} {R : α → β → Prop} {l : List α} {n : ℕ} {f : ℕ → β} (h : All l n fun i a => R a (f i)) : Holds R l n f := h
theorem quarter_spec {n} {f : ℕ → F} (N : Usize) (s : alloc.vec.Vec U64) (hN : N.val = n) (hn : n ≤ 2 ^ 20) (hs : Holds IsP s.val (20 * n) f) (i v : Usize) (hi : i.val < 5) (hv : v.val < n) :
    samples.join_k_loop0_loop0_loop0 ⟨0#usize, 4#usize⟩ N s i v 0#u128 ⦃ r => r.val < 2 ^ 100 ∧ (r.val : F) = ∑ j ∈ range 4, f ((4 * i.val + j) * n + v.val) * 2 ^ (11 * j) ⦄ := by
  have := room
  have ls : s.val.length = 20 * n := hs.1
  unfold samples.join_k_loop0_loop0_loop0
  refine index_loop _ (fun j (x : U128) => x.val ≤ j * 2 ^ 97 ∧ (x.val : F) = ∑ j ∈ range j, f ((4 * i.val + j) * n + v.val) * 2 ^ (11 * j)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j it it' x hj en ⟨x1, x2⟩
    have hj : j.val < 4 := by simpa using hj
    have lt : (4 * i.val + j.val) * n + v.val < 20 * n := cell_lt (by omega) hv
    unfold samples.join_k_loop0_loop0_loop0.body
    simp only [en, bind_tc_ok, step_eq]
    refine spec_bind (spec_ok _ |>.2 rfl : _ ⦃ r => r = s ⦄) fun s' e => ?_
    subst e
    refine spec_bind (Usize.mul_spec (by simp; omega)) fun a ha => spec_bind (Usize.add_spec (by simp at ha; omega)) fun b hb => ?_
    have hb : b.val = 4 * i.val + j.val := by rw [hb, ha]; rfl
    refine spec_bind (Usize.mul_spec (by rw [hb, hN]; omega)) fun c hc => spec_bind (Usize.add_spec (by rw [hc, hb, hN]; omega)) fun d hd => ?_
    rw [hc, hb, hN] at hd
    rw [alloc.vec.Vec.index_slice_index]
    refine spec_bind (alloc.vec.Vec.index_usize_spec s' d (by show _ < s'.val.length; omega)) fun y ey => ?_
    have hy : y.val = (f ((4 * i.val + j.val) * n + v.val)).val := by rw [← hd, ey]; exact hs.2 _ _
    refine spec_bind (Refine.Moulin.fp_value_spec y) fun y' e => ?_
    subst e
    have y64 : y'.val < 2 ^ 64 := by scalar_tac
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    have hp : p.val = y'.val := by scalar_tac
    have hq : q.val = j.val := by scalar_tac
    step as ⟨r, hr⟩
    have hr : r.val = 11 * j.val := by scalar_tac
    have pw : 2 ^ (11 * j.val) ≤ 2 ^ 33 := Nat.pow_le_pow_right (by omega) (by omega)
    have bd : y'.val * 2 ^ (11 * j.val) ≤ 2 ^ 97 := (Nat.mul_le_mul y64.le pw).trans (by norm_num)
    step as ⟨u, hu⟩
    have hu : u.val = y'.val * 2 ^ (11 * j.val) := by
      rw [hu, hp, hr, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp only [U128.size, U128.numBits, UScalarTy.numBits]; omega)
    step as ⟨z, hz⟩
    have hz : z.val = x.val + u.val := by
      rw [hz, core.num.U128.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalar.size, UScalarTy.numBits]; omega)
    refine ⟨_, rfl, by omega, ?_⟩
    rw [hz, hu, sum_range_succ, Nat.cast_add, x2, Nat.cast_mul, hy, ZMod.natCast_zmod_val]; push_cast; rfl
  · intro it it' x en ⟨x1, x2⟩
    unfold samples.join_k_loop0_loop0_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simp at x1; omega, x2⟩
theorem join_k_spec {t n} {f : ℕ → F} (hn : n ≤ 2 ^ 20) (ht : IsTable IsP t n f) : samples.join_k t ⦃ r => Holds IsK r.val n fun v => joinK fun c => f (c * n + v) ⦄ := by
  unfold samples.join_k
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z ⟨hz, _⟩ => ?_
  simp only [sec_new, bind_tc_ok, columns_eq]
  refine spec_bind (Usize.div_spec 20#usize (y := 4#usize) (by simp)) fun e he => ?_
  have he : e.val = 5 := by rw [he]; rfl
  unfold samples.join_k_loop0
  refine index_loop _ (fun j (o : alloc.vec.Vec field.K) => All o.val n fun v x => ∀ i : Fin 5, i.val < j → Word x.val[i.val]! (joinK (fun c => f (c * n + v)) i)) _ _ _ _ (by simp)
    (by rw [hz, ht.1]; exact all_replicate (by simp)) ?_ ?_
  · intro i it it' o hi en ho
    rw [he] at hi
    unfold samples.join_k_loop0.body
    simp only [en, bind_tc_ok]
    refine spec_bind (?_ : _ ⦃ (o : alloc.vec.Vec field.K) => All o.val n fun v x => ∀ c : Fin 5, c.val < i.val + 1 → Word x.val[c.val]! (joinK (fun c => f (c * n + v)) c) ⦄)
      fun o' h => (spec_ok _).2 ⟨_, rfl, h⟩
    unfold samples.join_k_loop0_loop0
    refine index_loop _ (fun j (o : alloc.vec.Vec field.K) => All o.val n fun v x => ∀ c : Fin 5, c.val < i.val ∨ (c.val = i.val ∧ v < j) → Word x.val[c.val]! (joinK (fun c => f (c * n + v)) c))
      _ _ _ _ (by simp) (ho.mono fun v _ y hy c h => hy c (by simpa using h)) ?_ ?_
    · intro v it it' o hv en ho
      rw [ht.1] at hv
      have lo := ho.1
      unfold samples.join_k_loop0_loop0.body
      simp only [en, bind_tc_ok]
      refine spec_bind (quarter_spec t.count t.data ht.1 hn ht.2 i v hi hv) fun s ⟨s1, s2⟩ => spec_bind (Refine.Moulin.fp_reduce_wide_spec s s1) fun y ⟨y1, y2⟩ => ?_
      simp only [sec_mut, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index]
      refine spec_bind (alloc.vec.Vec.index_mut_usize_spec o v (by show _ < o.val.length; omega)) fun ⟨x, back⟩ ⟨ex, eb⟩ => ?_
      have eb : back = o.set v := eb
      have ex : x = o.val[v.val] := ex
      have hx := ho.2 v.val (by omega)
      rw [← ex] at hx
      refine spec_bind (Array.update_spec x i y (by simpa using hi)) fun a ea => (spec_ok _).2 ⟨_, rfl, ?_⟩
      simp only [eb, alloc.vec.Vec.set_val_eq]
      refine ho.set (fun c hc => ?_) fun u _ ne y hy c hc => hy c (by omega)
      have lx : x.val.length = 5 := x.property
      rw [ea, Array.set_val_eq]
      by_cases q : c.val = i.val
      · rw [q, getElem!_pos _ _ (by simp; omega), List.getElem_set_self]
        show y.val = _
        rw [joinK]; simp only [q]; rw [← s2, ← y2]; exact (ZMod.val_cast_of_lt y1).symm
      · have := hx c (by omega)
        rw [getElem!_pos _ _ (by omega)] at this
        rwa [getElem!_pos _ _ (by simp), List.getElem_set_ne (by omega)]
    · intro it it' o en ho
      unfold samples.join_k_loop0_loop0.body
      simp only [en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, ho.mono fun v hv y hy c hc => hy c (by rw [ht.1]; omega)⟩
  · intro it it' o en ho
    unfold samples.join_k_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, All.holds (ho.mono fun v _ y hy c => hy c (by rw [he]; exact c.2))⟩

variable [A : GlazeLasting.Arith.Laws]
theorem factors_spec : samples.factors ⦃ r => All r.val 20 fun c x => IsZ x (2 ^ (11 * c)) ⦄ := by
  unfold samples.factors samples.factors_loop
  rw [columns_eq]
  refine index_loop _ (fun j (o : Std.Array glaze_lasting.zq.Zq 20#usize) => 1 ≤ j ∧ All o.val 20 fun c x => c < j → IsZ x (2 ^ (11 * c))) _ _ _ _ (by simp)
    ⟨by simp, by rw [Array.repeat_val]; exact all_replicate fun i _ h => by rw [show i = 0 by simpa using h]; simpa using A.one⟩ ?_ ?_
  · intro c it it' o hc en ⟨c1, ho⟩
    have hc : c.val < 20 := by simpa using hc
    have lo := ho.1
    unfold samples.factors_loop.body
    simp only [en, bind_tc_ok, step_eq]
    step as ⟨i, hi⟩
    refine spec_bind (Array.index_usize_spec o i (by show _ < o.val.length; omega)) fun z ez => ?_
    have hz : IsZ z (2 ^ (11 * i.val)) := by rw [ez]; exact ho.2 _ _ (by omega)
    step as ⟨p, hp⟩
    have hp : p.val = 2 ^ 11 := by rw [hp]; simp [U64.size, U64.numBits]
    refine spec_bind (A.from_u64 p) fun y hy => spec_bind (A.mul hz hy) fun u hu => ?_
    refine spec_bind (Array.update_spec o c u (by simpa using hc)) fun a ea => (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
    rw [ea, Array.set_val_eq]
    refine ho.set (fun _ => ?_) fun j _ ne y hy lt => hy (by omega)
    convert hu using 1
    rw [hp, show 11 * c.val = 11 * i.val + 11 by omega, pow_add]; push_cast; rfl
  · intro it it' o en ⟨_, ho⟩
    unfold samples.factors_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho.mono fun c hc y hy => hy hc⟩
theorem digit_q_spec {d} (g : Slice I32) (hg : Smalls g.val d (2 ^ 31)) : samples.digit_q g ⦃ r => IsZ r (joinQ fun c => d c) ⦄ := by
  have lg : g.val.length = 20 := hg.1.1
  unfold samples.digit_q
  refine spec_bind factors_spec fun a ha => ?_
  have la := ha.1
  refine spec_bind (?_ : _ ⦃ s => IsSum 20 s (joinQ fun c => d c) ⦄) fun s hs => A.reduce hs (by norm_num)
  unfold samples.digit_q_loop
  rw [columns_eq]
  refine index_loop _ (fun j s => IsSum j s (∑ c ∈ range j, (d c : ZQ) * 2 ^ (11 * c))) _ _ _ _ (by simp) (by simpa using A.sum_zero) ?_ ?_
  · intro c it it' s hc en hs
    have hc : c.val < 20 := by simpa using hc
    unfold samples.digit_q_loop.body
    simp only [en, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec g c (by show _ < g.val.length; omega)) fun y ey => ?_
    have hy : y.val = d c.val := by rw [ey]; exact hg.1.2 _ _
    have cy : (IScalar.cast .I64 y).val = d c.val := by rw [← hy]; scalar_tac
    simp only [lift, bind_tc_ok]
    refine spec_bind (A.from_i64 _) fun z hz => spec_bind (Array.index_usize_spec a c (by show _ < a.val.length; omega)) fun u eu => ?_
    rw [cy] at hz
    refine spec_bind (A.add_product hs hz (show IsZ u (2 ^ (11 * c.val)) by rw [eu]; exact ha.2 _ _) (by omega)) fun s' h => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [sum_range_succ]
  · intro it it' s en hs
    unfold samples.digit_q_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem join_q_spec {t n f} (hn : n ≤ 2 ^ 20) (ht : IsTable IsZ t n f) : samples.join_q t ⦃ r => Holds IsZ r.val n fun v => joinQ fun c => f (c * n + v) ⦄ := by
  have := room
  have tc := ht.1
  have td : t.data.val.length = 20 * n := ht.2.1
  unfold samples.join_q
  refine spec_bind factors_spec fun a ha => ?_
  have la := ha.1
  simp only [sec_new, bind_tc_ok]
  unfold samples.join_q_loop0
  refine index_loop _ (fun j (o : alloc.vec.Vec glaze_lasting.zq.Zq) => All o.val j fun v x => IsZ x (joinQ fun c => f (c * n + v))) _ _ _ _ (by simp)
    ⟨by simp [alloc.vec.Vec.with_capacity], fun i hi => by simp [alloc.vec.Vec.with_capacity] at hi⟩ ?_ ?_
  · intro v it it' o hv en ho
    rw [tc] at hv
    have lo := ho.1
    unfold samples.join_q_loop0.body
    simp only [en, bind_tc_ok]
    refine spec_bind (?_ : _ ⦃ s => IsSum 20 s (joinQ fun c => f (c * n + v.val)) ⦄) fun s hs => spec_bind (A.reduce hs (by norm_num)) fun z hz =>
      spec_bind (sec_push _ o z (by omega)) fun o' e => (spec_ok _).2 ⟨_, rfl, by rw [e]; exact ho.push hz⟩
    unfold samples.join_q_loop0_loop0
    rw [columns_eq]
    refine index_loop _ (fun j s => IsSum j s (∑ c ∈ range j, f (c * n + v.val) * 2 ^ (11 * c))) _ _ _ _ (by simp) (by simpa using A.sum_zero) ?_ ?_
    · intro c it it' s hc en hs
      have hc : c.val < 20 := by simpa using hc
      have lt : c.val * n + v.val < 20 * n := cell_lt hc hv
      unfold samples.join_q_loop0_loop0.body
      simp only [en, bind_tc_ok]
      refine spec_bind (spec_ok _ |>.2 rfl : _ ⦃ r => r = t.data ⦄) fun s' e => ?_
      subst e
      refine spec_bind (Usize.mul_spec (by rw [tc]; omega)) fun i hi => spec_bind (Usize.add_spec (by rw [hi, tc]; omega)) fun j hj => ?_
      rw [hi, tc] at hj
      rw [alloc.vec.Vec.index_slice_index]
      refine spec_bind (alloc.vec.Vec.index_usize_spec t.data j (by show _ < t.data.val.length; omega)) fun y ey => ?_
      have hy : IsZ y (f (c.val * n + v.val)) := by rw [← hj, ey]; exact ht.2.2 _ _
      refine spec_bind (Array.index_usize_spec a c (by show _ < a.val.length; omega)) fun u eu => ?_
      refine spec_bind (A.add_product hs hy (show IsZ u (2 ^ (11 * c.val)) by rw [eu]; exact ha.2 _ _) (by omega)) fun s' h => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rwa [sum_range_succ]
    · intro it it' s en hs
      unfold samples.join_q_loop0_loop0.body
      simp only [en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hs⟩
  · intro it it' o en ho
    unfold samples.join_q_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, All.holds (by rwa [tc] at ho)⟩
theorem joins : Joins := ⟨join_q_spec, join_k_spec, digit_q_spec⟩

end Refine.GlazeSamples.Tags
