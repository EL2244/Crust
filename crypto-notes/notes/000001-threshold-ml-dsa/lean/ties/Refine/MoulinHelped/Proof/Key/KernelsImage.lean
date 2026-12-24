import Refine.MoulinHelped.Core.Proof.Fips.Matrix
import Refine.MoulinHelped.Proof.Key.Kernels
import Refine.MoulinHelped.Proof.Key.Rho
import Refine.MoulinHelped.Proof.Key.TzMath
import Refine.MoulinHelped.Proof.Sign.Base
open Common Refine.Moulin Moulin MoulinHelped
/-! # The seed of A, and the image of the key over the integers -/
noncomputable section
namespace Refine.Helped.Key
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Pts
open Moulin.Engine (nth)

/-- One pass over the 32 bytes. -/
theorem pass_spec (y : Array U8 32#usize) (c : U128) (hc : c.val < 2 * Moulin.P) :
    keygen.rho_loop0_loop0 ⟨0#usize, 32#usize⟩ y c ⦃ r => nats r.val = rhoPass Moulin.P (nats y.val) c.val ⦄ := by
  have yl : y.val.length = 32 := y.property
  unfold keygen.rho_loop0_loop0
  refine span_loop _ (fun i (z : Array U8 32#usize × U128) => z.2.val < 2 * Moulin.P ∧ z.1.val.drop i = y.val.drop i ∧
      rhoPass Moulin.P (nats y.val) c.val = nats (z.1.val.take i) ++ rhoPass Moulin.P (nats (y.val.drop i)) z.2.val) _ _ _ _ (by simp) ⟨hc, rfl, by simp [nats]⟩
    (fun i it it' ⟨z, e⟩ _ hi n ⟨h1, h2, h3⟩ => ?_) fun it it' ⟨z, e⟩ n ⟨h1, h2, h3⟩ => ?_
  · dsimp only at h1 h2 h3
    have zl : z.val.length = 32 := z.property
    have hi : i.val < 32 := hi
    unfold keygen.rho_loop0_loop0.body
    simp only [n, bind_tc_ok, P_eq, Std.lift]
    step as ⟨b, hb⟩
    have eb : y.val[i.val] = b := by
      have := congrArg (·[0]?) h2
      simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem (zl ▸ hi), List.getElem?_eq_getElem (yl ▸ hi), Option.some.injEq] at this
      rw [hb, this]
    have b256 : b.val < 256 := by scalar_tac
    have e1 : (UScalar.cast .U128 b).val = b.val := by scalar_tac
    have e2 : (UScalar.cast .U128 16476570255361#u64).val = Moulin.P := rfl
    have cs := carry_step Moulin.P e.val b.val h1 b256
    have sf := sum_fits
    step as ⟨p, hp⟩
    rw [e1, e2] at hp
    step as ⟨s, hs⟩
    step as ⟨a, ha⟩
    step as ⟨t, ht⟩
    have et : t.val = (e.val + b.val * Moulin.P) / 256 := by rw [ht, hs, hp, Nat.shiftRight_eq_div_pow]
    refine ⟨_, rfl, et ▸ cs.2, ?_, ?_⟩
    · dsimp only
      rw [ha, Array.set_val_eq, List.drop_set_of_lt (by omega), ← List.drop_drop, h2, List.drop_drop]
    · dsimp only
      rw [h3, ha, Array.set_val_eq, List.drop_eq_getElem_cons (l := y.val) (by omega), eb, List.take_succ_eq_append_getElem (by simp; omega),
        List.getElem_set_self, List.take_set_of_le le_rfl, nats_append, List.append_assoc, et]
      congr 1
      simp only [nats, List.map_cons, rhoPass, List.map_nil, List.singleton_append, List.cons.injEq, and_true]
      rw [UScalar.cast_val_eq, hs, hp]; rfl
  · unfold keygen.rho_loop0_loop0.body
    simp only [n, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have zl : z.val.length = 32 := z.property
    rw [h3, show (32#usize : Usize).val = 32 from rfl, List.take_of_length_le zl.le, List.drop_of_length_le yl.le]; simp [nats, rhoPass]
/-- The seed of A from the opened values ω. -/
theorem rho_spec (v : Slice U64) {ω : Omega} {f : ℕ → Fp} (h : Fps v.val 12 f) (e : ∀ l : Fin 12, ω l = f l) :
    keygen.rho v ⦃ r => Rust.fixed 32 r.val = rhoOf ω ⦄ := by
  have dl : (rhoDigits ω).length = 10 := by simp [rhoDigits]
  unfold keygen.rho keygen.rho_loop0
  refine span_loop _ (fun i (z : Array U8 32#usize) => nats z.val = rhoLoop Moulin.P ((rhoDigits ω).drop (10 - i))) _ _ _ _ (by simp)
    (by rw [List.drop_of_length_le (by simp [dl])]; rfl) (fun i it it' z _ hi n J => ?_) fun it it' z n J => ?_
  · have hi : i.val < 10 := hi
    unfold keygen.rho_loop0.body
    simp only [n, bind_tc_ok]
    step as ⟨j, hj⟩
    refine spec_bind (fps_slice h j (by omega)) fun x hx => spec_bind (value_p x hx) fun u hu => ?_
    simp only [Std.lift, bind_tc_ok]
    have e1 : (UScalar.cast .U128 u).val = u.val := by scalar_tac
    have lt : u.val < Moulin.P := hu ▸ ZMod.val_lt _
    refine spec_bind (pass_spec z (UScalar.cast .U128 u) (e1.trans_lt (by omega))) fun r hr => (spec_ok _).2 ⟨r, rfl, ?_⟩
    rw [hr, J, e1, show 10 - (i.val + 1) = j.val by omega, List.drop_eq_getElem_cons (show j.val < (rhoDigits ω).length by omega), show j.val + 1 = 10 - i.val by omega, hu]
    simp only [rhoLoop, List.foldr_cons, rhoDigits, List.getElem_ofFn, e]; rfl
  · unfold keygen.rho_loop0.body
    simp only [n, bind_tc_ok]
    refine (spec_ok _).2 ⟨z, rfl, funext fun i => Fin.ext ?_⟩
    have zl : z.val.length = 32 := z.property
    rw [← rhoLoop_eq_rhoOf, show rhoLoop Moulin.P (rhoDigits ω) = nats z.val from J.symm, List.getD_eq_getElem _ _ (by simp [zl])]
    have := List.getElem_of_eq (ofFn_fixed 32 z.val zl) (i := i.val) (by simp)
    simp only [List.getElem_ofFn, bytes, List.getElem_map, Fin.eta] at this
    simp [this, nats]

variable {m : fips.Matrix} {rho : Fin 32 → Fin 256} {A : Mat}
/-- The slots mod P of an entry of A with centred coefficients. -/
theorem lifted_spec (hm : MatrixIs m rho A) (j c : Usize) (hj : j.val < 6) (hc : c.val < 5) :
    keygen.lifted m j c ⦃ r => Fps r.val 256 (slotN A j.val c.val) ⦄ := by
  have big := Rust.usize_big
  have nv := n256
  unfold keygen.lifted keygen.lifted_loop0 keygen.lifted_loop1
  refine spec_bind (span_loop _ (fun i (r : alloc.vec.Vec U32) => Sign.Tab r.val i (nth (Rust.Ntt.ntt (A ⟨j.val, hj⟩ ⟨c.val, hc⟩))))
    (fun r => Sign.Tab r.val 256 (nth (Rust.Ntt.ntt (A ⟨j.val, hj⟩ ⟨c.val, hc⟩)))) _ _ _ (by simp) (Sign.tab_nil _)
    (fun i it it' s _ hi e J => ?_) fun it it' s e J => ?_) fun en he => ?_
  · unfold keygen.lifted_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
    refine spec_bind (Fips.entry_spec hm i2 c (finProdFinEquiv (⟨j.val, hj⟩, ⟨i.val, by omega⟩)) ⟨c.val, hc⟩
      (by rw [h2, h1, nv, Nat.add_comm]; rfl) rfl) fun x hx => ?_
    have hp := finProdFinEquiv.symm_apply_apply ((⟨j.val, hj⟩ : Fin 6), (⟨i.val, by omega⟩ : Fin 256))
    simp only [finProdFinEquiv_symm_apply, Prod.mk.injEq] at hp
    rw [hp.1, hp.2] at hx
    have := J.1
    step as ⟨o, ho⟩
    exact ⟨o, rfl, ho ▸ J.push (by rw [hx, nth, dif_pos])⟩
  · unfold keygen.lifted_loop0.body
    simp only [e, bind_tc_ok]
    rw [nv] at J
    exact (spec_ok _).2 ⟨s, rfl, J⟩
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
  refine spec_bind (Fips.entries_out (w := en.slice) _ _ (Sign.below_tab.2 he)) fun s hs => ?_
  have hs := Sign.below_tab.1 hs
  refine spec_bind (span_loop _ (fun i (r : alloc.vec.Vec U64) => Fps r.val i (centredAt A ⟨j.val, hj⟩ ⟨c.val, hc⟩))
    (fun r => Fps r.val 256 (centredAt A ⟨j.val, hj⟩ ⟨c.val, hc⟩)) _ _ _ (by simp) (Fps.nil _)
    (fun i it it' v _ hi e J => ?_) fun it it' v e J => ?_) fun sl hl => ?_
  · unfold keygen.lifted_loop1.body
    simp only [e, bind_tc_ok]
    have hi : i.val < 256 := nv ▸ hi
    refine spec_bind (Sign.Tab.vec (v := ⟨s⟩) hs i hi) fun x hx => ?_
    rw [nth, dif_pos hi] at hx
    have lt : x.val < 8380417 := hx ▸ ZMod.val_lt _
    have eq : field.Q.val = 8380417 := by unfold field.Q; rfl
    have e1 : (UScalar.hcast .I64 x).val = x.val := by
      simpa only [Std.lift, spec_ok] using UScalar.hcast_inBounds_spec .I64 x (by scalar_tac)
    have e2 : (UScalar.hcast .I64 field.Q).val = 8380417 := q_i64 rfl
    have vm := ZMod.valMinAbs_def_pos (A ⟨j.val, hj⟩ ⟨c.val, hc⟩ ⟨i.val, hi⟩)
    rw [← hx] at vm
    have := J.1
    simp only [field.Fq.value, Std.lift, bind_tc_ok]
    step as ⟨h, hh⟩
    split
    · step as ⟨u, hu⟩
      refine spec_bind (from_p u rfl) fun y hy => ?_
      step as ⟨o, ho⟩
      refine ⟨o, rfl, ho ▸ J.push (fp1_congr hy ?_)⟩
      rw [centredAt, dif_pos hi, vm, if_neg (by simp only [q]; scalar_tac), hu, e1, e2]; rfl
    · step as ⟨u, hu⟩
      refine spec_bind (from_p u rfl) fun y hy => ?_
      step as ⟨o, ho⟩
      refine ⟨o, rfl, ho ▸ J.push (fp1_congr hy ?_)⟩
      rw [centredAt, dif_pos hi, vm, if_pos (by simp only [q]; scalar_tac), hu, e1]; simp
  · unfold keygen.lifted_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, nv ▸ J⟩
  refine spec_bind (forward_spec sl.slice _ hl) fun r hr => (spec_ok _).2 (Fps.congr hr fun k _ => ?_)
  rw [slotN, dif_pos ⟨hj, hc⟩, slotA]

/-- The sums on place x after the first n entries of A, taken row by row. -/
def partRow (A : Mat) (g : ℕ → Fp) (n x : ℕ) : Fp := ∑ c ∈ range 5, if 5 * (x / 256) + c < n then slotN A (x / 256) c (x % 256) * g (256 * c + x % 256) else 0
theorem partRow_succ (g : ℕ → Fp) (n x : ℕ) : partRow A g (n + 1) x = partRow A g n x +
    if x / 256 = n / 5 then slotN A (n / 5) (n % 5) (x % 256) * g (256 * (n % 5) + x % 256) else 0 := by
  have e : (if x / 256 = n / 5 then slotN A (n / 5) (n % 5) (x % 256) * g (256 * (n % 5) + x % 256) else 0) =
      ∑ c ∈ range 5, if 5 * (x / 256) + c = n then slotN A (x / 256) c (x % 256) * g (256 * c + x % 256) else 0 := by
    split_ifs with h
    · rw [sum_eq_single (n % 5) (fun b hb ne => if_neg (by have := mem_range.1 hb; omega)) (fun u => absurd (mem_range.2 (by omega)) u),
        if_pos (by omega), h]
    · exact (sum_eq_zero fun b hb => if_neg (by have := mem_range.1 hb; omega)).symm
  rw [e, partRow, partRow, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  split_ifs <;> first | omega | simp
/-- The points of A s1 + s2 plus a multiple of q. -/
theorem image_spec (hm : MatrixIs m rho A) (x : Slice U64) (o : OutputShares)
    (hx : HoldsP x.val 4352 fun k => if k < 2816 then o .key k else o .quotient (k - 2816)) :
    keygen.image m x ⦃ r => HoldsP (alloc.vec.Vec.val r) 1536 (publicVectorShares A o) ⦄ := by
  have big := Rust.usize_big
  have nv := n256; have cv := coords2816
  have p1 : params.PART_1.val = 5 := by unfold params.PART_1; rfl
  have hx := hx.fps
  generalize hf : (fun i => ((fun k => if k < 2816 then o .key k else o .quotient (k - 2816)) i).1) = f at hx
  have ne : x.val ≠ [] := fun e => by have := hx.1; rw [e] at this; simp at this
  unfold keygen.image
  simp only [secret_new, secret_deref_mut, bind_tc_ok, core.slice.Slice.is_empty]
  rw [if_neg (by simpa using ne)]
  refine spec_bind Fips.len_l_spec fun i hi => spec_bind (slice_to x i (by rw [hx.1]; omega)) fun s hs => spec_bind (fp_to_vec s) fun v hv =>
    spec_bind Fips.len_k_spec fun i1 h1 => spec_bind (alloc.vec.from_elem_spec _ _ i1 rfl) fun t ⟨ht, _⟩ => ?_
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
  have v1 : Fps v.slice.val 1280 f := by show Fps v.val 1280 f; rw [hv, hs, hi]; exact hx.take (by omega)
  refine spec_bind (forward_each_spec _ _ _ v1) fun s3 h3 => spec_bind Fips.len_k_spec fun i2 h2 => ?_
  step as ⟨i3, e3⟩; step as ⟨i4, e4⟩
  have e4' : i4.val = 30 := by rw [e4, e3, h2, nv, p1]
  generalize hg : Mapping.slots.apply 1280 f = g at h3
  unfold keygen.image_loop0
  refine spec_bind (span_loop _ (fun n (r : alloc.vec.Vec U64) => Fps r.val 1536 (partRow A g n)) (fun r => Fps r.val 1536 (zRow A g)) _ _ _ (by simp)
    (by rw [ht, h1]; exact (Fps.zeros _).congr fun x _ => by simp [partRow]) (fun n it it' r _ hn e J => ?_) fun it it' r e J => ?_) fun t1 g1 => ?_
  · unfold keygen.image_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨j, hj⟩; step as ⟨c, hc⟩
    rw [p1] at hj hc
    refine spec_bind (lifted_spec hm j c (by omega) (by omega)) fun en he => ?_
    unfold keygen.image_loop0_loop0
    refine spec_bind (span_loop _ (fun i (r : alloc.vec.Vec U64) => Fps r.val 1536 fun x =>
        if x / 256 = j.val ∧ x % 256 < i then partRow A g (n.val + 1) x else partRow A g n.val x)
      (fun r => Fps r.val 1536 (partRow A g (n.val + 1))) _ _ _ (by simp) (J.congr fun x _ => by simp)
      (fun i jt jt' r _ hi e K => ?_) fun jt jt' r e K => ?_) fun r K => (spec_ok _).2 ⟨r, rfl, K⟩
    · unfold keygen.image_loop0_loop0.body
      simp only [e, bind_tc_ok, secret_deref, secret_deref_mut, alloc.vec.Vec.index_mut_slice_index]
      have hi : i.val < 256 := nv ▸ hi
      step as ⟨a1, b1⟩; step as ⟨a2, b2⟩
      rw [nv] at b1
      refine spec_bind (fps_vec K a2 (by omega)) fun y hy => spec_bind (fps_vec he i hi) fun y1 hy1 => ?_
      step as ⟨a3, b3⟩; step as ⟨a4, b4⟩
      rw [nv] at b3
      refine spec_bind (fps_vec (v := ⟨s3⟩) h3 a4 (by omega)) fun y2 hy2 => spec_bind (mul_spec _ _ _ _ hy1 hy2) fun y3 hy3 =>
        spec_bind (add_spec _ _ _ _ hy hy3) fun y4 hy4 => ?_
      step as ⟨a5, b5⟩; step as ⟨a6, b6⟩
      rw [nv] at b5
      refine spec_bind (vec_put r a6 (by rw [K.1]; omega)) fun ⟨_, bk⟩ hb => (spec_ok _).2 ⟨_, rfl, ?_⟩
      dsimp only at hb ⊢
      rw [hb]
      have d1 : a6.val / 256 = j.val := by omega
      have d2 : a6.val % 256 = i.val := by omega
      refine K.put (fp1_congr hy4 ?_) fun z _ ne => if_congr ⟨fun u => ⟨u.1, by omega⟩, fun u => ⟨u.1, by omega⟩⟩ rfl rfl
      rw [show a2.val = a6.val by omega, if_neg (show ¬ (a6.val / 256 = j.val ∧ a6.val % 256 < i.val) by omega),
        if_pos (show a6.val / 256 = j.val ∧ a6.val % 256 < i.val + 1 by omega), partRow_succ, if_pos (by omega), d2, ← hj, ← hc, b4, b3]
    · unfold keygen.image_loop0_loop0.body
      simp only [e, bind_tc_ok]
      refine (spec_ok _).2 ⟨r, rfl, K.congr fun x _ => ?_⟩
      split_ifs with u
      · rfl
      · rw [partRow_succ, if_neg (by omega), add_zero]
  · unfold keygen.image_loop0.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨r, rfl, J.congr fun x hx => sum_congr rfl fun c hc => if_pos ?_⟩
    have := mem_range.1 hc; omega
  refine spec_bind (inverse_each_spec t1.slice _ _ g1) fun s5 h5 => spec_bind Fips.len_k_spec fun i5 e5 => ?_
  generalize hu : Mapping.coefficients.apply 1536 (zRow A g) = u at h5
  unfold keygen.image_loop1
  refine span_loop _ (fun i (r : alloc.vec.Vec U64) => Fps r.val 1536 fun x => if x < i then u x + f (1280 + x) + (q : Fp) * f (2816 + x) else u x)
    _ _ _ _ (by simp) (Fps.congr h5 fun x _ => by simp) (fun i it it' r _ hi e J => ?_) fun it it' r e J => ?_
  · unfold keygen.image_loop1.body
    simp only [e, bind_tc_ok, secret_deref, secret_deref_mut, alloc.vec.Vec.index_mut_slice_index, Std.lift]
    refine spec_bind (fps_vec J i (by omega)) fun y hy => spec_bind Fips.len_l_spec fun a1 b1 => ?_
    step as ⟨a2, b2⟩
    refine spec_bind (fps_slice hx a2 (by omega)) fun y1 hy1 => spec_bind (add_spec _ _ _ _ hy hy1) fun y2 hy2 =>
      spec_bind (from_p _ (q_i64 rfl)) fun y3 hy3 => ?_
    step as ⟨a4, b4⟩
    refine spec_bind (fps_slice hx a4 (by omega)) fun y4 hy4 => spec_bind (mul_spec _ _ _ _ hy3 hy4) fun y5 hy5 =>
      spec_bind (add_spec _ _ _ _ hy2 hy5) fun y6 hy6 => spec_bind (vec_put r i (by rw [J.1]; omega)) fun ⟨_, bk⟩ hb => (spec_ok _).2 ⟨_, rfl, ?_⟩
    dsimp only at hb ⊢
    rw [hb]
    refine J.put (fp1_congr hy6 ?_) fun z _ ne => if_congr ⟨fun u => by omega, fun u => by omega⟩ rfl rfl
    rw [if_neg (lt_irrefl _), if_pos (by omega), b2, b1, b4, cv]; rfl
  · unfold keygen.image_loop1.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨r, rfl, Fps.holds (J.congr fun c hc => ?_)⟩
    rw [if_pos (by omega), ← hu, ← hg]
    refine tz_value A o f (fun c => f (1280 + c)) (fun c => f (2816 + c)) (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_) ⟨c, hc⟩ <;> rw [← hf]
    · simp only [if_pos (show k < 2816 by omega)]
    · simp only [if_pos (show 1280 + k < 2816 by omega)]
    · simp only [if_neg (show ¬ 2816 + k < 2816 by omega), Nat.add_sub_cancel_left]
theorem image_nil (m : fips.Matrix) {x : Slice U64} (hx : x.val = []) : keygen.image m x ⦃ r => alloc.vec.Vec.val r = [] ⦄ := by
  unfold keygen.image
  simp only [secret_new, bind_tc_ok, core.slice.Slice.is_empty]
  rw [if_pos (by simp [hx])]
  exact (spec_ok _).2 rfl
end Refine.Helped.Key
