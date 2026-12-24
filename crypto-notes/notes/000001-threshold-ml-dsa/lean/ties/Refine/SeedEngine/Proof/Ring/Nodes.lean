import Refine.SeedEngine.Proof.Ring.Loans
/-! # Nodes and their weights -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Polys.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof _root_.SeedEngine
open Finset hiding fold
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch.Check (upto)
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}

theorem bit_ok {β : Type} (m i : Usize) (hi : i.val < 64) {k : U64 → Result β} {post : β → Prop}
    (h : ∀ b : U64, b.val = (m.val.testBit i.val).toNat → k b ⦃ post ⦄) :
    (do let a ← lift (UScalar.cast .U64 m); let c ← a >>> i; let b ← lift (c &&& 1#u64); k b) ⦃ post ⦄ := by
  refine spec_bind (Pₘ := fun a => a.val = m.val) ((spec_ok _).2 (usize_cast_u64 m)) fun a ea => ?_
  refine spec_bind (U64.ShiftRight_spec a i hi) fun c ec => ?_
  refine spec_bind (Pₘ := fun b => b.val = (m.val.testBit i.val).toNat) ((spec_ok _).2 ?_) h
  rw [UScalar.val_and, ec.1, ea, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
  exact Nat.and_one_is_mod _

theorem node_bits (L : Laws I φ) (m : Usize) :
    check.ring.node I m ⦃ r => ∀ i, rd φ r.val i = if i < 4 then ((m.val.testBit i).toNat : R) else 0 ⦄ := by
  unfold check.ring.node check.ring.node_loop
  refine spec_bind (zero_spec L) fun out ho => ?_
  refine index_loop _ (fun k (r : Poly W) => ∀ i, rd φ r.val i = if i < k then ((m.val.testBit i).toNat : R) else 0) _ _ _ _ (by simp)
    (by simpa using ho) ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < 4 := hi
    simp only [check.ring.node_loop.body, e, bind_tc_ok]
    refine bit_ok m i (by omega) fun b eb => spec_bind (L.of b) fun t et => spec_bind (array_put r i t (by simp; omega)) fun a ea => ?_
    refine (spec_ok _).2 ⟨_, rfl, fun j => ?_⟩
    have := len_array r
    rw [ea, rd_set, hr, et, eb]
    split_ifs with c1 c2 c3 c4 c5 <;> first | rfl | (simp at *; omega) | rw [c1.1]
  · intro it it' r e hr
    simp only [check.ring.node_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
theorem node_spec (L : Laws I φ) (m : Usize) (h : m.val < 16) :
    check.ring.node I m ⦃ r => ev φ x r = digits x m.val ∧ ∀ i, 4 ≤ i → rd φ r.val i = 0 ⦄ :=
  spec_mono (node_bits L m) fun r hr => ⟨by
    rw [ev, sm_cut (k := 4) (by simp) fun i hi _ => by rw [hr, if_neg (by omega)], digits_eq x (w := 4) h]
    exact sm_congr fun i hi => by rw [hr, if_pos hi], fun i hi => by rw [hr, if_neg (by omega)]⟩
theorem node_one (L : Laws I φ) : check.ring.node I 1#usize ⦃ r => ev φ x r = 1 ∧ ∀ i, 1 ≤ i → rd φ r.val i = 0 ⦄ :=
  spec_mono (spec_and (node_spec (x := x) L 1#usize (by simp)) (node_bits L 1#usize)) fun r hr => ⟨by simpa using hr.1.1, fun i hi => by
    rw [hr.2]
    have : Nat.testBit 1 i = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
    split <;> simp [this]⟩

theorem gap_spec (two : (2 : R) ^ 64 = 0) (m o k : Usize) (hk : k.val < 64) :
    check.ring.gap m o k ⦃ r => (r.val : R) = (m.val.testBit k.val).toNat - (o.val.testBit k.val).toNat ⦄ := by
  unfold check.ring.gap
  refine bit_ok m k hk fun a ea => bit_ok o k hk fun b eb => (spec_ok _).2 ?_
  rw [← ea, ← eb]
  exact (spec_ok (core.num.U64.wrapping_sub a b)).1 ((plain64.laws R two).sub a b)
theorem sm_shift {N t d : ℕ} {f : ℕ → R} (h : t + d ≤ N) (hf : ∀ j, d ≤ j → f j = 0) :
    sm x N (fun j => if t ≤ j then f (j - t) else 0) = x ^ t * sm x d f := by
  rw [← sm_window f h]
  refine sm_congr fun j _ => ?_
  by_cases c : t ≤ j
  · by_cases c' : j < t + d
    · rw [if_pos c, if_pos ⟨c, c'⟩]
    · rw [if_pos c, if_neg fun k => c' k.2, hf _ (by omega)]
  · rw [if_neg c, if_neg fun k => c k.1]

theorem times_gap_spec (L : Laws I φ) (two : (2 : R) ^ 64 = 0) (v : Poly W) (i m : Usize) (hi : i.val < 16) (hm : m.val < 16) {d : ℕ}
    (hd : d + 3 ≤ 256) (hv : ∀ j, d ≤ j → rd φ v.val j = 0) : check.ring.times_gap I v i m ⦃ r => (∀ j, d + 3 ≤ j → rd φ r.val j = 0) ∧
      ev φ x r = ev φ x v * (digits x i.val - digits x m.val) ⦄ := by
  unfold check.ring.times_gap check.ring.times_gap_loop
  let g (t : ℕ) : R := (i.val.testBit t).toNat - (m.val.testBit t).toNat
  refine spec_bind L.zero fun t ht => ?_
  refine spec_bind (index_loop _ (fun k (r : Array W 260#usize) => ∀ j, rd φ r.val j =
    ∑ t ∈ range k, (if t ≤ j then rd φ v.val (j - t) else 0) * g t) (fun r => ∀ j, rd φ r.val j =
    ∑ t ∈ range 4, (if t ≤ j then rd φ v.val (j - t) else 0) * g t) _ _ _ (by simp) (fun j => (rd_repeat ht j).trans (by simp)) ?_ ?_) ?_
  · intro k it it' r hk e hr
    have hk : k.val < 4 := hk
    have l := len_array r
    simp only [check.ring.times_gap_loop.body, e, bind_tc_ok]
    refine spec_bind (array_from r k (by simp; omega)) ?_
    rintro ⟨s, back⟩ ⟨es, eb⟩
    have ls : s.val.length = 260 - k.val := by rw [es]; simp
    refine spec_bind (gap_spec two i m k (by omega)) fun a ea => spec_bind (L.of a) fun c ec => ?_
    refine spec_bind (add_scaled_spec L s v c (by omega)) fun s1 h1 => (spec_ok _).2 ⟨_, rfl, fun j => ?_⟩
    have lt : (r.val.take k.val).length = k.val := by simp at l ⊢; omega
    rw [eb s1 (h1.1.trans ls), rd_append, lt, sum_range_succ, ← hr]
    split
    · next c => rw [rd_take, if_pos c, if_neg (by omega), zero_mul, add_zero]
    · next c => rw [h1.2, es, rd_drop, if_pos (by omega), ec, ea, show k.val + (j - k.val) = j by omega]
  · intro it it' r e hr
    simp only [check.ring.times_gap_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
  intro wide hw
  refine spec_bind (lend_array v) ?_
  rintro ⟨s, back⟩ ⟨es, eb⟩
  have lw := len_array wide
  refine spec_bind (array_head wide 256#usize (by simp)) fun s1 e1 => ?_
  have l1 : s1.val.length = 256 := by rw [e1]; simp
  refine spec_bind (copy_spec _ s s1 (by rw [es, l1]; exact len_array v)) fun s2 e2 => (spec_ok _).2 ?_
  have er : ∀ j, rd φ (back s2).val j = if j < 256 then ∑ t ∈ range 4, (if t ≤ j then rd φ v.val (j - t) else 0) * g t else 0 := fun j => by
    rw [eb s2 (e2 ▸ l1), e2, e1, rd_take, hw]; rfl
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [er]
    split
    · exact sum_eq_zero fun t ht => by
        have := mem_range.1 ht
        rw [if_pos (by omega), hv _ (by omega), zero_mul]
    · rfl
  · have e0 : ev φ x v = sm x d (rd φ v.val) := sm_cut (by simp; omega) fun j hj _ => hv j hj
    rw [ev_congr (f := fun j => ∑ t ∈ range 4, g t * if t ≤ j then rd φ v.val (j - t) else 0) fun j hj => by
      rw [er, if_pos (by simpa using hj)]; exact sum_congr rfl fun _ _ => mul_comm .., digits_eq x (w := 4) hi, digits_eq x (w := 4) hm, e0]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, sm_add, sm_mul]
    rw [sm_shift (t := 0) (by simp; omega) hv, sm_shift (t := 1) (by simp; omega) hv, sm_shift (t := 2) (by simp; omega) hv,
      sm_shift (t := 3) (by simp; omega) hv]
    simp only [g]; ring

/-- The product of the gaps between node i and the other nodes under b. -/
def gaps (x : R) (b i : ℕ) : R := ∏ k ∈ (range b).erase i, (digits x i - digits x k)
theorem gaps_succ (b i : ℕ) : gaps x (b + 1) i = gaps x b i * if b = i then 1 else digits x i - digits x b := by
  unfold gaps
  split
  · next h => subst h; rw [range_add_one, erase_insert_eq_erase, mul_one]
  · next h => rw [range_add_one, erase_insert_of_ne h, prod_insert (by simp), mul_comm]
theorem times_gaps_spec (L : Laws I φ) (two : (2 : R) ^ 64 = 0) (v : Poly W) (i b : Usize) (hi : i.val < 16) (hb : b.val ≤ 16)
    (hv : ∀ j, 1 ≤ j → rd φ v.val j = 0) : check.ring.times_gaps I v i b ⦃ r => ev φ x r = ev φ x v * gaps x b.val i.val ⦄ := by
  unfold check.ring.times_gaps check.ring.times_gaps_loop
  refine index_loop _ (fun k (r : Poly W) => (∀ j, 1 + 3 * k ≤ j → rd φ r.val j = 0) ∧ ev φ x r = ev φ x v * gaps x k i.val) _ _ _ _ (by simp)
    ⟨by simpa using hv, by simp [gaps]⟩ ?_ ?_
  · rintro m it it' r hm e ⟨h1, h2⟩
    simp only [check.ring.times_gaps_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    split
    · next c =>
      have c : m.val ≠ i.val := by scalar_tac
      refine spec_bind (times_gap_spec (x := x) L two r i m hi (by omega) (by omega) h1) fun r' h' => (spec_ok _).2 ⟨_, rfl, fun j hj => h'.1 j (by omega), ?_⟩
      rw [h'.2, h2, gaps_succ, if_neg c, mul_assoc]
    · next c =>
      have c : m.val = i.val := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, fun j hj => h1 j (by omega), by rw [h2, gaps_succ, if_pos c, mul_one]⟩
  · rintro it it' r e ⟨-, h⟩
    simp only [check.ring.times_gaps_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem forward_spec (w64' : Words64) (L : Laws I φ) (root : modulusK x = 0) (two : (2 : R) ^ 64 = 0) (b : Usize) (hb : b.val ≤ 15)
    {a a' : Poly W} (ha : ev φ x a = 1 ∧ ∀ i, 1 ≤ i → rd φ a.val i = 0) (ha' : ev φ x a' = 1) (below before : alloc.vec.Vec (Poly W))
    (e1 : below.val = List.replicate b.val a) (e2 : before.val = List.replicate (b.val + 1) a') :
    check.ring.denominators_loop0 I ⟨0#usize, b⟩ b below before ⦃ u v => u.val.length = b.val ∧ v.val.length = b.val + 1 ∧
      (∀ j < b.val, rd (ev φ x) u.val j = gaps x b.val j) ∧ ∀ j ≤ b.val, rd (ev φ x) v.val j = ∏ t ∈ range j, gaps x b.val t ⦄ := by
  unfold check.ring.denominators_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec (Poly W) × alloc.vec.Vec (Poly W)) => r.1.val.length = b.val ∧ r.2.val.length = b.val + 1 ∧
    (∀ j < k, rd (ev φ x) r.1.val j = gaps x b.val j) ∧ (∀ j, k ≤ j → j < b.val → At r.1.val j a) ∧
    ∀ j ≤ k, rd (ev φ x) r.2.val j = ∏ t ∈ range j, gaps x b.val t) _ _ _ _ (by simp)
    ⟨by simp [e1], by simp [e2], by simp, fun j _ hj => by simp [At, e1, hj], fun j hj => ?_⟩ ?_ ?_
  · obtain rfl : j = 0 := by simpa using hj
    rw [e2, rd_replicate', if_pos (by omega), ha', prod_range_zero]
  · rintro i it it' ⟨u, v⟩ hi e ⟨l1, l2, h1, h2, h3⟩
    dsimp only at l1 l2 h1 h2 h3
    simp only [check.ring.denominators_loop0.body, e, bind_tc_ok]
    refine spec_bind (vec_lend u i (by omega)) ?_
    rintro ⟨c, back⟩ ⟨ec, eb⟩
    obtain rfl := ec.eq (h2 _ le_rfl hi)
    refine spec_bind (times_gaps_spec (x := x) L two c i b (by omega) (by omega) ha.2) fun c1 e1 => ?_
    refine spec_bind (vec_at v i (by omega)) fun c2 e2 => spec_bind (vec_at _ i (by rw [eb]; simpa [l1] using hi)) fun c3 e3 => ?_
    rw [eb] at e3
    obtain rfl := e3.eq (at_set c1 (by omega))
    refine spec_bind (times_spec L root c2 c3) fun c4 e4 => spec_bind (add_ok w64' i 1#usize (by simp; omega)) fun i1 ei => ?_
    have ei : i1.val = i.val + 1 := by simpa using ei
    refine spec_bind (vec_lend v i1 (by omega)) ?_
    rintro ⟨_, back'⟩ ⟨-, eb'⟩
    rw [ha.1, one_mul] at e1
    refine (spec_ok _).2 ⟨_, rfl, by simp [eb, l1], by simp [eb', l2], fun j hj => ?_, fun j hj hj' => ?_, fun j hj => ?_⟩ <;> dsimp only
    · rw [eb, rd_set]
      split
      · next c => rw [c.1, e1]
      · next c => exact h1 j (by omega)
    · rw [eb]; exact (h2 j (by omega) hj').set_ne _ (by omega)
    · rw [eb', rd_set]
      split
      · next c => rw [c.1, ei, prod_range_succ, e4, e1, ← e2.rd (ev φ x), h3 _ le_rfl]
      · next c => exact h3 j (by omega)
  · rintro it it' ⟨u, v⟩ e ⟨l1, l2, h1, -, h3⟩
    simp only [check.ring.denominators_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l1, l2, h1, h3⟩

theorem backward_spec (L : Laws I φ) (root : modulusK x = 0) (b : Usize) {B : ℕ → R} (u v out : alloc.vec.Vec (Poly W)) (rest : Poly W)
    (l1 : u.val.length = b.val) (l2 : v.val.length = b.val + 1) (l3 : out.val.length = b.val) (h1 : ∀ j < b.val, rd (ev φ x) u.val j = B j)
    (h2 : ∀ j ≤ b.val, rd (ev φ x) v.val j = ∏ t ∈ range j, B t) (hr : ev φ x rest * ∏ t ∈ range b.val, B t = 1) :
    check.ring.denominators_loop1 I ⟨0#usize, b⟩ b u v rest out ⦃ r => r.val.length = b.val ∧ ∀ j < b.val, rd (ev φ x) r.val j * B j = 1 ⦄ := by
  unfold check.ring.denominators_loop1
  refine index_loop _ (fun k (r : Poly W × alloc.vec.Vec (Poly W)) => r.2.val.length = b.val ∧ ev φ x r.1 * ∏ t ∈ range (b.val - k), B t = 1 ∧
    ∀ j, b.val - k ≤ j → j < b.val → rd (ev φ x) r.2.val j * B j = 1) _ _ _ _ (by simp) ⟨l3, by simpa using hr, fun j h h' => by simp at h; omega⟩ ?_ ?_
  · rintro k it it' ⟨c, o⟩ hk e ⟨g1, g2, g3⟩
    dsimp only at g1 g2 g3
    simp only [check.ring.denominators_loop1.body, e, bind_tc_ok]
    refine spec_bind (sub_ok b 1#usize (by simp; omega)) fun i ei => spec_bind (sub_ok i k (by simp at ei; omega)) fun j ej => ?_
    have ej : b.val - k.val = j.val + 1 := by simp at ei; omega
    refine spec_bind (vec_at v j (by omega)) fun a ea => spec_bind (times_spec L root c a) fun a1 e1 => spec_bind (vec_lend o j (by omega)) ?_
    rintro ⟨_, back⟩ ⟨-, eb⟩
    refine spec_bind (vec_at u j (by omega)) fun a2 e2 => spec_bind (times_spec L root c a2) fun c1 e3 => ?_
    rw [ej, prod_range_succ] at g2
    refine (spec_ok _).2 ⟨_, rfl, by simp [eb, g1], ?_, fun t ht ht' => ?_⟩ <;> dsimp only
    · rw [e3, ← e2.rd (ev φ x), h1 _ (by omega), show b.val - (k.val + 1) = j.val by omega, ← g2]; ring
    · rw [eb, rd_set]
      split
      · next s => rw [s.1, e1, ← ea.rd (ev φ x), h2 _ (by omega), mul_assoc, g2]
      · next s => exact g3 t (by omega) ht'
  · rintro it it' ⟨c, o⟩ e ⟨g1, -, g3⟩
    simp only [check.ring.denominators_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, fun j hj => g3 j (by omega) hj⟩

theorem inverse_prod (s : Finset ℕ) (f : ℕ → R) : Ring.inverse (∏ k ∈ s, f k) = ∏ k ∈ s, Ring.inverse (f k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [prod_insert h, prod_insert h, Ring.mul_inverse_rev, ih, mul_comm]

theorem denominators_spec (w64' : Words64) {w : ℕ} {val : W → ℕ} (P : Plain I w val) (hw : w ≤ 64) (b n : Usize) (h1 : 1 ≤ n.val) (hn : n.val ≤ w)
    (hb : b.val ≤ 15) : check.ring.denominators I b n ⦃ r => Unders (num (Lam n.val) val) (genL n.val) b.val r.val ⦄ := by
  have L := P.onL hn
  have root := root_L n.val
  unfold check.ring.denominators
  refine spec_bind (node_one (x := genL n.val) L) fun a ha => spec_bind (copies_ok _ a (poly_clone L a) b) fun below e1 => ?_
  refine spec_bind (node_one (x := genL n.val) L) fun a' ha' => spec_bind (add_ok w64' b 1#usize (by simp; omega)) fun i ei => ?_
  refine spec_bind (copies_ok _ a' (poly_clone L a') i) fun before e2 => ?_
  refine spec_bind (forward_spec w64' L root (two_pow_L (hn.trans hw)) b hb ha ha'.1 below before e1 (by simpa [ei] using e2)) ?_
  rintro ⟨u, v⟩ ⟨l1, l2, g1, g2⟩
  refine spec_bind (vec_at v b (by omega)) fun c ec => ?_
  have ec : inL n.val val c = ∏ t ∈ range b.val, gaps (genL n.val) b.val t := (ec.rd _).symm.trans (g2 _ le_rfl)
  have unit : IsUnit (inL n.val val c) := by
    rw [ec]
    refine IsUnit.prod_iff.2 fun t ht => IsUnit.prod_iff.2 fun k hk => ?_
    have := mem_range.1 ht
    have := mem_range.1 (mem_of_mem_erase hk)
    exact nodes_L h1 t (by omega) k (by omega) (ne_of_mem_erase hk).symm
  refine spec_bind (inverse_spec P w64' c n h1 hn hw unit) fun rest er => spec_bind (zero_spec L) fun z hz => zeros_ok L b (fun out lo _ => ?_) z hz
  refine spec_mono (backward_spec L root b u v out rest l1 l2 lo g1 g2 (by rw [← ec]; exact (congrArg (· * _) er).trans (Ring.inverse_mul_cancel _ unit))) fun r hr => ?_
  refine ⟨hr.1, fun j hj => ?_⟩
  rw [← inverse_prod]
  exact (inverse_eq ((mul_comm ..).trans (hr.2 j hj))).symm

theorem lower_nodes (L : Laws I φ) (root : modulusK x = 0) (b : Usize) (h1 : 1 ≤ b.val) (hb : b.val ≤ 15) (a run : Poly W)
    (out : alloc.vec.Vec (Poly W)) (lo : out.val.length = b.val) (hr : ev φ x run = 1) :
    check.ring.basis_loop0 I ⟨1#usize, b⟩ a out run ⦃ r => r.val.length = b.val ∧
      ∀ i < b.val, rd (ev φ x) r.val i = rd (ev φ x) out.val i * ∏ t ∈ range i, (ev φ x a - digits x t) ⦄ := by
  unfold check.ring.basis_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec (Poly W) × Poly W) => 1 ≤ k ∧ r.1.val.length = b.val ∧
    ev φ x r.2 = ∏ t ∈ range (k - 1), (ev φ x a - digits x t) ∧ ∀ i, rd (ev φ x) r.1.val i = rd (ev φ x) out.val i *
      if i < k then ∏ t ∈ range i, (ev φ x a - digits x t) else 1) _ _ _ _ (by simpa using h1) ⟨by simp, lo, by simpa using hr, fun i => ?_⟩ ?_ ?_
  · split
    · next c => obtain rfl : i = 0 := by simpa using c
                simp
    · simp
  · rintro k it it' ⟨o, c⟩ hk e ⟨g0, g1, g2, g3⟩
    dsimp only at g1 g2 g3
    simp only [check.ring.basis_loop0.body, e, bind_tc_ok]
    refine spec_bind (sub_ok k 1#usize (by simpa using g0)) fun j ej => ?_
    have ej : k.val = j.val + 1 := by simp at ej; omega
    refine spec_bind (node_spec (x := x) L j (by omega)) fun c0 e0 => spec_bind (minus_ev (x := x) L a c0) fun c1 e1 => ?_
    refine spec_bind (times_spec L root c c1) fun c2 e2 => spec_bind (vec_at o k (by omega)) fun c3 e3 => ?_
    refine spec_bind (times_spec L root c3 c2) fun c4 e4 => spec_bind (vec_lend o k (by omega)) ?_
    rintro ⟨_, back⟩ ⟨-, eb⟩
    have e2 : ev φ x c2 = ∏ t ∈ range k.val, (ev φ x a - digits x t) := by rw [e2, g2, e1, e0.1, ej, prod_range_succ, Nat.add_sub_cancel]
    refine (spec_ok _).2 ⟨_, rfl, by omega, by simp [eb, g1], e2, fun i => ?_⟩
    dsimp only
    rw [eb, rd_set]
    split
    · next s => rw [s.1, e4, ← e3.rd (ev φ x), g3, if_neg (by omega), if_pos (by omega), mul_one, e2]
    · next s => rw [g3]; exact congrArg _ (if_congr (by omega) rfl rfl)
  · rintro it it' ⟨o, c⟩ e ⟨-, g1, -, g3⟩
    simp only [check.ring.basis_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, fun i hi => by rw [g3, if_pos hi]⟩
theorem upper_nodes (L : Laws I φ) (root : modulusK x = 0) (b : Usize) (h1 : 1 ≤ b.val) (hb : b.val ≤ 15) (a run : Poly W)
    (out : alloc.vec.Vec (Poly W)) (lo : out.val.length = b.val) (hr : ev φ x run = 1) :
    check.ring.basis_loop1 I ⟨1#usize, b⟩ a b out run ⦃ r => r.val.length = b.val ∧
      ∀ i < b.val, rd (ev φ x) r.val i = rd (ev φ x) out.val i * ∏ t ∈ Ico (i + 1) b.val, (ev φ x a - digits x t) ⦄ := by
  unfold check.ring.basis_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec (Poly W) × Poly W) => 1 ≤ k ∧ r.1.val.length = b.val ∧
    ev φ x r.2 = ∏ t ∈ Ico (b.val - k + 1) b.val, (ev φ x a - digits x t) ∧ ∀ i < b.val, rd (ev φ x) r.1.val i = rd (ev φ x) out.val i *
      if b.val - k ≤ i then ∏ t ∈ Ico (i + 1) b.val, (ev φ x a - digits x t) else 1) _ _ _ _ (by simpa using h1)
    ⟨by simp, lo, by rw [Ico_eq_empty (by simp; omega)]; simpa using hr, fun i hi => ?_⟩ ?_ ?_
  · split
    · next c => rw [Ico_eq_empty (by simp at c; omega)]; simp
    · simp
  · rintro k it it' ⟨o, c⟩ hk e ⟨g0, g1, g2, g3⟩
    dsimp only at g1 g2 g3
    simp only [check.ring.basis_loop1.body, e, bind_tc_ok]
    refine spec_bind (sub_ok b k hk.le) fun j ej => ?_
    refine spec_bind (node_spec (x := x) L j (by omega)) fun c0 e0 => spec_bind (minus_ev (x := x) L a c0) fun c1 e1 => ?_
    refine spec_bind (times_spec L root c c1) fun c2 e2 => ?_
    refine spec_bind (sub_ok b 1#usize h1) fun i1 ei1 => spec_bind (sub_ok i1 k (by simp at ei1; omega)) fun i2 ei2 => ?_
    have ei2 : i2.val + 1 = j.val := by simp at ei1; omega
    refine spec_bind (vec_at o i2 (by omega)) fun c3 e3 => spec_bind (times_spec L root c3 c2) fun c4 e4 => ?_
    refine spec_bind (sub_ok b 1#usize h1) fun i3 ei3 => spec_bind (sub_ok i3 k (by simp at ei3; omega)) fun i4 ei4 => ?_
    have ei4 : i4.val = i2.val := by simp at ei3; omega
    refine spec_bind (vec_lend o i4 (by omega)) ?_
    rintro ⟨_, back⟩ ⟨-, eb⟩
    have e2 : ev φ x c2 = ∏ t ∈ Ico j.val b.val, (ev φ x a - digits x t) := by
      rw [e2, g2, e1, e0.1, ← ej, prod_eq_prod_Ico_succ_bot (a := j.val) (by omega), mul_comm]
    refine (spec_ok _).2 ⟨_, rfl, by omega, by simp [eb, g1], by rwa [show b.val - (k.val + 1) + 1 = j.val by omega], fun i hi => ?_⟩
    dsimp only
    rw [eb, rd_set, ei4]
    split
    · next s => rw [s.1, e4, ← e3.rd (ev φ x), g3 _ (by omega), if_neg (by omega), if_pos (by omega), mul_one, e2, ei2]
    · next s => rw [g3 _ hi]; exact congrArg _ (if_congr (by omega) rfl rfl)
  · rintro it it' ⟨o, c⟩ e ⟨-, g1, -, g3⟩
    simp only [check.ring.basis_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, fun i hi => by rw [g3 i hi, if_pos (by omega)]⟩
theorem prod_erase_range (f : ℕ → R) {b i : ℕ} (h : i < b) : ∏ k ∈ (range b).erase i, f k = (∏ k ∈ range i, f k) * ∏ k ∈ Ico (i + 1) b, f k := by
  rw [← prod_union (disjoint_left.2 fun k h1 h2 => by have := mem_range.1 h1; have := mem_Ico.1 h2; omega)]
  exact prod_congr (by ext k; simp only [mem_erase, mem_range, mem_union, mem_Ico]; omega) fun _ _ => rfl

theorem basis_spec (L : Laws I φ) (root : modulusK x = 0) {b : ℕ} (hb : b ≤ 15) (under : Slice (Poly W)) (h : Unders φ x b under.val) (a : Poly W) :
    check.ring.basis I under a ⦃ r => r.val.length = b ∧ ∀ i < b, rd (ev φ x) r.val i = lag (digits x) b i (ev φ x a) ⦄ := by
  unfold check.ring.basis
  have lb : (Slice.len under).val = b := by simpa using h.1
  refine spec_bind (Batch.Proof.toVec_spec _ (poly_clone L) under) fun out eo => spec_bind (node_one (x := x) L) fun run hr => ?_
  rcases Nat.eq_zero_or_pos b with rfl | h1
  · unfold check.ring.basis_loop0 check.ring.basis_loop1
    refine spec_bind (span_loop stepsSize _ (fun _ r => r.1 = out) (fun r => r = out) _ _ _ rfl (fun i _ _ _ _ hi => by omega) ?_) fun o1 e1 => ?_
    · rintro it it' ⟨o, c⟩ e rfl
      simp only [check.ring.basis_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl⟩
    refine spec_bind (node_one (x := x) L) fun run2 _ => span_loop stepsSize _ (fun _ r => r.1 = out) _ _ _ _ e1 (fun i _ _ _ _ hi => by omega) ?_
    rintro it it' ⟨o, c⟩ e rfl
    simp only [check.ring.basis_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [eo, h.1], by simp⟩
  refine spec_bind (lower_nodes L root _ (by omega) (by omega) a run out (by rw [eo, lb, h.1]) hr.1) fun o1 g1 => ?_
  refine spec_bind (node_one (x := x) L) fun run2 hr2 => spec_mono (upper_nodes L root _ (by omega) (by omega) a run2 o1 g1.1 hr2.1) fun r g2 => ?_
  rw [lb] at g1 g2
  refine ⟨g2.1, fun i hi => ?_⟩
  rw [g2.2 i hi, g1.2 i hi, eo, h.2 i hi, lag, prod_mul_distrib, prod_erase_range (fun k => ev φ x a - digits x k) hi]
  ring
/-- The weights at any point sum to one. -/
theorem sum_lag {ν : ℕ → R} (h : Nodes ν) {b : ℕ} (h1 : 1 ≤ b) (hb : b ≤ 15) (z : R) : ∑ i ∈ range b, lag ν b i z = 1 := by
  have := SeedEngine.Proof.Check.interpolate (SeedEngine.Proof.Check.apart_range h hb) (g := 1) (by simp; omega) z
  simpa [SeedEngine.Proof.Check.lag_eq] using this

end Refine.SeedEngine.Polys.Ring
