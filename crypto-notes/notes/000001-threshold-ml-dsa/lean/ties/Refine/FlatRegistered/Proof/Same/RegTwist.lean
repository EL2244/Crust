-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.RegBases
/-! # The weight of the twist -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Rust Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Aggregate.Registered (Pub Mid base bits bitAt generator)
open Aggregate.Flat (cat eqR)
variable {n hx : ℕ} {p q b : ℕ → L} {t : registered.link.Tree} {P : Pub}

theorem twist_squares_spec (v : Slice e.E) (h : Pt IsL v.val n p) :
    registered.powers.square_each v ⦃ r => Pt IsL r.val n fun k => p k ^ 2 ⦄ := by
  unfold registered.powers.square_each registered.powers.square_each_loop
  have hl := h.1
  refine range_loop _ n (fun k x => Pt IsL x.val n fun j => if j < k then p j ^ 2 else p j) _ _ _ (by simpa) (by simp)
    (by simpa using h) ?_ ?_
  · intro i it it' x hi e hx
    simp only [registered.powers.square_each_loop.body, e, bind_tc_ok]
    have := hx.1
    step with slice_get hx i hi as ⟨u, hu⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    refine ⟨z, rfl, ?_⟩
    rw [hz, Slice.set_val_eq]
    refine (hx.set (k := i.val) (y := p i.val ^ 2) (by rw [IsL, hy, hu, if_neg (lt_irrefl _)])).congr fun j _ => ?_
    rw [Function.update_apply]
    split
    · simp [*]
    · simp only [show j < i.val + 1 ↔ j < i.val by omega]
  · intro it x e hx
    simp only [registered.powers.square_each_loop.body, e, bind_tc_ok]
    exact ⟨x, rfl, hx.congr fun j hj => if_pos hj⟩

/-- The parts of the point on the leaves. -/
structure TwistPartsIs (x : registered.powers.Points) (hx : ℕ) (p : ℕ → L) : Prop where
  entryBits : Pt IsL x.entry_bits.val 9 (cat 6 p (drop 10 p))
  entries : Pt IsL x.entries.val (hx + 4) (cat 4 (drop 6 p) (drop 14 p))
  recordBits : Pt IsL x.record_bits.val 10 p
  records : Pt IsL x.records.val hx (drop 14 p)
  last : toL x.last = p 10 * p 11 * p 12
theorem twist_parts_spec (ht : TreeIs t P) (point : Slice e.E) (h : Pt IsL point.val (P.e + 12) p) :
    registered.powers.Points.new t point ⦃ r => TwistPartsIs r (P.e - 4) p ⦄ := by
  have := sizes_of ht.2.2.2.2
  have big := usize_big
  unfold registered.powers.Points.new
  step with log_nodes_spec ht as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  refine WP.spec_bind (h.between 14#usize i1 (by simp; omega) (by omega)) fun node hnode => ?_
  rw [show i1.val - (14#usize).val = P.e - 4 by simp [hi1, hi]] at hnode
  refine WP.spec_bind (h.upto 6#usize (by simp)) fun s hs => ?_
  refine WP.spec_bind (h.between 10#usize 13#usize (by simp) (by simp; omega)) fun s1 hs1 => ?_
  have l0 := hnode.1
  have l1 : s.val.length = 6 := hs.1
  have l2 : s1.val.length = 3 := hs1.1
  step with joined_spec e.E.Insts.CoreMarkerCopy clone_eq s s1 (by simp only [Slice.length]; omega) as ⟨v, hv⟩
  refine WP.spec_bind (h.between 6#usize 10#usize (by simp) (by simp)) fun s2 hs2 => ?_
  have l3 : s2.val.length = 4 := hs2.1
  step with joined_spec e.E.Insts.CoreMarkerCopy clone_eq s2 node (by simp only [Slice.length]; omega) as ⟨v1, hv1⟩
  refine WP.spec_bind (h.upto 10#usize (by simp)) fun s3 hs3 => ?_
  refine WP.spec_bind (copy_slice _ clone_eq s3) fun v2 hv2 => ?_
  refine WP.spec_bind (copy_slice _ clone_eq node) fun v3 hv3 => ?_
  step with slice_get h 10#usize (by simp) as ⟨e1, h1⟩
  step with slice_get h 11#usize (by simp) as ⟨e2, h2⟩
  step as ⟨e3, h3⟩
  step with slice_get h 12#usize (by simp; omega) as ⟨e4, h4⟩
  step as ⟨e5, h5⟩
  exact ⟨hv ▸ hs.append hs1, hv1 ▸ Nat.add_comm _ _ ▸ hs2.append hnode, hv2 ▸ hs3, hv3 ▸ hnode, by rw [h5, h4, h3, h2, h1]⟩

theorem twist_term_spec (ht : TreeIs t P) {x} (hp : TwistPartsIs x (P.e - 4) p) (w₁ w₂ : alloc.vec.Vec e.E)
    (h1 : Pt IsL w₁.val (2 ^ 9) (eqv 9 (cat 6 p (drop 10 p)))) (h2 : Pt IsL w₂.val (2 ^ 10) (eqv 10 p)) (u v : Slice e.E) (a : Usize)
    (hu : Pt IsL u.val (P.e + 1) q) (hv : Pt IsL v.val 5 b) : registered.powers.twist_term t x (w₁, w₂) u v a ⦃ r =>
      toL r = Flat203.Reg.twistTerm (P.e - 4) p q b a.val ⦄ := by
  have := sizes_of ht.2.2.2.2
  have he : P.e - 4 + 4 = P.e := by omega
  unfold registered.powers.twist_term
  step with log_places_spec ht as ⟨e1, he1⟩
  step with log_nodes_spec ht as ⟨hx, hhx⟩
  step with eq_table_spec v hv (by omega) as ⟨bs, hbs⟩
  step with slice_get hu e1 (by omega) as ⟨e2, g2⟩
  step as ⟨e3, g3⟩
  step with at_power_spec _ _ a (pt_deref hbs) (pt_deref h1) (by norm_num) as ⟨e4, g4⟩
  step as ⟨e5, g5⟩
  refine WP.spec_bind (hu.upto e1 (by omega)) fun s3 hs3 => ?_
  rw [he1, ← he] at hs3
  step with eq_eval_spec _ s3 (pt_deref hp.entries) hs3 as ⟨e6, g6⟩
  step as ⟨en, gen⟩
  step with slice_get hu e1 (by omega) as ⟨e7, g7⟩
  refine WP.spec_bind (hu.between hx e1 (by omega) (by omega)) fun s4 hs4 => ?_
  rw [show e1.val - hx.val = 4 by omega, hhx] at hs4
  step with eq_at_spec s4 0#usize hs4 (by omega) as ⟨e8, g8⟩
  step as ⟨e9, g9⟩
  step as ⟨re, gre⟩
  step with at_power_spec _ _ a (pt_deref hbs) (pt_deref h2) (by norm_num) as ⟨e10, g10⟩
  step as ⟨e11, g11⟩
  refine WP.spec_bind (hu.upto hx (by omega)) fun s8 hs8 => ?_
  rw [hhx] at hs8
  step with eq_eval_spec _ s8 (pt_deref hp.records) hs8 as ⟨e12, g12⟩
  step as ⟨e13, g13⟩
  step as ⟨r, hr⟩
  rw [hr, g13, g12, g11, g10, gre, g9, g8, g7, gen, g6, g5, g4, g3, g2, hp.last, he1, Flat203.Reg.twistTerm, he]
  rfl

theorem twist_weight_spec [Fintype L] (ht : TreeIs t P) (o : Aggregate.Registered.Rows) (ho : o.hx = P.e - 4)
    (point place bs : Slice e.E) (lt : e.E) (h : Pt IsL point.val (P.e + 12) p) (hu : Pt IsL place.val (P.e + 1) q)
    (hv : Pt IsL bs.val 5 (drop (P.e + 1) q)) : registered.powers.twist_weight t point place bs lt ⦃ r => toL r =
      Inner.Trees.ext2 (o.hx + 5) 5 (fun x g => ∑ a ∈ range 23, toL lt ^ a * o.twist p a x g) q ⦄ := by
  have := sizes_of ht.2.2.2.2
  have c := power_count
  have he : o.hx + 5 = P.e + 1 := by omega
  unfold registered.powers.twist_weight registered.powers.twist_weight_loop
  step with twist_parts_spec ht point h as ⟨x, hx⟩
  step with eq_table_spec _ (pt_deref hx.entryBits) (by omega) as ⟨w₁, h1⟩
  step with eq_table_spec _ (pt_deref hx.recordBits) (by omega) as ⟨w₂, h2⟩
  refine WP.spec_bind (copy_slice _ clone_eq place) fun u0 hu0 => ?_
  refine WP.spec_bind (copy_slice _ clone_eq bs) fun v0 hv0 => ?_
  rw [Flat203.Reg.ext_batch]
  refine WP.spec_bind (range_loop _ 23 (fun k s => toL s.1 = toL lt ^ 2 ^ k ∧ Pt IsL s.2.1.val (P.e + 1) (fun j => q j ^ 2 ^ k) ∧
    Pt IsL s.2.2.1.val 5 (fun j => drop (P.e + 1) q j ^ 2 ^ k) ∧
    toL s.2.2.2 ^ 2 = (∑ a ∈ range k, toL lt ^ a * Inner.Trees.ext2 (o.hx + 5) 5 (o.twist p a) q) ^ 2 ^ k)
    (fun r => toL r ^ 2 = (∑ a ∈ range 23, toL lt ^ a * Inner.Trees.ext2 (o.hx + 5) 5 (o.twist p a) q) ^ 2 ^ 23) _ _ c (by simp)
    ⟨by simp, by simpa [hu0] using hu, by simpa [hv0] using hv, by simp [toL_ZERO]⟩ ?_ ?_) fun total htot => ?_
  · rintro a it it' ⟨l, u, v, tot⟩ ha e ⟨g1, g2, g3, g4⟩
    simp only [registered.powers.twist_weight_loop.body, e, bind_tc_ok]
    step as ⟨e2, f2⟩
    step as ⟨i, hi⟩
    step as ⟨e3, f3⟩
    step with twist_term_spec ht hx w₁ w₂ h1 h2 _ _ a (pt_deref g2) (pt_deref g3) as ⟨e4, f4⟩
    step as ⟨e5, f5⟩
    step as ⟨tot', f6⟩
    step as ⟨l', f7⟩
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    step with twist_squares_spec u.slice g2 as ⟨u', hu'⟩
    step with twist_squares_spec v.slice g3 as ⟨v', hv'⟩
    refine ⟨_, rfl, by rw [f7, g1, ← pow_mul, ← pow_succ], hu'.congr fun j _ => by rw [← pow_mul, ← pow_succ],
      hv'.congr fun j _ => by rw [← pow_mul, ← pow_succ], ?_⟩
    rw [sum_range_succ, ← Flat203.Reg.horner_step _ _ _ _ _ g4, f6, f5, f4, f3, f2, g1, hi, usize_cast_u64,
      Flat203.Reg.twist_pow, he, ho]
  · rintro it ⟨l, u, v, tot⟩ e ⟨-, -, -, g4⟩
    simp only [registered.powers.twist_weight_loop.body, e, bind_tc_ok]
    exact ⟨tot, rfl, g4⟩
  · step as ⟨i, hi⟩
    step with BITS_spec as ⟨i1, hi1⟩
    have h23 : 23 ≤ 64 * nw := by decide
    step as ⟨i2, hi2⟩
    step as ⟨r, hr⟩
    rw [hr, show i2.val = 64 * nw - 23 + 1 by omega, pow_succ', pow_mul, htot, ← pow_mul, ← pow_add,
      show 23 + (64 * nw - 23) = 64 * nw by omega, pow_card]

end Refine.FlatRegistered.Code
