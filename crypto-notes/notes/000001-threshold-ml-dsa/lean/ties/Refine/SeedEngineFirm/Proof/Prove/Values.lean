import Refine.SeedEngineFirm.Proof.Prove.Rows
/-! # The values of a level of an account -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Prove
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Field R T} {B : check.Big T}
open Slots (Levels Laws Weighs)
open Refine.SeedEngineFirm.Proof
/-- The cells over the diagonal in Q have their gain, and the others are as at the start. -/
def Cut (C : Field R T) (b : ℕ) (S : List R) (Q : ℕ → ℕ → Prop) (p : List T) : Prop := p.length = b * b ∧ (∀ a ∈ p, C.good a) ∧
  ∀ m < b, ∀ n < b, (p.map C.el).getD (m * b + n) 0 = if m < n ∧ Q m n then gain S b m n else S.getD (m * b + n) 0
theorem Cut.congr {b S Q Q' p} (g : Cut C b S Q p) (h : ∀ m < b, ∀ n < b, m < n → (Q' m n ↔ Q m n)) : Cut C b S Q' p :=
  ⟨g.1, g.2.1, fun m hm n hn => by rw [g.2.2 m hm n hn]; exact if_congr (and_congr_right fun k => (h m hm n hn k).symm) rfl rfl⟩

theorem _root_.Refine.SeedEngine.Batch.Check.Proof.Forms.congr' {b} {p c c' : ℕ → ℕ → R} (h : Forms b p c) (e : ∀ m n, c' m n = c m n) :
    Forms b p c' := (funext₂ e : c' = c) ▸ h
variable (W : Words64) (L : Levels C B) {c : check.prove.Pile T} {p : Parts R}
include W L
theorem cut_row {S} {b : Usize} (hb : b.val ≤ 8) (m a : Usize) (hm : m.val < b.val) (ha : a.val = m.val + 1) (v : alloc.vec.Vec T)
    (g : Cut C b.val S (fun m' _ => m' < m.val) v.val) :
    check.prove.Pile.values_loop0_loop0 B ⟨a, b⟩ b v m ⦃ r => Cut C b.val S (fun m' _ => m' < m.val + 1) r.val ⦄ := by
  have h := L.whole
  unfold check.prove.Pile.values_loop0_loop0
  refine index_loop _ (fun k r => m.val < k ∧ Cut C b.val S (fun m' n' => m' < m.val ∨ (m' = m.val ∧ n' < k)) r.val) _ _ _ _
    (by omega) ⟨by omega, g.congr fun _ _ _ _ _ => by omega⟩ ?_ ?_
  · rintro n it it' v hn e ⟨k, g⟩
    have a := are_self (el := C.el) g.2.1
    simp only [check.prove.Pile.values_loop0_loop0.body, e, bind_tc_ok]
    refine place_ok W hb hm hn.le fun i1 e1 => spec_bind (vec_at a i1 (by rw [e1, g.1]; exact cell_lt hm hn)) fun t ht => ?_
    refine place_ok W hb hm hm.le fun i2 e2 => spec_bind (vec_at a i2 (by rw [e2, g.1]; exact cell_lt hm hm)) fun t1 ht1 => ?_
    refine spec_bind (h.minus' ht ht1) fun t2 ht2 => ?_
    refine place_ok W hb hn hn.le fun i3 e3 => spec_bind (vec_at a i3 (by rw [e3, g.1]; exact cell_lt hn hn)) fun t3 ht3 => ?_
    refine spec_bind (h.minus' ht2 ht3) fun t4 ht4 => ?_
    refine place_ok W hb hm hn.le fun i5 e5 => write_ok v i5 (by rw [e5, g.1]; exact cell_lt hm hn) fun _ back hback => ?_
    rw [e1, e2, e3, g.2.2 _ hm _ hn, g.2.2 _ hm _ hm, g.2.2 _ hn _ hn, if_neg (by omega), if_neg (by omega), if_neg (by omega)] at ht4
    have a' := a.set ht4 i5.val
    refine (spec_ok _).2 ⟨_, rfl, by omega, by simp [hback, g.1], by rw [hback]; exact a'.1, fun m' hm' n' hn' => ?_⟩
    rw [hback, a'.2, getD_set, e5]
    split
    · next c =>
      obtain ⟨rfl, rfl⟩ := cell_inj hn hn' c.1
      rw [if_pos (by omega), gain, if_neg (by omega), if_pos k]
    · next c =>
      have : ¬ (m' = m.val ∧ n' = n.val) := by
        rintro ⟨rfl, rfl⟩; exact c ⟨rfl, by rw [List.length_map, g.1]; exact cell_lt hm hn⟩
      rw [g.2.2 m' hm' n' hn']
      split <;> split <;> first | rfl | omega
  · rintro it it' v e ⟨k, g⟩
    simp only [check.prove.Pile.values_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g.congr fun _ _ _ _ _ => by omega⟩
theorem cut_spec {b : Usize} (hb : b.val ≤ 8) (v : alloc.vec.Vec T) (hl : v.val.length = b.val * b.val) (hv : ∀ a ∈ v.val, C.good a) :
    check.prove.Pile.values_loop0 B ⟨0#usize, b⟩ b v ⦃ r => Cut C b.val (v.val.map C.el) (fun _ _ => True) r.val ⦄ := by
  unfold check.prove.Pile.values_loop0
  refine index_loop _ (fun k r => Cut C b.val (v.val.map C.el) (fun m' _ => m' < k) r.val) _ _ _ _ (by simp) ⟨hl, hv, by simp⟩ ?_ ?_
  · rintro m it it' u hm e g
    simp only [check.prove.Pile.values_loop0.body, e, bind_tc_ok]
    refine spec_bind (add_ok W m 1#usize (by simp; omega)) fun a ha => ?_
    exact spec_bind (cut_row W L hb m a hm (by simpa using ha) u g) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
  · rintro it it' u e g
    simp only [check.prove.Pile.values_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g.congr fun _ _ _ _ _ => by simp [*]⟩
theorem further_pile {P O} {b : Usize} (hb : b.val ≤ 8) {p : alloc.vec.Vec T} (hp : Are C.good C.el p.val P) (hl : p.val.length = b.val * b.val)
    (h1 : 1 ≤ b.val) (out : alloc.vec.Vec T) (ho : Are C.good C.el out.val O) (hlo : O.length ≤ 8) (inner : Array T 8#usize)
    (hi : ∀ x ∈ inner.val, C.good x) (stop : Usize) (hs : stop.val = 2 * b.val - 1) : check.prove.Pile.values_loop2 B ⟨b, stop⟩ b p inner out
      ⦃ _ r => Are C.good C.el r.val (O ++ (List.range' b.val (b.val - 1)).map fun m => formAt C.toChecks b.val P (C.nodes m)) ⦄ := by
  have h := L.whole
  unfold check.prove.Pile.values_loop2
  refine index_loop _ (fun k r => b.val ≤ k ∧ (∀ x ∈ r.1.val, C.good x) ∧
      Are C.good C.el r.2.val (O ++ (List.range' b.val (k - b.val)).map fun m => formAt C.toChecks b.val P (C.nodes m))) _ _ _ _
    (by omega) ⟨le_rfl, hi, by simpa using ho⟩ ?_ ?_
  · rintro m it it' ⟨inner, out⟩ hm e ⟨k, g1, g2⟩
    simp only [check.prove.Pile.values_loop2.body, e, bind_tc_ok]
    refine spec_bind (h.node m (by omega)) fun t ht => spec_bind (h.basis b t (by omega) ht.1) fun a ha => ?_
    have la : a.val.length = b.val := by simpa using ha.length
    refine spec_bind (Check.Proof.inner_spec W h hb hp hl ha la inner g1) fun r hr => ?_
    step as ⟨s, es⟩
    have hs' : Are C.good C.el s.val ((r.val.map C.el).take b.val) := by
      rw [es]; simpa using (are_self hr.1).take b.val
    have ls : s.val.length = b.val := by have := r.property; rw [hs'.length]; simp at this ⊢; omega
    refine spec_bind (h.dot' (a := a.deref) (by simpa using ha) hs' (by simp [la, ls])) fun u hu => ?_
    have := g2.length
    refine spec_bind (alloc.vec.Vec.push_spec out u (by have := umax W; simp at *; omega)) fun o eo =>
      (spec_ok _).2 ⟨_, rfl, by omega, hr.1, ?_⟩
    dsimp only
    rw [eo, show m.val + 1 - b.val = m.val - b.val + 1 by omega, List.range'_concat, List.map_append,
      show b.val + 1 * (m.val - b.val) = m.val by omega, ← List.append_assoc]
    refine g2.push ?_
    refine ⟨hu.1, hu.2.trans (?_ : _ = formAt C.toChecks b.val P (C.nodes m.val))⟩
    rw [dot_getD _ _ (n := b.val) (by simp), ht.2, formAt]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [getD_range_map, if_pos hi, getD_take, if_pos hi, hr.2 i hi, ht.2]
    exact congrArg _ (sum_congr rfl fun n hn => by rw [getD_range_map, if_pos (mem_range.1 hn)])
  · rintro it it' ⟨inner, out⟩ e ⟨_, _, g⟩
    simp only [check.prove.Pile.values_loop2.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [show stop.val - b.val = b.val - 1 by omega] at g
theorem pile_values (h : IsPile C c p) (b : Usize) (h2 : 2 ≤ b.val) (h8 : b.val ≤ 8) :
    check.prove.Pile.values B c b ⦃ d => C.Holds d (p.values C.toChecks b.val) ⦄ := by
  obtain ⟨xs, ys, hx, hy, -, l1, l2⟩ := h
  obtain ⟨z, hz, zero⟩ := L.whole.zero
  have bb : b.val * b.val ≤ 64 := by nlinarith
  have lx := Are.length hx; have ly := Are.length hy
  unfold check.prove.Pile.values
  simp only [hz, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
  refine spec_bind (mul_ok W b b (by omega)) fun i ei => spec_bind (fromElem_spec _ z (L.whole.clone z) i) fun sums es => ?_
  have asm : Are C.good C.el sums.val (List.replicate i.val 0) := es ▸ are_replicate zero _
  have ls : sums.val.length = b.val * b.val := by rw [es, List.length_replicate, ei]
  refine spec_bind (core.num.Usize.div_ceil_spec _ b (by omega)) fun far efar => ?_
  have efar : far.val = p.far b.val := by rw [efar, Parts.far, ← lx]; simp [upto]
  refine spec_bind (L.pairs c.x.deref c.y.deref _ b far (by simpa using hx.1) (by simpa using hy.1) (by simp; omega) (by omega) h8
    (by simp; omega) (by rw [efar, Parts.far, ← lx]; simp) ls asm.1) fun s2 g2 => ?_
  refine spec_bind (cut_spec W L h8 ⟨s2⟩ (g2.1.trans ls) g2.2.1) fun p2 hp2 => ?_
  have form : Forms b.val (fun m n => (p2.val.map C.el).getD (m * b.val + n) 0) (both C.toChecks p b.val) := by
    refine ((forms_tri b.val (cross p.xw p.yw (p.far b.val))).congr fun m hm n hn => ?_).congr' fun m n => by simp [both, cross, xs]
    have e1 := gain_paired g2 hm hn
    have e2 := g2.2.2 m hm n hn
    simp only [deref_val, hx.2, hy.2, efar, show sums.slice.val.map C.el = _ from asm.2, gain_zeros, getD_zeros, zero_add] at e1 e2
    rw [hp2.2.2 m hm n hn]
    split
    · exact e1
    · next k =>
      refine e2.trans ?_
      simp only [pairOf, tri, show ¬ m < n by simpa using k, if_false]
  refine spec_bind (mul_ok W _ b (by simp; omega)) fun i4 e4 => spec_bind (Usize.sub_spec (by simp at e4 ⊢; omega)) fun i5 _ => ?_
  refine spec_bind (diagonal_spec W L.whole h8 (are_self hp2.2.1) hp2.1 (by omega) _ rfl) fun o1 ho1 => ?_
  refine spec_bind (mul_ok W _ b (by simp; omega)) fun i6 e6 => spec_bind (Usize.sub_spec (by simp at e6 ⊢; omega)) fun i7 e7 => ?_
  refine spec_bind (further_pile W L h8 (are_self hp2.2.1) hp2.1 (by omega) o1 ho1 (by simp; omega) _
    (fun a ha => by rw [Array.repeat_val] at ha; exact List.eq_of_mem_replicate ha ▸ zero.1) i7 (by simp at e6 e7; omega)) ?_
  rintro ⟨inner, o2⟩ ho2
  refine spec_bind (L.whole.wipe_vec _) fun _ _ => spec_bind (L.whole.wipe_array _) fun _ _ => ?_
  rw [L.wrap]
  refine (spec_ok _).2 ⟨o2, rfl, ho2.1, ho2.2.trans ?_⟩
  rw [Parts.values, show 2 * b.val - 2 = b.val - 1 + (b.val - 1) by omega, ← List.range'_append_1, List.map_append,
    show 1 + (b.val - 1) = b.val by omega]
  congr 1 <;> refine List.map_congr_left fun m hm => ?_
  · have hm : m < b.val := by have := List.mem_range'_1.1 hm; omega
    rw [part_node L.whole.nodes.1 _ (by omega) hm, ← form.1 m hm]
  · rw [part_at, ← form.2, formAt]

end Refine.SeedEngineFirm.Prove
