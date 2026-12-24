import Refine.GlazeLasting.Proof.Coin.Run
import Refine.GlazeLasting.Proof.Coin.Pure
import Glaze.Lasting.Proof.Lane
/-! # The formulas of a coin -/
noncomputable section
namespace Refine.GlazeLasting.Coin
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting
open Glaze (F)
open MoulinUnaided (Word)
open _root_.Glaze.Lasting (root)

theorem root_eq {x y : F} (h : y * y = x) (h' : 2 * y.val < Moulin.P) : root x = y := by
  have e : ∃ y : F, y ^ 2 = x ∧ 2 * y.val < Moulin.P := ⟨y, by rw [sq, h], h'⟩
  rw [root, dif_pos e]
  obtain ⟨a, b⟩ := e.choose_spec
  generalize e.choose = z at *
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (a.trans (by rw [sq, h] : x = y ^ 2)) with r | rfl
  · exact r
  · by_cases z : y = 0
    · simp [z]
    · have := y.val_lt; rw [ZMod.neg_val, if_neg z] at b; omega
theorem inv_root (x : F) : (Refine.Moulin.invRootOf x).getD 0 = (root x)⁻¹ := by
  unfold Refine.Moulin.invRootOf
  split
  · rename_i h
    have e : ∃ s : F, 2 * s.val < Moulin.P ∧ s * s = x := by
      have := Glaze.Lasting.root_sq Glaze.Lasting.seven_no_square h.2
      refine ⟨root x, ?_, by rw [← sq, this]⟩
      unfold root at *
      split
      · rename_i c; exact c.choose_spec.2
      · simp
    have := Classical.epsilon_spec e
    rw [root_eq this.2 this.1]; rfl
  · rename_i h
    by_cases z : x = 0
    · rw [z, root_eq (y := 0) (by simp) (by simp)]; simp
    · rw [root, dif_neg]
      · simp
      · rintro ⟨y, hy, -⟩; exact h ⟨z, y, by rw [← hy, sq]⟩
theorem inverses_spec {s : Slice U64} {n f} (h : Has s.val n f) : moulin_core.field.Fp.inverse_roots s ⦃ v => Has v.val n fun i => (root (f i))⁻¹ ⦄ := by
  refine spec_mono (Refine.Moulin.inverse_roots_spec s fun x hx => ?_) fun v hv => ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact (h.get hi).okp.1
  · have e : v.val.length = s.val.length := by simpa using congrArg List.length hv.1
    refine ⟨e.trans h.1, fun i hi => ?_⟩
    have := h.1
    rw [getElem!_pos _ i (by omega)]
    refine .ofp ⟨hv.2 _ (List.getElem_mem _), ?_⟩
    have r := congrArg (·[i]?) hv.1
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show i < v.val.length by omega), List.getElem?_eq_getElem (show i < s.val.length by omega),
      Option.map_some, Option.some.injEq] at r
    rw [r, (h.get (by omega)).okp.2, inv_root]

theorem basis_spec {A : Usize} {n} (hA : A.val ≤ 154) {v : alloc.vec.Vec U64} (hv : Has v.val ((A.val + n) * A.val) fun _ => 0) :
    program.formulas_loop0 ⟨0#usize, A⟩ A v ⦃ r => Grid r.val A.val (A.val + n) (join A.val (fun i => Pi.single i 1) 0) ⦄ := by
  unfold program.formulas_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec U64) => Grid x.val A.val (A.val + n) (join k (fun i => Pi.single i 1) 0)) _ _ _ _ (by simp)
    ((Grid.of hv).congr fun i _ j _ => by simp [join]) ?_ ?_
  · intro i it it' x hi e hx
    have := cell_lt (show i.val < A.val + n by omega) hi; have := hx.1; have := Nat.mul_le_mul (show i.val ≤ 154 by omega) hA
    simp only [program.formulas_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨p, hp⟩; step as ⟨u, hu⟩; step as ⟨y, back, _, hb⟩
    refine ⟨_, rfl, ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq]
    refine (Grid.of (hx.has.set u.val word_one)).congr fun k hk j hj => ?_
    have d : (k * A.val + j) / A.val = k ∧ (k * A.val + j) % A.val = j := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.zero_add]
      exact ⟨rfl, rfl⟩
    have d' : u.val / A.val = i.val ∧ u.val % A.val = i.val := by
      rw [hu, hp, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.zero_add]
      exact ⟨rfl, rfl⟩
    by_cases c : k * A.val + j = u.val
    · rw [c] at d
      rw [c, Function.update_self, show k = i.val by omega, show j = i.val by omega]; simp [join]
    · rw [Function.update_of_ne c, d.1, d.2]
      unfold join
      by_cases r : k = i.val
      · have : j ≠ k := fun z => c (by rw [hu, hp, z, r])
        simp [r, Pi.single_apply, r ▸ this]
      · split <;> split <;> first | rfl | omega
  · intro it it' x e hx
    simp only [program.formulas_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hx⟩

theorem formulas_spec [Ext] {l L r ρ} (h : LayoutIs l L) (far : U64) (hf : far.val < 2 ^ 63) (hr : RecordIs r L ρ) (k : Usize) (hk : k.val < L.coins) :
    program.formulas l far r k ⦃ v => Has v.val ((L.masks + 1) * L.atoms) fun x =>
      (L.formulas far.val (ρ.q L k.val) (ρ.t L k.val))[x / L.atoms]! (x % L.atoms) ⦄ := by
  unfold program.formulas
  have hL := h.fits
  have := hL.atoms_le; have := hL.masks_le; have := hL.sources_le; have := hL.coins_le'; have := hL.rounds_le
  have q := Has.of hr.1; have o := Has.of hr.2.1
  rw [hr.2.2.2.1] at q; rw [hr.2.2.2.2.1] at o
  have := q.1; have := o.1; have := cell_le L.sources hk; have := cell_le (L.masks + 1) hk
  have := Nat.mul_le_mul hL.coins_le' hL.sources_le.2; have := Nat.mul_le_mul hL.coins_le' (show L.masks + 1 ≤ 62 by omega)
  step with tape_new h far hf as ⟨t, ht⟩
  have e2 := ht.2.1; have e3 := ht.2.2.1; have e4 := rounds_len ht
  step with atoms_spec hL ht as ⟨A, hA⟩
  simp only [secret_new, secret_deref, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
  step as ⟨i, hi⟩; step as ⟨i1, h1⟩
  have := Nat.mul_le_mul (show i1.val ≤ 209 by omega) (show A.val ≤ 154 by omega)
  step as ⟨i2, h2⟩; step with zeros_spec as ⟨z, hz⟩
  step with basis_spec (A := A) (n := 55) (v := z) (by omega) (by rwa [h2, h1, hi] at hz) as ⟨c1, hc⟩
  step as ⟨i3, h3⟩; rw [e2] at h3
  step as ⟨sq, hsq, _⟩; step as ⟨i4, h4⟩; step as ⟨i5, h5⟩; rw [h4, e3] at h5
  step as ⟨op, hop, _⟩
  have q1 := q.drop i3.val; have o1 := o.drop i5.val
  rw [← hsq] at q1; rw [← hop] at o1
  have := q1.1; have := o1.1
  have : t.sources.val ≤ sq.length := by simp only [Slice.length]; omega
  step as ⟨s1, hs1, _⟩
  step with inverses_spec (s := s1) (hs1 ▸ q1.slice (a := 0) (by omega)) as ⟨inv, hinv⟩
  rw [hA] at hc
  step with start_spec (cells := c1.slice) (inv := inv.deref) (q := ρ.q L k.val) hL ht hA (by have := hinv.1; simp; omega)
    (fun j hj => by rw [deref_val]; exact Word.congr (hinv.2 j (by omega)) (by simp [Record.q, h3])) hc as ⟨s3, hs3⟩
  generalize ha : (fun i => Pi.single i (1 : F) : ℕ → ℕ → F) = a at *
  refine spec_bind (Pₘ := fun y => y.1.val = L.masks ∧ Grid y.2.1.val L.atoms L.masks (((List.range L.rounds).flatMap (L.opens far.val a (ρ.q L k.val) (ρ.t L k.val)))[·]!) ∧
    Grid y.2.2.val L.atoms (L.atoms + 55) (join L.atoms a (L.cells far.val a (ρ.q L k.val) (ρ.t L k.val) L.rounds))) ?_ ?_
  · unfold program.formulas_loop1
    refine index_loop _ (fun j (y : Usize × alloc.vec.Vec U64 × alloc.vec.Vec U64) => y.1.val = L.served j ∧
      Grid y.2.1.val L.atoms (L.served j) (((List.range j).flatMap (L.opens far.val a (ρ.q L k.val) (ρ.t L k.val)))[·]!) ∧
      Grid y.2.2.val L.atoms (L.atoms + 55) (join L.atoms a (L.cells far.val a (ρ.q L k.val) (ρ.t L k.val) j))) _ _ _ _ (by simp)
      ⟨by simp [Layout.served_zero], by simp [Layout.served_zero, Grid], hs3⟩ ?_ ?_
    · rintro j it it' ⟨u, out, c⟩ hj e ⟨hu, hout, hcells⟩
      have hj : j.val < L.rounds := by simpa [e4] using hj
      have len := L.opens_served far.val a (ρ.q L k.val) (ρ.t L k.val) hj.le
      have := Layout.served_le (L := L) (j.val + 1); have up := Layout.served_succ hj
      obtain ⟨lt, hR⟩ := round_at ht hj
      have := hR.length_eq.trans (L.length_round far.val hj)
      dsimp only at hu hout hcells
      simp only [program.formulas_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift, alloc.vec.Vec.deref_mut]
      step with open_spec (cells := c.deref) hL ht hA (by omega) hj.le hu (by rwa [deref_val])
        (by rw [len]; have := Nat.mul_le_mul (show L.served j.val ≤ 61 by omega) hL.atoms_le; omega) (len ▸ hout) as ⟨out1, h1⟩
      have : u.val ≤ op.length := by simp only [Slice.length]; omega
      step as ⟨s2, hs2, _⟩
      have o2 := o1.drop u.val
      rw [← hs2] at o2
      step with take_spec (cells := c.slice) (τ := ρ.t L k.val) hL ht hA hj hu (by have := o2.1; simp only [Slice.length]; omega)
        (fun x hx => Word.congr (o2.2 x (by omega)) (by simp [Record.t, h5, hu])) hcells as ⟨s4, hs4⟩
      step as ⟨v, hv⟩; subst hv; step as ⟨u', hu'⟩
      refine ⟨_, rfl, by simp_all, ?_, hs4⟩
      rw [len, Layout.each, if_pos hj, ← up] at h1
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      exact h1
    · rintro it it' ⟨u, out, c⟩ e hy
      simp only [program.formulas_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, ?_⟩
      simpa [e4, Layout.served_of_le] using hy
  rintro ⟨u, out, c⟩ ⟨hu, hout, hcells⟩
  have len := L.opens_served far.val a (ρ.q L k.val) (ρ.t L k.val) le_rfl
  rw [Layout.served_of_le le_rfl] at len
  dsimp only at hu hout hcells
  simp only [Std.uncurry_apply_pair]
  have e5 : t.rounds.len.val = L.rounds := by simpa using e4
  step with open_spec (cells := c.deref) (r := t.rounds.len) hL ht hA (by omega) e5.le (by rw [hu, e5, Layout.served_of_le le_rfl]) (by rwa [deref_val])
    (by rw [len]; have := Nat.mul_le_mul hL.masks_le hL.atoms_le; omega) (len ▸ hout) as ⟨out1, h1⟩
  refine spec_mono (alloc.slice.Slice.to_vec_spec _ _ fun _ _ => rfl) fun v hv => ?_
  have hv : v.val = (alloc.vec.Vec.deref out1).val := by rw [hv]; rfl
  rw [len, e5, Layout.each, if_neg (by omega)] at h1
  rw [hv, deref_val, Layout.formulas, List.range_succ, List.flatMap_append, List.flatMap_singleton, ha]
  exact h1.has

end Refine.GlazeLasting.Coin
