import Refine.GlazeLevers.Proof.Coin.Run
import Refine.GlazeLevers.Proof.Coin.Pure
/-! # The formulas of a coin -/
noncomputable section
namespace Refine.GlazeLevers.Coin
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers
open Glaze (F Words64)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open GlazeLasting (TermsAre Terms Alike need)
open GlazeLasting.Coin hiding Word.congr
open _root_.Glaze.Lasting (root)

theorem within_le {per n k : ℕ} (h : 1 ≤ per) : k % per * n + n ≤ per * n := cell_le n (Nat.mod_lt k h)
theorem squares_of_spec (w : Words64) {l L r ρ} (h : LayoutIs l L) (hr : RecordIs r L ρ) (k : Usize) :
    r.squares_of l k ⦃ s => ∃ n, L.sources ≤ n ∧ Has s.val n (ρ.q L k.val) ⦄ := by
  have q := Has.of hr.1; have p := h.fits.1.1; have e := h.fields.1
  rw [hr.2.2.1] at q
  have := q.1; have := within_le (n := L.sources) (k := k.val) p; have := r.squares.property
  unfold program.Record.squares_of
  step as ⟨i, hi⟩; step with Lay.sources_spec w h as ⟨i1, h1⟩
  rw [e] at hi
  have : i.val * i1.val = k.val % L.per * L.sources := by rw [hi, h1]
  step as ⟨i2, h2⟩; step as ⟨s, hs, _⟩
  exact ⟨_, by omega, hs ▸ (q.drop i2.val).congr fun j _ => by rw [Record.q, h2, this]⟩
theorem opened_of_spec (_ : Words64) {l L r ρ} (h : LayoutIs l L) (hr : RecordIs r L ρ) (k : Usize) :
    r.opened_of l k ⦃ s => ∃ n, L.masks + 1 ≤ n ∧ Has s.val n (ρ.t L k.val) ⦄ := by
  have q := Has.of hr.2.1; have p := h.fits.1.1; have e := h.fields.1; have := h.good.masks_le
  rw [hr.2.2.2] at q
  have := q.1; have := within_le (n := L.masks + 1) (k := k.val) p; have := r.opened.property
  unfold program.Record.opened_of
  step as ⟨i, hi⟩; step with Lay.masks_spec h as ⟨i1, h1⟩; step as ⟨i3, h3⟩
  rw [e] at hi
  have : i.val * i3.val = k.val % L.per * (L.masks + 1) := by rw [hi, h3, h1]
  step as ⟨i2, h2⟩; step as ⟨s, hs, _⟩
  exact ⟨_, by omega, hs ▸ (q.drop i2.val).congr fun j _ => by rw [Record.t, h2, this]⟩
theorem basis_spec {A : Usize} {n} (hA : A.val ≤ 185) {v : alloc.vec.Vec U64} (hv : Has v.val ((A.val + n) * A.val) fun _ => 0) :
    program.formulas_loop0 ⟨0#usize, A⟩ A v ⦃ r => Grid r.val A.val (A.val + n) (join A.val (fun i => Pi.single i 1) 0) ⦄ := by
  unfold program.formulas_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec U64) => Grid x.val A.val (A.val + n) (join k (fun i => Pi.single i 1) 0)) _ _ _ _ (by simp)
    ((Grid.of hv).congr fun i _ j _ => by simp [join]) ?_ ?_
  · intro i it it' x hi e hx
    have := cell_lt (show i.val < A.val + n by omega) hi; have := hx.1; have := Nat.mul_le_mul (show i.val ≤ 185 by omega) hA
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

theorem formulas_spec [Ext] (w : Words64) {l L r ρ} (h : LayoutIs l L) (far : U64) (hf : far.val < 2 ^ 63) (hr : RecordIs r L ρ) (k : Usize) :
    program.formulas l far r k ⦃ v => Has v.val ((L.masks + 1) * L.atoms) fun x =>
      (L.formulas far.val (ρ.q L k.val) (ρ.t L k.val))[x / L.atoms]! (x % L.atoms) ⦄ := by
  unfold program.formulas
  have hL := h.good
  have := hL.atoms_le; have := hL.masks_le; have := hL.sources_le; have := hL.rounds_le
  step with tape_new w h far hf as ⟨t, ht⟩
  have e2 := ht.2.1; have e3 := ht.2.2.1; have e4 := rounds_len hL ht
  step with atoms_spec hL ht as ⟨A, hA⟩
  simp only [secret_new, secret_deref, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
  step as ⟨i, hi⟩; step as ⟨i1, h1⟩
  have := Nat.mul_le_mul (show i1.val ≤ 240 by omega) (show A.val ≤ 185 by omega)
  step as ⟨i2, h2⟩; step with zeros_spec as ⟨z, hz⟩
  step with basis_spec (A := A) (n := 55) (v := z) (by omega) (by rwa [h2, h1, hi] at hz) as ⟨c1, hc⟩
  refine spec_bind (squares_of_spec w h hr k) fun sq ⟨n1, b1, q1⟩ => spec_bind (opened_of_spec w h hr k) fun op ⟨n2, b2, o1⟩ => ?_
  have := q1.1; have := o1.1
  have : t.sources.val ≤ sq.length := by simp only [Slice.length]; omega
  step as ⟨s1, hs1, _⟩
  step with inverses_spec (s := s1) (hs1 ▸ q1.slice (a := 0) (by omega)) as ⟨inv, hinv⟩
  rw [hA] at hc
  step with start_spec (cells := c1.slice) (inv := inv.deref) (q := ρ.q L k.val) hL ht hA (by have := hinv.1; simp; omega)
    (fun j hj => by rw [deref_val]; exact Word.congr (hinv.2 j (by omega)) (by simp)) hc as ⟨s3, hs3⟩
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
      have len := L.opens_served far.val a (ρ.q L k.val) (ρ.t L k.val) hL hj.le
      have := Layout.served_le (L := L) (j.val + 1); have up := Layout.served_succ hj
      obtain ⟨lt, hR⟩ := round_at hL ht hj
      have := hR.length_eq.trans (hL.length_round far.val hj)
      dsimp only at hu hout hcells
      simp only [program.formulas_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift, alloc.vec.Vec.deref_mut]
      step with open_spec (cells := c.deref) hL ht hA (by omega) hj.le hu (by rwa [deref_val])
        (by rw [len]; have := Nat.mul_le_mul (show L.served j.val ≤ 61 by omega) hL.atoms_le; omega) (len ▸ hout) as ⟨out1, h1⟩
      have : u.val ≤ op.length := by simp only [Slice.length]; omega
      step as ⟨s2, hs2, _⟩
      have o2 := o1.drop u.val
      rw [← hs2] at o2
      step with take_spec (cells := c.slice) (τ := ρ.t L k.val) hL ht hA hj hu (by have := o2.1; simp only [Slice.length]; omega)
        (fun x hx => Word.congr (o2.2 x (by omega)) (by simp [hu])) hcells as ⟨s4, hs4⟩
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
  have len := L.opens_served far.val a (ρ.q L k.val) (ρ.t L k.val) hL le_rfl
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

end Refine.GlazeLevers.Coin
