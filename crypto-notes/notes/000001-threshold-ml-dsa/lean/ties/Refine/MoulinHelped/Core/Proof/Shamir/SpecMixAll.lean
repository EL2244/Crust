import Refine.MoulinHelped.Core.Proof.Shamir.SpecMix
open Refine.Moulin
/-! # mix -/
noncomputable section
namespace Refine.Helped
open Rust hiding span_loop slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core Finset
variable [X : moulin_core.Ext] {F : Type} {I : field.Scalar F} {m : ℕ}

omit X in
theorem pts_mixL_eq_fold [Fact m.Prime] (rv : List (ZMod m)) (length : ℕ) (wv : List (List (ZMod m))) (ov : List (ZMod m))
    (across down : ℕ) : mixL rv length wv ov across down = (List.range length).foldl (pts_mixCol rv length wv across down) ov :=
  rfl

omit X in
theorem pts_mix_outer_spec [Fact m.Prime] (L : Laws I m) (rows : Slice F) (length across down count : Usize)
    (weights : Slice (alloc.vec.Vec F)) (out : Slice F) (columns : alloc.vec.Vec F) (first : Usize)
    (hcount : count.val = rows.val.length / length.val) (hc : count.val < 2 ^ 32)
    (hcl : columns.val.length = 64 * count.val) (hgcol : Goods L columns.val) (hfirst : first.val ≤ length.val)
    (hr : Goods L rows.val) (hw : ∀ w ∈ weights.val, Goods L w.val) (ho : Goods L out.val)
    (hat : ∀ g < length.val, ∀ r < weights.val.length, across.val * g + down.val * r ≤ Usize.max) :
    shamir.mix_loop0 I rows length weights out across down count columns first ⦃ o =>
      o.val.length = out.val.length ∧ Goods L o.val ∧ o.val.map L.val =
        (List.range' first.val (length.val - first.val)).foldl
          (pts_mixCol (rows.val.map L.val) length.val (weights.val.map fun w => w.val.map L.val) across.val down.val)
          (out.val.map L.val) ⦄ := by
  unfold shamir.mix_loop0
  refine loop.spec_decr_nat (fun x => length.val - x.2.2.val)
    (fun x => x.2.2.val ≤ length.val ∧ first.val ≤ x.2.2.val ∧ x.2.1.val.length = 64 * count.val ∧ Goods L x.2.1.val ∧
      x.1.val.length = out.val.length ∧ Goods L x.1.val ∧ x.1.val.map L.val =
        (List.range' first.val (x.2.2.val - first.val)).foldl
          (pts_mixCol (rows.val.map L.val) length.val (weights.val.map fun w => w.val.map L.val) across.val down.val)
          (out.val.map L.val)) _ _ _ ?_ ⟨hfirst, le_refl _, hcl, hgcol, rfl, ho, by simp⟩
  rintro ⟨o, cols, f⟩ ⟨hf1, hf2, hcl', hgc', hlo, hgo, hv⟩
  dsimp only at hf1 hf2 hcl' hgc' hlo hgo hv ⊢
  simp only [shamir.mix_loop0.body]
  split
  · rename_i hlt
    have hlt' : f.val < length.val := by simpa using hlt
    step as ⟨d, ed⟩
    have hB : shamir.mix.BLOCK.val = 64 := by simp [shamir.mix.BLOCK]
    refine spec_bind (Pₘ := fun last : Usize => last.val ≤ length.val ∧ f.val < last.val ∧ last.val - f.val ≤ 64) ?_ ?_
    · split
      · rename_i hd
        have : d.val < 64 := by rw [← hB]; simpa using hd
        exact (spec_ok _).2 ⟨le_refl _, hlt', by omega⟩
      · rename_i hd
        have : 64 ≤ d.val := by rw [← hB]; simpa using hd
        have : f.val + 64 ≤ Usize.max := by scalar_tac
        step as ⟨last, el⟩
        exact ⟨by omega, by omega, by omega⟩
    rintro last ⟨hl1, hl2, hl3⟩
    simp only [secret_deref_mut, Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
    refine spec_bind (pts_gather_spec (fun x => L.good x) rows length f last _ hr (fun x hx => hgc' x hx) (by omega) hl2.le hl1 hl3
      (by show cols.val.length = _; rw [hcl', hcount])) ?_
    rintro c ⟨hcl2, hgc2, laid⟩
    have hcl3 : c.val.length = 64 * count.val := hcl2.trans hcl'
    refine spec_bind (pts_mix_middle_spec L rows length f last count across down weights o _
      hcount hc hl2.le hl1 hl3 ?_ ?_ ?_ hw hgo hat) ?_
    · exact hcl3
    · exact hgc2
    · intro g a b i hi; rw [hcount]; exact laid g a b i (by rw [← hcount]; exact hi)
    rintro o1 ⟨ho1, ho2, ho3⟩
    refine (spec_ok _).2 ?_
    dsimp only
    refine ⟨hl1, by omega, hcl3, hgc2, ho1.trans hlo, ho2, ?_, by omega⟩
    have hrange : List.range' first.val (f.val - first.val) ++ List.range' f.val (last.val - f.val) =
        List.range' first.val (last.val - first.val) := by
      have h := List.range'_append (s := first.val) (m := f.val - first.val) (n := last.val - f.val) (step := 1)
      rw [show first.val + 1 * (f.val - first.val) = f.val by omega] at h
      rw [h]; congr 1; omega
    rw [ho3, hv, ← List.foldl_append, hrange]
  · rename_i hge
    have hge' : length.val ≤ f.val := by simpa using hge
    refine (spec_ok _).2 ⟨hlo, hgo, ?_⟩
    rw [hv, show f.val = length.val by omega]

/-- mix computes mixL. -/
@[step] theorem points_mix_spec [Fact m.Prime] (L : Laws I m) (rows : Slice F) (length : Usize)
    (weights : Slice (alloc.vec.Vec F)) (out : Slice F) (a : Array Usize 2#usize) (hr : Goods L rows.val)
    (hw : ∀ w ∈ weights.val, Goods L w.val) (ho : Goods L out.val) (hc : rows.val.length / length.val < 2 ^ 32)
    (hb : 64 * (rows.val.length / length.val) ≤ Usize.max)
    (hat : ∀ g < length.val, ∀ r < weights.val.length, a.val[0]!.val * g + a.val[1]!.val * r ≤ Usize.max) :
    shamir.mix I rows length weights out a ⦃ r => r.val.length = out.val.length ∧ Goods L r.val ∧
      r.val.map L.val = mixL (rows.val.map L.val) length.val (weights.val.map fun w => w.val.map L.val)
        (out.val.map L.val) a.val[0]!.val a.val[1]!.val ⦄ := by
  unfold shamir.mix
  step as ⟨across, ea⟩
  step as ⟨down, ed⟩
  refine spec_bind (Pₘ := fun count : Usize => count.val = rows.val.length / length.val) ?_ ?_
  · split
    · rename_i h0; exact (spec_ok _).2 (by simp [h0])
    · step as ⟨n, en⟩; simpa using en
  intro count hcount
  have hl2 : a.val.length = 2 := a.property
  simp only [getElem!_pos a.val 0 (by rw [hl2]; omega), getElem!_pos a.val 1 (by rw [hl2]; omega)] at hat ⊢
  have h64 : 64 * count.val ≤ Usize.max := by rw [hcount]; exact hb
  have hB : shamir.mix.BLOCK.val = 64 := by simp [shamir.mix.BLOCK]
  have h64' : shamir.mix.BLOCK.val * count.val ≤ Usize.max := by rw [hB]; exact h64
  step as ⟨n, en⟩
  refine spec_bind L.zero fun z ⟨hz1, hz2⟩ => ?_
  step as ⟨v, ev⟩
  case h => exact L.clone z
  rw [secret_new, bind_tc_ok]
  refine spec_mono (pts_mix_outer_spec L rows length across down count weights out v 0#usize hcount
    (by rw [hcount]; exact hc) (by rw [ev]; simp [en, hB]) (by rw [ev]; intro x hx; rw [(List.mem_replicate.1 hx).2]; exact hz1)
    (by simp) hr hw ho (by rw [ea, ed] at *; exact hat)) ?_
  rintro o ⟨h1, h2, h3⟩
  refine ⟨h1, h2, ?_⟩
  rw [h3, pts_mixL_eq_fold, ea, ed]
  simp [List.range_eq_range']

end Refine.Helped
