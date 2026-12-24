import Refine.Aggregate.Proof.Load.Good
import Refine.Aggregate.Proof.Load.MathLanes
import Refine.Aggregate.Proof.Regroup.Keys
open aggregate_verify.table aggregate_verify.table.regroup
namespace Refine.Aggregate.Load.Lanes
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow aggregate_verify Finset

attribute [-step] Array.index_usize_spec Slice.index_usize_spec alloc.vec.Vec.index_usize_spec
attribute [local step] word_spec slice_spec vec_spec
attribute [local irreducible] mSum rSum cw runW

open Refine.Aggregate.Packed Refine.Aggregate.Terms
attribute [local irreducible] sSum cSum oW tSum

@[step] theorem blocks_spec (t : terms.Terms 4#usize) (b : U32) (pts : Bool) (hb : b.val ≤ 4) :
    blocks t b pts ⦃ _ => True ⦄ := by
  unfold blocks blocks_loop
  refine range_loop _ (fun i x => x.2.val ≤ i) _ _ _ _ (by simp) ?_ ?_
  · rintro it it' ⟨p, c⟩ i e - hi q
    dsimp only at q
    simp only [blocks_loop.body, e, bind_tc_ok]
    step* <;> exact ⟨rfl, by dsimp only; omega⟩
  · rintro it ⟨p, c⟩ e q
    simp only [blocks_loop.body, e, bind_tc_ok]
    exact done_spec trivial

instance : Inhabited terms.TypeDims := ⟨⟨0#u32, 0#u32, 0#u32⟩⟩

@[step] theorem bits_spec (t : terms.Terms 4#usize) :
    bits t ⦃ b => b.val ≤ 4 ∧ (0 < b.val → (∀ d ∈ t.types.val[0]?, d.rb.val = 5) ∧
      9 + b.val ≤ t.mu_max.val ∧ 8 + b.val ≤ t.m_max.val) ⦄ := by
  unfold bits
  dsimp only
  split
  · simp
  step with alloc.vec.Vec.index_usize_spec as ⟨d, hd⟩
  step as ⟨r, hr⟩
  split
  · simp
  step as ⟨along⟩
  have h5 : ∀ d ∈ t.types.val[0]?, d.rb.val = 5 := by
    intro d' h
    rw [List.getElem?_eq_getElem (by scalar_tac)] at h
    obtain rfl := Option.some.inj h
    have : r.val = 5 := by rw [hr, cast_u32] <;> simp [RB]
    simp_all
  unfold bits_loop
  refine loop.spec_decr_nat (fun b => b.val) (fun b => b.val ≤ 4) _ _ _ ?_ (by simp [MOST])
  intro b q
  have c1 : (UScalar.cast .U32 CB).val = 6 := by rw [cast_u32] <;> simp [CB]
  have c2 : (UScalar.cast .U32 RB).val = 5 := by rw [cast_u32] <;> simp [RB]
  simp only [bits_loop.body]
  step*
  all_goals scalar_tac

theorem template_clone (p : terms.Template 4#usize) : terms.Template.Insts.CoreCloneClone.clone p = ok p := by
  have : terms.Template.Insts.CoreCloneClone.clone p ⦃ q => q = p ⦄ := by
    unfold terms.Template.Insts.CoreCloneClone.clone
    simp only [lift, bind_tc_ok]
    step with vec_clone_spec (BuiltinClone _) p.entries (fun _ => rfl) as ⟨v, hv⟩
    simp [hv]
  obtain ⟨q, e, rfl⟩ := spec_imp_exists this
  exact e

theorem tplOf_rb (t : terms.Terms 4#usize) (x : terms.Term 4#usize) (y : Term V) (h : y.tpl = x.tpl.val) {p}
    (hp : p ∈ t.templates.val[x.tpl.val]?) : ((absTerms t).tplOf y).rb = p.rb.val := by
  simp [TermList.tplOf, absTerms, h, Option.mem_def.1 hp]

theorem termsOk {t : terms.Terms 4#usize} (h : Good t) : TermsOk t.terms.val := by
  intro x hx
  obtain ⟨-, h2, -, h4, -, -, h7⟩ := h.stacked.1
  obtain ⟨-, -, -, a, b, -⟩ := h7 _ (List.mem_map_of_mem hx)
  exact ⟨a.trans_le (Nat.pow_le_pow_right two_pos (by omega)), b.trans_le (Nat.pow_le_pow_right two_pos (by omega))⟩

theorem sum_range_list (n : ℕ) (f : ℕ → V) : ∑ i ∈ range n, f i = ((List.range n).map f).sum := rfl

noncomputable def pairW (n : ℕ) (w : ℕ → V → ℕ → ℕ → V) (h : List ℕ) (r c y : ℕ) : V :=
  w h[0]! (Aggregate.Iop.Fields.of4 h[1]! h[2]! h[3]! h[4]!) (n * r + y % n) (n * c + y / n)

theorem own_cells (t : terms.Terms 4#usize) (h0 : ∀ x ∈ t.terms.val, x.ty.val = 0) (n : ℕ) (hn : 0 < n) (w) :
    (t.terms.val.map (termW n (pairW n w))).sum = cellSum 0 w (absTerms t).terms := by
  simp only [cellSum, absTerms, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  simp only [Function.comp, termW, runW, rSum, h0 x hx, sum_range_list]
  refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
  simp only [pairW, Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ hn,
    Nat.div_eq_of_lt (Nat.mod_lt _ hn), Nat.zero_add, Nat.div_add_mod, pow_zero, Nat.one_mul, Nat.zero_mod,
    Nat.zero_div, Nat.add_zero]
  rfl

theorem lane_cells (keys : List (Std.Array U64 11#usize)) (ts : List (terms.Term 4#usize)) (b : ℕ) (w)
    (h : List.Forall₂ (fun k t => t.ty.val = g k 0 ∧ hT t = h11 k ∧ t.run.r0.val = g k 2 ∧
      t.run.sr.val = g k 3 ∧ t.run.c0.val = g k 4 ∧ t.run.sc.val = g k 5 ∧ t.run.len.val = g k 6) keys ts) :
    tSum (pairW (2 ^ b) w) keys = cellSum b w (ts.map fun x => ⟨x.ty.val, x.tpl.val,
      ⟨x.run.r0.val, x.run.sr.val, x.run.c0.val, x.run.sc.val, x.run.len.val⟩, toE4 x.coef⟩) := by
  induction h with
  | nil => simp [tSum, cellSum]
  | @cons k t _ _ h _ ih =>
    obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := h
    simp only [tSum, cellSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, rSum, sum_range_list]
    rfl

theorem regrouped_spec (hF : FormSpec) (t : terms.Terms 4#usize) (b : U32) (h : Good t)
    (h0 : ∀ x ∈ t.terms.val, x.ty.val = 0) (h5 : ∀ d ∈ t.types.val[0]?, d.rb.val = 5) (hb : b.val ≤ 4)
    (hmu : 6 + b.val ≤ t.mu_max.val) (hm : 5 + b.val ≤ t.m_max.val) :
    regrouped t b ⦃ o => ∀ R, o = some R → Good R ∧ Regroups b.val (absTerms t) (absTerms R) ⦄ := by
  have hF' : ∀ t : terms.Terms 4#usize, terms.Terms.check_form t ⦃ r => r = .Ok () → Good t ⦄ := hF
  unfold regrouped
  step with regrouped_keys_spec t b hb (termsOk h) as ⟨o, ho⟩
  cases o with
  | none =>
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  | some v =>
    obtain ⟨v1, v2⟩ := ho v rfl
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
    have hn16 : 2 ^ b.val ≤ 16 := by interval_cases b.val <;> simp
    have hnn : 2 ^ b.val * 2 ^ b.val ≤ 256 := Nat.mul_le_mul hn16 hn16
    step as ⟨keys, p⟩
    step as ⟨mu, emu⟩
    step as ⟨m, em⟩
    step as ⟨r, er⟩
    have er : r.val = 5 := by rw [er, cast_u32] <;> simp [RB]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    · rcases System.Platform.numBits_eq with h | h <;> (rw [h]; omega)
    step as ⟨types, et, _⟩
    · rfl
    step as ⟨i3, e3⟩
    step with vec_clone_spec (terms.Template.Insts.CoreCloneClone _) t.templates template_clone as ⟨tp, etp⟩
    step with terms_of_spec keys.deref (fun k hk => by
      have := v1 k (p.subset (by simpa using hk)); omega) as ⟨ts, hts⟩
    step with hF' as ⟨res, hres⟩
    cases res with
    | Err e => simp
    | Ok u =>
      refine (spec_ok _).2 ?_
      rintro R ⟨rfl⟩
      have G := hres rfl
      refine ⟨G, hmu, hm, ⟨emu, em, e3⟩, by simp [absTerms, etp], fun y hy => ?_, fun y hy => ?_,
        par_of_cellSum fun w => ?_⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        obtain ⟨d, hd, q, hq, e⟩ := h.typed x hx
        exact ⟨h0 x hx, by rw [tplOf_rb t x _ rfl hq, e, h5 d (h0 x hx ▸ hd)]⟩
      · have a := (G.stacked.1.2.2.2.2.2.2 y hy).1
        rw [G.stacked.2] at a
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        obtain ⟨d, hd, q, hq, e⟩ := G.typed x hx
        refine ⟨e3 ▸ a, ?_⟩
        rw [tplOf_rb _ x _ rfl hq, e]
        have := List.mem_of_getElem? hd
        simp only [et] at this
        rw [List.eq_of_mem_replicate this]; exact er
      · rw [← own_cells t h0 _ (Nat.two_pow_pos b.val), ← v2, ← show tSum _ keys.val = tSum _ v.val by
          rw [tSum, tSum, (p.map _).sum_eq]]
        exact (lane_cells _ _ _ w (by simpa using hts)).symm

end Refine.Aggregate.Load.Lanes
