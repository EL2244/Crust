import Refine.LargeEngine.Proof.Layout.Least
import Rust.LargeEngineKeys.Funs.Check
/-! # The layout of the check -/
noncomputable section
namespace Refine.LargeEngine.Build
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program

theorem upTo_le {a b : ℕ} (h : 0 < b) : upTo a b ≤ a := by
  unfold upTo
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact (Nat.div_eq_of_lt (by omega)).le
  · refine Nat.div_le_of_le_mul ?_
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    have := Nat.zero_le (b * a)
    simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add]; omega
theorem le_upTo {a b : ℕ} (h : 0 < b) : a ≤ b * upTo a b := by
  have := Nat.div_add_mod (a + b - 1) b; have := Nat.mod_lt (a + b - 1) h
  unfold upTo; omega
theorem upTo_le_of {a b c : ℕ} (hb : 0 < b) (h : a ≤ b * c) : upTo a b ≤ c :=
  Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (by rw [Nat.mul_succ]; omega))
theorem degree_pos (ρ : Ring) : 0 < degreeOf ρ ∧ degreeOf ρ ≤ 256 := by cases ρ <;> simp [degreeOf]
theorem products_le (ρ : Ring) (s : Step) : productsIn ρ s ≤ s.form.products.val.length + 2 := by
  unfold productsIn; split_ifs <;> omega
/-- What a place adds to the mass. -/
abbrev weight (s : Step) : ℕ := (s.form.products.val.length + 2) * (s.count.val + 1) + starred s.form s.count.val
theorem sizes_le (ρ : Ring) (l : List Step) : groupsIn ρ l + starsIn ρ l ≤ (l.map weight).sum := by
  induction l with
  | nil => simp [groupsIn, starsIn]
  | cons s l ih =>
    have a := Nat.mul_le_mul (products_le ρ s) ((upTo_le (a := s.count.val) (degree_pos ρ).1).trans (Nat.le_succ _))
    have b : (if ρ = LargeEngine.formRing s then (s.form.star.map fun x => s.count.val * x.runs.val).getD 0 else 0) ≤
      starred s.form s.count.val := by unfold starred; split <;> omega
    simp only [groupsIn, starsIn, weight, List.map_cons, List.sum_cons, Nat.succ_eq_add_one] at *; omega
theorem weights_le (P : Plan) : (P.steps.val.map weight).sum ≤ mass P := by unfold mass weight; omega
theorem width_le (ρ : Ring) (l : List Step) : widthIn ρ l ≤ degreeOf ρ :=
  most_le fun x hx => by obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx; split <;> omega

theorem layout_facts (l : List Step) (ρ : Ring) {m : ℕ} (hm : (l.map weight).sum ≤ m) (h : m < 2 ^ 35) : let L := layout l ρ
    (∀ b ∈ L.blocks, 2 ≤ b ∧ b ≤ 8) ∧ 3 ≤ L.blocks[0]! ∧ L.stay ≤ L.blocks.length ∧ L.blocks.length ≤ 20 ∧ L.width ≤ degreeOf ρ ∧
    groupsIn ρ l ≤ (L.blocks.take L.stay).prod * L.each ∧ groupsIn ρ l ≤ m ∧ L.stars ≤ m ∧ L.each ≤ m := by
  have hs := sizes_le ρ l
  have hw := width_le ρ l
  have hd := degree_pos ρ
  unfold layout
  dsimp only
  generalize groupsIn ρ l = g at *
  generalize widthIn ρ l = w at *
  generalize starsIn ρ l = s at *
  have len (n : ℕ) (hn : n < 2 ^ 48) : (least n).length ≤ 16 := (even_least n).length ▸ clog_le hn
  have mul (e : ℕ) (he : e ≤ g) : e * w ≤ 2 ^ 35 * 256 := Nat.mul_le_mul (by omega) (by omega)
  have hf : 0 < min 8 (max 3 (max g s + 1)) := by omega
  have h1 := upTo_le (a := s) hf
  split
  · rename_i c
    have c1 : 4 < upTo g 8 := by
      by_contra hh
      have := Nat.mul_le_mul (not_lt.1 hh) (show w ≤ 256 by omega); omega
    have c2 : 32 < g := by unfold upTo at c1; omega
    have e1 := upTo_le (a := g) (show 0 < 64 by omega)
    have e2 := le_upTo (a := g) (show 0 < 64 by omega)
    have e3 : upTo g (8 * upTo g 64) ≤ 8 := upTo_le_of (by omega) (by omega)
    have e4 := le_upTo (a := g) (show 0 < 8 * upTo g 64 by omega)
    have e5 := upTo_le (a := 1 + upTo s (min 8 (max 3 (max g s + 1)))) (show 0 < max 2 (upTo g (8 * upTo g 64)) by omega)
    have e6 := mul _ e1
    have e7 := len _ (show upTo (1 + upTo s (min 8 (max 3 (max g s + 1)))) (max 2 (upTo g (8 * upTo g 64))) + upTo g 64 * w < 2 ^ 48 by omega)
    refine ⟨fun b hb => ?_, by simp, by simp, by simp only [List.length_cons]; omega, hw, ?_, by omega, by dsimp only; omega,
      by dsimp only; omega⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · omega
      rcases List.mem_cons.1 hb with rfl | hb
      · omega
      exact (even_least _).small b hb
    · simp only [List.take_succ_cons, List.take_zero, List.prod_cons, List.prod_nil, Nat.mul_one, show min 8 (max 3 (max g s + 1)) = 8 by omega]
      refine e4.trans ?_
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_right ..))
  · have e1 := upTo_le (a := g) hf
    have e6 := mul _ e1
    have e7 := len _ (show 1 + upTo s (min 8 (max 3 (max g s + 1))) + upTo g (min 8 (max 3 (max g s + 1))) * w < 2 ^ 48 by omega)
    refine ⟨fun b hb => ?_, by simp, by simp, by simp only [List.length_cons]; omega, hw, by simpa using le_upTo hf, by omega,
      by dsimp only; omega, by dsimp only; omega⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · omega
    exact (even_least _).small b hb

variable [W : Fact Words64]
theorem sizes_spec (v : alloc.vec.Vec Step) (ρ : Ring) (h : (v.val.map weight).sum < 2 ^ 35) :
    check.layout.Layout.of_loop ⟨0#usize, v.len⟩ v ρ 0#usize 0#usize 0#usize ⦃ a b c =>
      a.val = groupsIn ρ v.val ∧ b.val = widthIn ρ v.val ∧ c.val = starsIn ρ v.val ⦄ := by
  have := umax
  refine index_loop _ (fun k (x : Usize × Usize × Usize) => x.1.val = groupsIn ρ (v.val.take k) ∧ x.2.1.val = widthIn ρ (v.val.take k) ∧
    x.2.2.val = starsIn ρ (v.val.take k)) _ _ _ _ (by simp) (by simp [groupsIn, widthIn, starsIn, most]) ?_ ?_
  · rintro i it it' ⟨g, w, s⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hl : i.val < v.val.length := by simpa using hi
    have hb : groupsIn ρ (v.val.take (i.val + 1)) + starsIn ρ (v.val.take (i.val + 1)) < 2 ^ 35 :=
      (sizes_le ..).trans_lt (lt_of_le_of_lt (((List.take_sublist ..).map _).sum_le_sum fun _ _ => Nat.zero_le _) h)
    have hx := (le_sum weight (List.getElem_mem hl)).trans_lt h
    rw [List.take_succ_eq_append_getElem hl] at hb ⊢
    simp only [groupsIn, widthIn, starsIn, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      most_snoc, Nat.add_zero] at h1 h2 h3 hb ⊢
    rw [← h1, ← h3] at hb
    rw [← h1, ← h2, ← h3]
    unfold check.layout.Layout.of_loop.body
    simp only [step_next e, bind_tc_ok, idx _ _ hl, unc]
    generalize v.val[i.val] = x at *
    have hp : x.form.products.val.length < 2 ^ 35 :=
      lt_of_le_of_lt ((Nat.le_add_right _ 2).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_right ..))) hx
    refine spec_bind (Pₘ := fun l => l = decide (IsLift x)) (by unfold IsLift; cases x.kind <;> simp) ?_
    rintro _ rfl
    refine spec_bind (Pₘ := fun r => r = LargeEngine.formRing x) (by unfold LargeEngine.formRing; split <;> simp_all) ?_
    rintro _ rfl
    rw [ringEq, bind_tc_ok]
    refine spec_bind (Pₘ := fun r => r.1.val = s.val + (if ρ = LargeEngine.formRing x then
      (x.form.star.map fun y => x.count.val * y.runs.val).getD 0 else 0) ∧
      r.2.val = if ρ = LargeEngine.formRing x then x.form.products.val.length else 0) ?_ ?_
    · by_cases c : ρ = LargeEngine.formRing x
      · simp only [c, if_true, decide_true] at hb ⊢
        step as ⟨p, hp⟩
        cases hs : x.form.star <;> simp only [hs, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none] at hb ⊢
        · simpa using hp
        · step as ⟨a, ha⟩
          step as ⟨b, hb⟩
          exact ⟨by omega, by simpa using hp⟩
      · simp [c]
    rintro ⟨s', p⟩ ⟨e1, e2⟩
    dsimp only at e1 e2
    rw [unc]
    refine spec_bind (Pₘ := fun r => r.val = productsIn ρ x) ?_ ?_
    · unfold productsIn
      rw [← e2, ringEq]
      have : p.val < 2 ^ 35 := by rw [e2]; split <;> omega
      by_cases c : IsLift x <;> by_cases c' : ρ = x.ring <;> simp only [c, c', decide_true, decide_false, if_true, bind_tc_ok, and_self,
        Bool.false_eq_true, if_false, spec_ok, and_false, false_and, Nat.add_zero]
      step as ⟨a, ha⟩
      exact ha
    intro p' e3
    have hd := degree_pos ρ
    split
    · rename_i c
      have c' : 0 < productsIn ρ x := e3 ▸ c
      step as ⟨d, hd⟩
      step as ⟨u, hu⟩
      have hu' : u.val = upTo x.count.val (degreeOf ρ) := by rw [hu, hd, upTo]
      step as ⟨y, hy⟩
      rw [e3, hu'] at hy
      step as ⟨z, hz⟩
      step as ⟨d', hd'⟩
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      refine ⟨_, rfl, by dsimp only; omega, ?_, e1⟩
      rw [if_pos c', ← hd', hb, ha]; simp
    · rename_i c
      have c' : productsIn ρ x = 0 := by rw [← e3]; simpa using c
      simp only [spec_ok]
      exact ⟨_, rfl, by simp [c'], by simp [c'], e1⟩
  · rintro it it' ⟨g, w, s⟩ e hh
    unfold check.layout.Layout.of_loop.body
    simp only [step_next e, bind_tc_ok, spec_ok, unc]
    exact ⟨_, rfl, by simpa using hh⟩

omit W in
theorem clamp_spec (x : Usize) : core.cmp.impls.OrdUsize.clamp x 3#usize 8#usize ⦃ r => r.val = min 8 (max 3 x.val) ⦄ := by
  unfold core.cmp.impls.OrdUsize.clamp UScalar.clamp
  rw [show massert _ = ok () from by simp [massert], bind_tc_ok]
  split_ifs <;> simp only [spec_ok] <;> scalar_tac

theorem layout_spec (P : Plan) (ρ : Ring) (h : mass P < 2 ^ 35) : let L := layout P.steps.val ρ
    check.layout.Layout.of P ρ ⦃ r => r.width.val = L.width ∧ r.stars.val = L.stars ∧ r.stay.val = L.stay ∧ r.each.val = L.each ∧
      nats r.blocks.val = L.blocks ⦄ := by
  have := umax
  have hm := weights_le P
  have hs := sizes_le ρ P.steps.val
  have hw := width_le ρ P.steps.val
  have hd := degree_pos ρ
  unfold layout check.layout.Layout.of
  dsimp only
  step with sizes_spec P.steps ρ (by omega) as ⟨g, w, s, hg, hw', hs'⟩
  rw [← hg, ← hs'] at hs
  rw [← hw'] at hw
  rw [← hg, ← hw', ← hs']
  have mul (e : ℕ) (he : e ≤ g.val) : e * w.val ≤ 2 ^ 35 * 256 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨a, ha⟩
  have ha' : a.val = upTo g.val 8 := ha
  have := mul _ (ha' ▸ upTo_le (a := g.val) (show 0 < 8 by omega))
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  have hc' : c.val = if 1024 < upTo g.val 8 * w.val then 1 else 0 := by
    rw [hc, ← ha', ← hb]
    by_cases c : 1024 < b.val <;> simp [c, check.layout.SPREAD]
  have : c.val ≤ 1 := by rw [hc']; split <;> omega
  step as ⟨st, hst⟩
  step as ⟨m, hm⟩
  have hm' : m.val = max g.val s.val := by rw [hm]; simp
  have : m.val < 2 ^ 35 := by omega
  step as ⟨m1, hm1⟩
  step with Build.clamp_spec m1 as ⟨f, hf⟩
  rw [hm1, hm'] at hf
  rw [← hf]
  have hf0 : 0 < f.val := by omega
  have h1 := upTo_le (a := s.val) hf0
  step with alloc.vec.from_elem_spec as ⟨v, hv, _⟩
  by_cases c : 1024 < upTo g.val 8 * w.val
  · rw [if_pos c] at hc' ⊢
    obtain rfl : st = 2#usize := UScalar.eq_of_val_eq (by simp; omega)
    have hv' : v.val = [f, f] := hv
    have c1 : 4 < upTo g.val 8 := by
      by_contra hh
      have := Nat.mul_le_mul (not_lt.1 hh) (show w.val ≤ 256 by omega); omega
    have c2 : 32 < g.val := by unfold upTo at c1; omega
    have e1 := upTo_le (a := g.val) (show 0 < 64 by omega)
    have e2 := le_upTo (a := g.val) (show 0 < 64 by omega)
    have := mul _ e1
    simp only [if_true, bind_tc_ok]
    step as ⟨e, he⟩
    have he' : e.val = upTo g.val 64 := he
    step as ⟨f', hf'⟩
    obtain rfl : f' = f := by simp [hf', hv']
    step as ⟨u, hu⟩
    have hu' : u.val = upTo s.val f'.val := hu
    step as ⟨l, hl⟩
    step as ⟨e8, he8⟩
    step as ⟨y, hy⟩
    have hy' : y.val = upTo g.val (8 * upTo g.val 64) := by rw [hy, he8, he']; rfl
    step as ⟨z, hz⟩
    have hz' : z.val = max 2 y.val := by rw [hz]; simp [max_comm]
    step as ⟨back, ho, hback⟩
    rw [unc, hback]
    step as ⟨z', hz''⟩
    obtain rfl : z' = z := by simp [hz'', hv']
    step as ⟨l2, hl2⟩
    have hl2' : l2.val = upTo l.val z'.val := hl2
    have := upTo_le (a := l.val) (show 0 < z'.val by omega)
    step as ⟨ew, hew⟩
    rw [he'] at hew
    step as ⟨n, hn⟩
    step with least_spec n (by omega) as ⟨r, hr⟩
    have := (even_least n.val).length ▸ clog_le (show n.val < 2 ^ 48 by omega)
    rw [← hr, nats_length] at this
    step with extend_spec' core.clone.CloneUsize (fun _ => rfl) as ⟨t, ht⟩
    · simp [hv']; omega
    refine ⟨rfl, he', ?_⟩
    rw [ht, nats_append, deref_val, hr, hn, hew, hl2', hl, hu', ← hy', ← hz']
    simp [hv', nats]
  · rw [if_neg c] at hc' ⊢
    obtain rfl : st = 1#usize := UScalar.eq_of_val_eq (by simp; omega)
    have hv' : v.val = [f] := hv
    have e1 := upTo_le (a := g.val) hf0
    have := mul _ e1
    simp only [show ¬ (1#usize : Usize) = 2#usize by decide, if_false, bind_tc_ok]
    step as ⟨f', hf'⟩
    obtain rfl : f' = f := by simp [hf', hv']
    step as ⟨e, he⟩
    have he' : e.val = upTo g.val f'.val := he
    step as ⟨f'', hf'⟩
    obtain rfl : f'' = f' := by simp [hf', hv']
    step as ⟨u, hu⟩
    have hu' : u.val = upTo s.val f''.val := hu
    step as ⟨l, hl⟩
    step as ⟨ew, hew⟩
    rw [he'] at hew
    step as ⟨n, hn⟩
    step with least_spec n (by omega) as ⟨r, hr⟩
    have := (even_least n.val).length ▸ clog_le (show n.val < 2 ^ 48 by omega)
    rw [← hr, nats_length] at this
    step with extend_spec' core.clone.CloneUsize (fun _ => rfl) as ⟨t, ht⟩
    · simp [hv']; omega
    refine ⟨rfl, he', ?_⟩
    rw [ht, nats_append, deref_val, hr, hn, hew, hl, hu']
    simp [hv', nats]

omit W in
theorem layouts : Layouts := fun w P ρ _ h => by
  have : Fact Words64 := ⟨w⟩
  have f := layout_facts P.steps.val ρ (weights_le P) h
  refine ⟨layout_spec P ρ h, ?_, f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2.1, f.2.2.2.2.2.1, f.2.2.2.2.2.2.1, f.2.2.2.2.2.2.2.1,
    f.2.2.2.2.2.2.2.2, fun n => (even_least n).reach⟩
  unfold check.blocks
  step with layout_spec P ρ h as ⟨r, _, _, _, _, hr⟩
  exact hr

end Refine.LargeEngine.Build
