import Refine.OwnKeys.Proof.Parse
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.OwnKeys
open Aeneas Aeneas.Std Result Rust Classical Finset Seed Seed.OwnKeys own_key_timelock
variable {N : ℕ} [X : Ext]
variable {k : MlKem} {H : Oracles N}

theorem key_from_spec (tb : table.Table) (given) (i : Usize) (j : Fin N) (s : Slot) (b : Message N) (z : Part)
    (hg : Good N tb) (hr : Runs X tb.cx k H) (hi : i.val = j) (hb : b.1 j = some z) (hs : Is s z) :
    key_from tb given i s ⦃ o => o = keyFrom k H (model N tb) b (releases given) j ⦄ := by
  unfold key_from keyFrom releases
  simp only []
  split
  · rename_i h
    simp only [nums] at h
    simp [List.getElem?_eq_none (by omega : given.val.length ≤ j.val)]
  rename_i h
  simp only [nums] at h
  step as ⟨o, ho⟩
  have : given.val[j.val]? = some o := by rw [ho, ← hi]; simp
  rw [this]
  cases o with
  | none => simp
  | some r =>
    simp only [branch_some, bind_tc_ok, Option.join_some, Option.bind_some]
    step with passes_spec tb i j r hg hr hi as ⟨p, hp⟩
    split_ifs at hp ⊢ <;> subst hp
    · simp [ext.decaps, hr.decaps, hb, hs.1, model]
    · simp

theorem share_from_spec (tb : table.Table) (label) (head : Head) (i : Usize) (j : Fin N) (s : Slot) (κ) (b : Message N)
    (z : Part) (hr : Runs X tb.cx k H) (hl : Short label) (hi : i.val = j) (hb : b.1 j = some z) (hs : Is s z) (hh : b.2 = (head.w, head.v)) :
    share_from tb label head i s κ ⦃ o => match o with
      | some a => ∃ y, shareFrom H (tb.d, label) b j κ = some y ∧ Holds a y
      | none => shareFrom H (tb.d, label) b j κ = none ⦄ := by
  unfold share_from
  obtain ⟨h1, h2, h3⟩ := hs
  have hP : field.P.val = 3329 := by simp [field.P]
  step as ⟨i', hi'⟩
  have : i'.val = j := by rw [hi', usize_cast_u64, hi]
  step with wrap_spec hr j as ⟨a, g, ha, hg⟩
  step as ⟨s1, e1⟩
  step as ⟨s2, e2⟩
  step as ⟨c, hc⟩
  simp only [shareFrom, hb, Option.bind_some, hh, ← h1, ← h3, ← hg]
  have eq : s1.val = s2.val ↔ g = s.h := by
    rw [e1, e2]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  split
  · rename_i h
    have h : g = s.h := eq.1 (by simpa [hc] using h)
    step as ⟨p, hp⟩
    have : p.val = 3329 := by rw [hp, UScalar.cast_val_eq, hP]; rfl
    step as ⟨q, hq⟩
    step as ⟨y, hy⟩
    refine ⟨_, if_pos h, ?_⟩
    have : ((q.val : ℕ) : ZMod 3329) = -1 := by rw [show q.val = 3328 by omega]; rfl
    rwa [this, neg_one_smul, ← sub_eq_add_neg] at hy
  · rename_i h
    simp only [WP.spec_ok]
    exact if_neg fun e => h (by simpa [hc] using eq.2 e)

/-- What a reader has found among the parties of the list P. -/
def Has (f : Found) (P : List (Fin N)) (κ : Fin N → Option Word) (y : Fin N → Option Value) : Prop :=
  nats f.x.val = (P.filter fun j => (y j).isSome).map (·.val + 1) ∧
  List.Forall₂ Holds f.y.val ((P.filter fun j => (y j).isSome).map fun j => (y j).getD 0) ∧
  f.failed.val = (P.filter fun j => (κ j).isSome ∧ y j = none).length

section
variable {f f' : Found} {P : List (Fin N)} {κ : Fin N → Option Word} {y : Fin N → Option Value} {j : Fin N}
theorem Has.skip (h : Has f P κ y) (h1 : κ j = none) (h2 : y j = none) : Has f (P ++ [j]) κ y := by
  simpa only [Has, List.filter_append, List.filter_singleton, h1, h2, Option.isSome_none, Bool.false_eq_true, false_and,
    decide_false, cond_false, List.append_nil] using h
theorem Has.fail (h : Has f P κ y) (h1 : (κ j).isSome) (h2 : y j = none) (hx : f'.x = f.x) (hy : f'.y = f.y)
    (hn : f'.failed.val = f.failed.val + 1) : Has f' (P ++ [j]) κ y := by
  simpa only [Has, List.filter_append, List.filter_singleton, h1, h2, Option.isSome_none, and_self, decide_true, cond_true,
    cond_false, List.append_nil, hx, hy, hn, List.length_append, List.length_singleton, Nat.add_right_cancel_iff] using h
theorem Has.good (h : Has f P κ y) {v a} {p : U16} (h2 : y j = some v) (ha : Holds a v) (hp : p.val = j.val + 1)
    (hx : f'.x.val = f.x.val ++ [p]) (hy : f'.y.val = f.y.val ++ [a]) (hn : f'.failed = f.failed) : Has f' (P ++ [j]) κ y := by
  simp only [Has, List.filter_append, List.filter_singleton, h2, Option.isSome_some, reduceCtorEq, and_false, decide_false,
    cond_true, cond_false, List.append_nil, hx, hy, hn, List.map_append, nats_append, List.map_singleton, Option.getD_some]
  exact ⟨by rw [h.1]; simp [nats, hp], List.rel_append h.2.1 (.cons ha .nil), h.2.2⟩
theorem Has.le (h : Has f P κ y) : f.x.val.length ≤ P.length ∧ f.y.val.length = f.x.val.length ∧ f.failed.val ≤ P.length := by
  have l1 := congrArg List.length h.1
  have l2 := h.2.1.length_eq
  rw [List.length_map] at l1 l2
  rw [nats_length] at l1
  exact ⟨l1.trans_le (List.length_filter_le _ _), l2.trans l1.symm, h.2.2.trans_le (List.length_filter_le _ _)⟩
end

theorem look_spec (f : Found) (tb : table.Table) (label) (head : Head) (given) (i : Usize) (j : Fin N) (s : Slot)
    (b : Message N) (z : Part) (P : List (Fin N)) (hg : Good N tb) (hr : Runs X tb.cx k H) (hl : Short label) (hi : i.val = j)
    (hb : b.1 j = some z) (hs : Is s z) (hh : b.2 = (head.w, head.v)) (hP : P.length < 128)
    (hf : Has f P (keyFrom k H (model N tb) b (releases given))
      fun j => (keyFrom k H (model N tb) b (releases given) j).bind (shareFrom H (tb.d, label) b j)) :
    look f tb label head given i s ⦃ f' => Has f' (P ++ [j]) (keyFrom k H (model N tb) b (releases given))
      fun j => (keyFrom k H (model N tb) b (releases given) j).bind (shareFrom H (tb.d, label) b j) ⦄ := by
  unfold look
  have big := usize_big
  have hN := hg.small
  have hj := j.2
  obtain ⟨l1, l2, l3⟩ := hf.le
  step with key_from_spec tb given i j s b z hg hr hi hb hs as ⟨o, ho⟩
  cases o with
  | none => exact WP.spec_ok _ |>.2 (hf.skip ho.symm (by simp only [← ho]; rfl))
  | some κ =>
    simp only []
    step with share_from_spec tb label head i j s κ b z hr hl hi hb hs hh as ⟨o1, ho1⟩
    cases o1 with
    | none =>
      simp only []
      step as ⟨n, hn⟩
      exact hf.fail (by rw [← ho]; rfl) (by simp only [← ho]; exact ho1) rfl rfl hn
    | some a =>
      obtain ⟨y, hy, ha⟩ := ho1
      simp only []
      step as ⟨p, hp⟩
      step as ⟨v, hv⟩
      step as ⟨v1, hv1⟩
      exact hf.good (by simp only [← ho]; exact hy) ha (hi ▸ hp) hv hv1 rfl

theorem find_spec (tb : table.Table) (label) (head : Head) (given) (sl : Slice Slot) (b : Message N)
    (hg : Good N tb) (hr : Runs X tb.cx k H) (hl : Short label) (hb : ∀ j, (b.1 j).isSome = ((model N tb).entry j).isSome)
    (hs : List.Forall₂ Is sl.val ((List.ofFn b.1).filterMap id)) (hh : b.2 = (head.w, head.v)) :
    find tb label head given sl ⦃ f => Has f (List.finRange N) (keyFrom k H (model N tb) b (releases given))
      fun j => (keyFrom k H (model N tb) b (releases given) j).bind (shareFrom H (tb.d, label) b j) ⦄ := by
  unfold find find_loop
  have big := usize_big
  have hN := hg.small
  have hsz := hg.size
  have hn : (alloc.vec.Vec.len tb.entry).val = N := by simp [hg.size]
  refine index_loop _ (fun n (st : Found × Usize) => Has st.1 ((List.finRange N).take n) (keyFrom k H (model N tb) b (releases given))
      (fun j => (keyFrom k H (model N tb) b (releases given) j).bind (shareFrom H (tb.d, label) b j)) ∧
      st.2.val = (((List.ofFn b.1).take n).filterMap id).length) _ _ _ _ (by simp) (by simp [Has, nats]) ?_ ?_
  · rintro j it it' ⟨f, i⟩ hj e ⟨h1, h2⟩
    rw [hn] at hj
    simp only [find_loop.body, e, bind_tc_ok]
    step as ⟨o, ho⟩
    have t1 : (List.finRange N).take (j.val + 1) = (List.finRange N).take j.val ++ [⟨j.val, hj⟩] := by
      rw [List.take_add_one]; simp [hj]
    have t2 : (List.ofFn b.1).take (j.val + 1) = (List.ofFn b.1).take j.val ++ [b.1 ⟨j.val, hj⟩] := by
      rw [List.take_add_one, List.getElem?_ofFn]; simp [hj]
    have he : (b.1 ⟨j.val, hj⟩).isSome = o.isSome := by
      rw [hb]; simp only [model, entries, Option.isSome_map]; rw [ho]; simp_lists
    have li : i.val ≤ j.val := h2.trans_le ((List.length_filterMap_le _ _).trans (List.length_take_le _ _))
    cases hz : b.1 ⟨j.val, hj⟩ with
    | none =>
      rw [hz] at he
      erw [if_neg (show ¬ o.isSome = true by rw [← he]; simp)]
      refine WP.spec_ok _ |>.2 ⟨_, rfl, ?_, by simp [t2, hz, List.filterMap_append]; simpa using h2⟩
      have : keyFrom k H (model N tb) b (releases given) ⟨j.val, hj⟩ = none := by
        simp [keyFrom, hz]
      exact t1 ▸ h1.skip this (by simp only [this]; rfl)
    | some z =>
      rw [hz] at he
      erw [if_pos (show o.isSome = true from he.symm)]
      have split : (List.ofFn b.1).filterMap id = ((List.ofFn b.1).take j.val).filterMap id ++
          z :: ((List.ofFn b.1).drop (j.val + 1)).filterMap id := by
        conv_lhs => rw [← List.take_append_drop (j.val + 1) (List.ofFn b.1), t2, hz]
        simp [List.filterMap_append]
      have l1 : i.val < sl.val.length := by rw [hs.length_eq, split, List.length_append, ← h2]; simp
      step as ⟨s, hs'⟩
      have : Is s z := by
        have := List.forall₂_iff_get.1 hs |>.2 i.val l1 (hs.length_eq ▸ l1)
        simp only [List.get_eq_getElem, split] at this
        rw [List.getElem_append_right (by exact h2.ge)] at this
        simp only [← show i.val = _ from h2, Nat.sub_self, List.getElem_cons_zero] at this
        rw [hs']; exact this
      step with look_spec f tb label head given j ⟨j.val, hj⟩ s b z _ hg hr hl rfl hz this hh (by simp; omega) h1 as ⟨f', hf'⟩
      step as ⟨i', hi'⟩
      exact ⟨_, rfl, t1 ▸ hf', by simp [t2, hz, List.filterMap_append, hi']; simpa using h2⟩
  · rintro it it' ⟨f, i⟩ e ⟨h1, _⟩
    simp only [find_loop.body, e, bind_tc_ok]
    rw [hn, List.take_of_length_le (by simp)] at h1
    exact WP.spec_ok _ |>.2 ⟨_, rfl, h1⟩

theorem length_filter (p : Fin N → Prop) [DecidablePred p] : ((List.finRange N).filter fun j => p j).length = #{j | p j} := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
  congr 1; ext j; simp

theorem reading_eq (r : Reading) : Reading.Insts.CoreCmpPartialEqReading.eq r .Deciding = ok (r matches .Deciding) := by
  cases r <;> simp [Reading.Insts.CoreCmpPartialEqReading.eq, read_discriminant, Reading.read_discriminant]

theorem reads : Reads k H := by
  intro tb label given x reading hg hr hlab
  unfold «open»
  have big := usize_big
  have hN := hg.small
  have hs := slots_le hg
  have hle := hg.le
  step with parse_spec tb x hg as ⟨o, ho⟩
  cases o with
  | none => exact WP.spec_ok _ |>.2 ⟨fun b hb => absurd ⟨b, hb⟩ ho, fun _ => rfl⟩
  | some p =>
    obtain ⟨sl, head⟩ := p
    obtain ⟨b, hb, hh, hl⟩ := ho
    refine WP.spec_mono (P₀ := fun v => verdict v =
      read point k H (model N tb) (tb.d, label) b (releases given) (reading matches .Deciding)) ?_
      fun v hv => ⟨fun b' hb' => shows_unique hg hb hb' ▸ hv, fun h => absurd ⟨b, hb⟩ h⟩
    simp only []
    step with find_spec tb label head given sl.deref b hg hr hlab hb.2 (by simpa using hl) hh as ⟨f, hf⟩
    obtain ⟨l1, l2, l3⟩ := hf.le
    obtain ⟨h1, h2, h3⟩ := hf
    unfold Seed.OwnKeys.read judge
    simp only []
    generalize keyFrom k H (model N tb) b (releases given) = κ at *
    generalize hy : (fun j => (κ j).bind (shareFrom H (tb.d, label) b j)) = y at *
    have hy' : ∀ j, (κ j).bind (shareFrom H (tb.d, label) b j) = y j := congrFun hy
    simp only [hy'] at *
    rw [if_neg (show ¬ ∃ j, _ from fun ⟨j, h⟩ => h (hb.2 j))]
    have lx : f.x.val.length = ((List.finRange N).filter fun j => (y j).isSome).length := by
      simpa using congrArg List.length h1
    have c1 : f.x.val.length = #{j | (y j).isSome} := by
      rw [lx, ← length_filter]; simp
    have c2 : f.failed.val = #{j | (κ j).isSome ∧ y j = none} := h3.trans (length_filter _)
    have mt : (model N tb).t = tb.t.val := rfl
    rw [List.length_finRange] at l1 l3
    split
    · rename_i h
      simp only [nums] at h
      rw [if_pos (show (model N tb).t ≤ #{j | (y j).isSome} by omega)]
      have hpos := hg.pos
      let G := (List.finRange N).filter fun j => (y j).isSome
      let g : ℕ → Fin N := fun i => G.getD i ⟨0, by omega⟩
      have hG : ∀ i (h : i < G.length), g i = G[i] := fun i h => by simp [g, h]
      have hx : ∀ i < tb.t.val, f.x.val[i]!.val = (g i).val + 1 := fun i hi => by
        have := congrArg (·[i]?) h1
        have l : i < G.length := by simp only [G]; omega
        rw [hG i l, getElem!_pos f.x.val i (by omega)]
        simpa [nats, show i < f.x.val.length by omega, show i < ((List.finRange N).filter fun j => (y j).isSome).length from l]
          using this
      step with at_zero_spec tb.t f.x.deref f.y.deref (fun i => (y (g i)).getD 0) (by simpa using h) (by simp; omega)
        (fun i hi => by have := (g i).2; simp only [deref_val, hx i hi]; omega)
        (fun i hi => by
          have l : i < G.length := by simp only [G]; omega
          have := List.forall₂_iff_get.1 h2 |>.2 i (by omega) (by simpa using l)
          rw [deref_val, getElem!_pos f.y.val i (by omega), hG i l]
          simpa using this) as ⟨s, hs⟩
      have e : atZero point (lowest (model N tb).t (univ.filter fun j => (y j).isSome)) (fun j => (y j).getD 0) =
          ∑ j ∈ range tb.t.val, (∏ i ∈ (range tb.t.val).erase j, (f.x.deref.val[i]!.val : ZMod 3329) /
            ((f.x.deref.val[i]!.val : ZMod 3329) - (f.x.deref.val[j]!.val : ZMod 3329))) • (y (g j)).getD 0 := by
        rw [mt, atZero_list (fun j => (y j).isSome) _ point _ g (by omega) hG]
        refine sum_congr rfl fun j hj => ?_
        congr 1
        refine prod_congr rfl fun i hi => ?_
        simp only [deref_val, hx j (mem_range.1 hj), hx i (mem_range.1 (mem_of_mem_erase hi)), point]
      rw [← e] at hs
      generalize atZero point (lowest (model N tb).t (univ.filter fun j => (y j).isSome)) (fun j => (y j).getD 0) = σ at *
      step with mask_spec hr σ as ⟨p, v, hp, hv⟩
      step as ⟨M, hM⟩
      have eM : b.2.1 - (H.mask ((tb.d, label), σ)).1 = M := by rw [hh, hM, hp, sub_eq_add_neg]; rfl
      step with seal_with_spec tb label s σ M hg hr hlab hs as ⟨out, hout⟩
      step as ⟨c, hc⟩
      have iff : out.val = x.val ↔ sealWith point k H (model N tb) (tb.d, label) σ M = b :=
        ⟨fun e => shows_unique hg ⟨e ▸ hout, fun j => by simp [sealWith]⟩ hb,
          fun e => bytes_inj.1 (by rw [hout, e, hb.1])⟩
      rw [eM]
      split
      · rename_i h; rw [if_pos (iff.1 (by simpa [hc] using h))]; simp [verdict]
      · rename_i h; rw [if_neg fun e => h (by simpa [hc] using iff.2 e)]; simp [verdict]
    · rename_i h
      simp only [nums] at h
      rw [if_neg (show ¬ (model N tb).t ≤ #{j | (y j).isSome} by omega)]
      step as ⟨i, hi⟩
      have c3 := hg.slots
      have c4 : (univ.filter fun j => (κ j).isSome ∧ y j = none).Nonempty ↔ 0 < f.failed.val := by rw [c2, card_pos]
      split
      · rename_i h
        simp only [nums] at h
        rw [if_pos (.inl (by omega))]; simp [verdict]
      · rename_i h
        simp only [nums] at h
        have c5 : ¬ #{j | ((model N tb).entry j).isSome} < #{j | (κ j).isSome ∧ y j = none} + (model N tb).t := by omega
        simp only [c5, false_or, c4]
        rw [reading_eq, bind_tc_ok]
        cases reading
        · simp [verdict]
        · simp only [if_true, true_and]
          split <;> rename_i h <;> simp only [nums] at h <;> simp [verdict, h]
end Refine.OwnKeys
