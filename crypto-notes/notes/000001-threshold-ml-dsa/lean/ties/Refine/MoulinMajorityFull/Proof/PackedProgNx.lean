import Refine.MoulinMajorityFull.Proof.PackedProgMixed
open Common MoulinMajority.Check MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c : packed.program.Packed}

theorem scan_range {β : Type} (body : core.ops.range.Range Usize → Result (ControlFlow (core.ops.range.Range Usize) β))
    (n : ℕ) (post : β → Prop) (it : core.ops.range.Range Usize) (hn : it.end.val = n) (hle : it.start.val ≤ n)
    (hs : ∀ (i : Usize) it it', i.val < n → Loop.next it = ok (some i, it') → body it ⦃ r => r = .cont it' ⦄)
    (hd : ∀ it, Loop.next it = ok (none, it) → body it ⦃ r => ∃ y, r = .done y ∧ post y ⦄) : loop body it ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => n - x.start.val) (fun x => x.end.val = n ∧ x.start.val ≤ n) _ _ _ ?_ ⟨hn, hle⟩
  rintro it ⟨h1, h2⟩
  by_cases hi : it.start.val < n
  · obtain ⟨⟨o, it'⟩, e, rfl, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec it (by omega))
    refine spec_mono (hs _ it it' hi e) ?_
    rintro _ rfl
    exact ⟨⟨by rw [← h1, ← e2], by rw [e1]; omega⟩, by rw [e1]; omega⟩
  · obtain ⟨⟨o, it'⟩, e, rfl, rfl⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    refine spec_mono (hd _ e) ?_
    rintro _ ⟨y, rfl, h⟩
    exact h

theorem nx_spec (h : Is c t seat keeps V vq cov γ n mw ms) {x y : program.Wires} {vx vy : Wv}
    (hx : IsW c.wide x vx) (hy : IsW c.wide y vy) (at' : Slice U32)
    (hat : (at'.val.map (·.val)).Nodup ∧ ∀ a ∈ at'.val, Packed.width t * mixing t ≤ a.val ∧
      a.val < Packed.width t * mixing t + 11 * polysPerUnit t * t.candidates ∧ a.val ∉ namedCovers c)
    (pre : mw.PreShowProducts vx vy none at'.val.length ∧ 0 < at'.val.length ∧ c.outs.val.length + 1 < Usize.size ∧
      mw.count + at'.val.length < 2 ^ 31 ∧ mw.products + vx.len < 2 ^ 32) :
    c.nx (Array.make 2#usize [x, y]) at' ⦃ r =>
      Is r.2 t seat keeps V vq cov γ n (mw.showProducts vx vy none at'.val.length).2 ms ∧ Ext c.wide r.2.wide ∧
      mw.Grows (mw.showProducts vx vy none at'.val.length).2 0 ∧ Same c r.2 ∧ r.2.outs.val.length = c.outs.val.length + 1 ∧
      AddsRecord c r.2 at'.val.length ∧ NamesOne c r.2 mw.count .Nx (at'.val.map (·.val)) ∧
      (r.2.named.val.getLast?.bind fun e => outNumber e.2.2) = some c.outs.val.length ∧
      r.1.1.val = c.outs.val.length ∧ r.1.2.val = mw.count ⦄ := by
  have ub : (2 : ℕ) ^ 31 ≤ Usize.max := by scalar_tac
  have hL := h.layout
  have hR := room_of_ok h.okT
  have hz := sized h.okT
  obtain ⟨hpp, hlen0, houts, hcnt, hprod⟩ := pre
  have hR1 := hR.1
  simp only [coverCount] at hR1
  have hcov : coverDealings t ≤ 2 ^ 21 := hz.counts.2.2.2.2.2.1
  have hw128 : Packed.width t ≤ 128 := by have := hz.sizes.2.2.2.2.1; unfold Packed.width; omega
  have hmt : mixing t + tied t ≤ coverDealings t := by unfold coverDealings; omega
  have hWmt : Packed.width t * (mixing t + tied t) ≤ 128 * 2 ^ 21 := Nat.mul_le_mul hw128 (hmt.trans hcov)
  have hWm : Packed.width t * mixing t ≤ Packed.width t * (mixing t + tied t) := Nat.mul_le_mul_left _ (by omega)
  have hcx : 11 * polysPerUnit t * t.candidates < 2 ^ 20 := by
    obtain ⟨hu1, hu2, -, -, -, -, hu7⟩ := hz.units
    have hk2 := hz.sizes.2.1
    have : polysPerUnit t < 256 := by nlinarith
    nlinarith
  have hw0 : 0 < Packed.width t := by
    have := hz.sizes; unfold Packed.width; unfold deg at this; omega
  have htl : 11 * polysPerUnit t * t.candidates ≤ Packed.width t * tied t := by
    have hle := le_per_mul (11 * polysPerUnit t * t.candidates + 242 * attemptGroups t) (Packed.width t) hw0
    have e : tied t = ceilDiv (11 * polysPerUnit t * t.candidates + 242 * attemptGroups t) (Packed.width t) := rfl
    have h2 : 11 * polysPerUnit t * t.candidates + 242 * attemptGroups t ≤ Packed.width t * tied t := by
      rw [e]; exact hle
    omega
  have hWmt' : Packed.width t * (mixing t + tied t) = Packed.width t * mixing t + Packed.width t * tied t := by ring
  have hcast : ∀ u : U32, (UScalar.cast UScalarTy.Usize u).val = u.val := fun u => by
    rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
    have hb : u.val < 2 ^ 32 := by scalar_tac
    exact lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by
      simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with e | e <;> omega))
  unfold packed.program.Packed.nx packed.program.Packed.nx_loop
  refine spec_bind (scan_range _ at'.val.length _ _ (by simp [Slice.len]) (Nat.zero_le _) ?_ ?_) (fun y hy => hy)
  · intro i it it' hi e
    simp only [packed.program.Packed.nx_loop.body, e, bind_tc_ok]
    obtain ⟨h1, h2, -⟩ := hat.2 _ (List.getElem_mem hi)
    unfold packed.program.Layout.mixing_values packed.program.Layout.first_tie
    step*
    · rw [hL.width, hL.mixing]; omega
    · show number.val ≥ i2.val
      rw [i2_post, hL.width, hL.mixing, number_post, hcast, i1_post]; exact h1
    · rw [x_post, hL.width, hL.mixing, hL.cx]; omega
    · show number.val < i3.val
      rw [i3_post, x_post, hL.width, hL.mixing, hL.cx, number_post, hcast, i1_post]; exact h2
  · intro it e
    simp only [packed.program.Packed.nx_loop.body, e, bind_tc_ok]
    have hfree : ∀ x ∈ at'.val, servedBit c x.val = false := by
      intro x hx
      have ⟨h1, h2, h3⟩ := hat.2 x hx
      rw [h.served.2 x.val (by omega)]
      simpa [namedCovers] using h3
    step with serve_once_spec hL hR at' h.served.1 (fun x hx => by have := hat.2 x hx; omega) hat.1 hfree
      as ⟨c1, hc1, hc1l, hc1b⟩
    have hw1 : c1.wide = c.wide := by rw [hc1]
    rw [hw1]
    have hcl : (Slice.len at').val = at'.val.length := by simp [Slice.len]
    have ha2 : ([x, y] : List program.Wires).length = (2#usize).val := by simp
    step with Prog.show_products_spec h.wide.1 (Array.make 2#usize [x, y] ha2) (d := x) none none (Slice.len at')
      (by exact hx) (by exact hy) (Option.Rel.none) (by rw [hcl]; exact hpp) (by rw [hcl]; omega)
      as ⟨places, p, hp1, hp2, hp3, hp4⟩
    step with Prog.Vec.Wires.dealt_spec c.wide ⟨0#usize, 0#usize⟩ (by simp) (by simp) as ⟨z, hzw⟩
    step as ⟨v, hv⟩
    step with to_vec32_spec as ⟨v1, hv1⟩
    have hnm1 : c1.named = c.named := by rw [hc1]
    have hnl : c.named.val.length ≤ mw.count := by
      have hnd : (c.named.val.map (·.1.val)).Nodup := h.named.2.1.nodup
      have hsub : (c.named.val.map (·.1.val)).toFinset ⊆ Finset.range mw.count := by
        intro x hx
        simp only [List.mem_toFinset, List.mem_map] at hx
        obtain ⟨e, he, rfl⟩ := hx
        have := h.inWide e he
        simp only [Finset.mem_range]; omega
      have := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnd, List.length_map, Finset.card_range] at this
      exact this
    step as ⟨v2, hv2⟩
    refine ⟨_, rfl, ?_⟩
    refine (spec_ok _).2 ?_
    dsimp only
    have hcl' : (Slice.len at').val = at'.val.length := hcl
    rw [hcl'] at hp1 hp2 hp4
    have hpf : (mw.showProducts vx vy none at'.val.length).1 = (mw.count, mw.count + at'.val.length) := Prog.showProducts_fst _ _ _ _ _
    have hpl0 : places.start.val = mw.count := by
      have := hp2; rw [hpf] at this; simp only [Prog.Places] at this; exact this.1
    have hf0 := h.wide.2.1
    have hper : (if at'.val.length = 0 then 0 else vx.len / at'.val.length) * at'.val.length ≤ vx.len := by
      rw [if_neg (by omega)]; exact Nat.div_mul_le_self _ _
    have hM1f : (mw.showProducts vx vy none at'.val.length).2.Fine (ptsW t V) := claim_fine' hf0 hpp.2.2.2.1.1 hpp.2.2.2.1.2.1 hpp.2.2.2.1.2.2.1
      (by rw [Nat.mul_comm] at hper ⊢; exact hper) (by rw [← hpp.1]; rw [Nat.mul_comm] at hper ⊢; exact hper) (.inl rfl) _ _
    have hg : mw.Grows (mw.showProducts vx vy none at'.val.length).2 0 := Prog.claim_grows mw _ _ _ _ _ _ _
    have hpos : ∀ r ∈ p.claims.val, 0 < r.len.val := hp3.2.2.2 h.records.1
    have hlanded : p.received = c.wide.received := landed_of h.wide.1 hp1 hp3.2.2.1 hpos hg.same.2.2.2.1
    have hforms := hp4 (c.wide.claims.val.map fun r => (r.len.val, r.per.val)) c.wide.received.val ⟨rfl, rfl⟩
    obtain ⟨rl, hrl, hrlen⟩ : ∃ r, p.claims.val = c.wide.claims.val ++ [r] ∧ r.len.val = at'.val.length := by
      obtain ⟨hf1, -⟩ := hforms
      rw [Prog.addForm, if_neg (by omega)] at hf1
      obtain ⟨e, he⟩ := hp3.2.2.1
      rw [← he]
      rw [← he, List.map_append] at hf1
      have := List.append_cancel_left hf1
      cases e with
      | nil => simp at this
      | cons r e =>
        cases e with
        | cons r2 e => simp at this
        | nil => simp at this; exact ⟨r, rfl, this.1⟩
    have e0 : wv z = ⟨0, 0, 1, 0⟩ := by simpa [Wv.run] using hzw.1.symm
    have hzl : z.len.val = 0 := by have := congrArg Wv.len e0; simpa [wv] using this
    have hzli : z.listed.val = 0 := by have := congrArg Wv.listed e0; simpa [wv] using this
    have hou1 : c1.outs = c.outs := by rw [hc1]
    have hsum1 : c1.summed = c.summed := by rw [hc1]
    have hnx1 : c1.next = c.next := by rw [hc1]
    have hrd1 : c1.reads = c.reads := by rw [hc1]
    have hsh1 : c1.reveals = c.reveals := by rw [hc1]
    have hop1 : c1.outputs = c.outputs := by rw [hc1]
    have hly1 : c1.layout = c.layout := by rw [hc1]
    have hti1 : c1.ties = c.ties := by rw [hc1]
    have hol : c1.outs.len.val = c.outs.val.length := by rw [hou1]; simp
    refine ⟨Is.addNamed h (e := (places.start, { kind := .Nx, covers := v1 }, .Kept c1.outs.len)) ?_ hg hM1f, hp3, hg,
      ⟨hly1, hsum1, hnx1, hrd1, hsh1, hop1⟩, by simp [hv, hou1], ⟨rl, hrl, hrlen, hlanded⟩, ⟨?_, ?_⟩, ?_, hol, hpl0⟩
    · have hpre3 : c.wide.claims.val <+: p.claims.val := hp3.2.2.1
      refine ⟨⟨hp1, hg.claims⟩, ⟨hpre3, hlanded, hpos⟩, ⟨hpl0, ?_, ?_⟩, ⟨?_, trivial⟩, ⟨?_, fun x hx => ?_⟩,
        ⟨hc1l, fun x => ?_⟩, .inr ⟨?_, z, ?_, hzl, hzli⟩, ?_, ?_, ?_, ?_, hp3, fun mm hmm => by cases hmm⟩
      · simp [hv1]; omega
      · have : (mw.showProducts vx vy none at'.val.length).2.count = mw.count + at'.val.length := by
          simp [Prog.showProducts, Prog.claim, Prog.count]
        rw [this]; simp [hv1]
      · simp
      · simpa [hv1] using hat.1
      · rw [hv1] at hx
        obtain ⟨h1, h2, h3⟩ := hat.2 x hx
        exact ⟨by omega, h3⟩
      · show servedBit c1 x = _
        rw [hc1b, hv1]
      · simp [outNumber, hol]
      · show v.val = _; rw [hv, hou1]
      · simp [hti1]
      · show v2.val = _; rw [hv2, hnm1]
      · intro y hy h1 h2
        rw [hv1] at hy
        have := (hat.2 y hy).2.1
        omega
      · rw [hc1]
    · show (v2.val.map _) = _
      rw [hv2, hnm1]; simp [hpl0, hv1]
    · show c.named.val <+: v2.val
      rw [hv2, hnm1]; exact List.prefix_append _ _
    · rw [hv2]; simp [outNumber, hol]

end Refine.MoulinMajorityFull.Packed
