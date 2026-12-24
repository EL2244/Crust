import Refine.MoulinMajorityFull.Proof.PackedProgNameOne
import Refine.MoulinMajorityFull.Proof.PackedProgServe
import Refine.MoulinMajorityFull.Proof.PackedProgWent
import Refine.MoulinMajorityFull.Proof.ProgramPackedCalls
open Common Moulin MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c : packed.program.Packed}

theorem to_vec32_spec (s : Slice U32) : alloc.slice.Slice.to_vec core.clone.CloneU32 s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU32 s fun _ _ => rfl)
  rw [e]; simp only [spec_ok]; rfl

theorem mixed_masks (L : packed.program.Layout) (hL : LayoutIs L t) (hR : Room t) (at' : Slice U32) (first : Usize)
    (hf : first.val = (count t false).1 - rest t false)
    (hat : ∀ a ∈ at'.val, a.val < Packed.width t * mixing t) (masks : alloc.vec.Vec program.Wire) (hm : masks.val = []) :
    packed.program.Packed.mixed_loop { start := 0#usize, «end» := Slice.len at' } L.k L.attempts L.width L.mixing L.tied L.cx
      L.covers L.plain L.kept L.signs at' first masks ⦃ r => r.val.map (·.val) = maskWires t (at'.val.map (·.val)) ⦄ := by
  have ub : (2 : ℕ) ^ 31 ≤ Usize.max := by scalar_tac
  have hR1 := hR.1
  simp only [coverCount] at hR1
  have hWm : Packed.width t * mixing t ≤ Packed.width t * (mixing t + tied t) := Nat.mul_le_mul_left _ (by omega)
  have hrest : rest t false ≤ (count t false).1 := by simp only [count, Bool.false_eq_true, if_false]; omega
  have hcast : ∀ u : U32, (UScalar.cast UScalarTy.Usize u).val = u.val := fun u => by
    rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
    have hb : u.val < 2 ^ 32 := by scalar_tac
    exact lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by
      simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with e | e <;> omega))
  have hmix : rest t false = Packed.width t * mixing t := by simp [rest]
  unfold packed.program.Packed.mixed_loop
  refine Loop.range_loop _ at'.val.length (fun j w => w.val.length = j ∧
      w.val.map (·.val) = maskWires t ((at'.val.take j).map (·.val))) _ _ _
    (by simp) (Nat.zero_le _) (by simp [hm, maskWires]) ?_ ?_
  · rintro i it it' w hi e ⟨hl, hI⟩
    dsimp only
    simp only [packed.program.Packed.mixed_loop.body, e, bind_tc_ok]
    have hmem : at'.val[i.val] ∈ at'.val := List.getElem_mem hi
    have ha := hat _ hmem
    unfold packed.program.Layout.mixing_values
    step*
    · rw [hL.width, hL.mixing]; omega
    · show i12.val < i13.val
      rw [i13_post, hL.width, hL.mixing, i12_post, hcast, i11_post]; exact ha
    · have hv : i16.val = (count t false).1 - rest t false + at'.val[i.val].val := by
        rw [i16_post, hf, i15_post, hcast, i14_post]
      have h32 : i17.val = i16.val := by
        rw [i17_post, UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; simp [UScalarTy.numBits]; omega
      refine ⟨masks1, rfl, by simp [masks1_post, hl], ?_⟩
      rw [masks1_post, List.map_append, hI, List.take_add_one, List.getElem?_eq_getElem hi]
      simp only [maskWires, List.map_map, List.map_append, List.map_cons, List.map_nil, h32, hv]
      simp
  · rintro it w e ⟨hl, hI⟩
    dsimp only
    simp only [packed.program.Packed.mixed_loop.body, e, bind_tc_ok]
    rw [List.take_length] at hI
    exact ⟨w, rfl, hI⟩

theorem claim_fine' {pts : Bool → ℕ → Fp} {m : Prog} {x y v : Wv} {n per : ℕ} (h : m.Fine pts) (hx : m.Made x)
    (hy : m.Made y) (hv : m.Made v) (hxl : per * n ≤ x.len) (hyl : per * n ≤ y.len) (hvl : v.len = 0 ∨ n ≤ v.len) (less mk) :
    (m.claim x y v n per less mk).2.Fine pts := by
  refine { h with claims := fun c hc => ?_, shown := h.shown.trans (by simp [Prog.claim, Prog.count]) }
  rcases List.mem_append.1 hc with hc | hc
  · exact h.claims c hc
  · simp only [List.mem_map, List.mem_range] at hc
    obtain ⟨k, hk, rfl⟩ := hc
    refine ⟨fun p hp => ?_, fun w hw => ?_⟩
    · simp only [List.mem_map, List.mem_range] at hp
      obtain ⟨j, hj, rfl⟩ := hp
      have := Prog.block_lt hk hj
      exact ⟨hx _ (by omega), hy _ (by omega)⟩
    · split_ifs at hw with hv0
      · cases hw
      · cases hw; exact hv _ (by omega)
theorem claims_eq_of {l l' : List program.Claims} (hp : l <+: l') (hpos : ∀ r ∈ l', 0 < r.len.val)
    (hs : (l'.map (·.len.val)).sum = (l.map (·.len.val)).sum) : l' = l := by
  obtain ⟨e, rfl⟩ := hp
  cases e with
  | nil => simp
  | cons r e =>
    have := hpos r (by simp)
    simp [List.sum_append] at hs; omega

theorem mixed_spec (h : Is c t seat keeps V vq cov γ n mw ms) {x y : program.Wires} {vx vy : Wv}
    (hx : IsW c.wide x vx) (hy : IsW c.wide y vy) (at' : Slice U32)
    (hat : (at'.val.map (·.val)).Nodup ∧ ∀ a ∈ at'.val, a.val < Packed.width t * mixing t ∧ a.val ∉ namedCovers c)
    (pre : mw.PreShowProducts vx vy none at'.val.length ∧ 0 < at'.val.length ∧ mw.Fits (3 * at'.val.length) ∧
      mw.count + at'.val.length < 2 ^ 31 ∧ mw.products + vx.len < 2 ^ 32) :
    c.mixed (Array.make 2#usize [x, y]) at' ⦃ r =>
      let p := mw.showProducts vx vy none at'.val.length
      let l := p.2.list (maskWires t (at'.val.map (·.val)))
      let u := l.2.unmasked l.1 p.1
      Is r.2 t seat keeps V vq cov γ n u.2 ms ∧ IsW r.2.wide r.1 u.1 ∧ Ext c.wide r.2.wide ∧ mw.Grows u.2 (3 * at'.val.length) ∧
      Same c r.2 ∧ r.2.outs = c.outs ∧ AddsRecord c r.2 at'.val.length ∧ NamesOne c r.2 mw.count .Mixed (at'.val.map (·.val)) ∧
      u.2.Has u.1 at'.val.length fun ys j => V false ((at'.val.getD j 0#u32).val) + ys (mw.count + j) ⦄ := by
  have ub : (2 : ℕ) ^ 31 ≤ Usize.max := by scalar_tac
  have hL := h.layout
  have hR := room_of_ok h.okT
  obtain ⟨hpp, hlen0, hfits, hcnt, hprod⟩ := pre
  have hR1 := hR.1
  simp only [coverCount] at hR1
  have hWm : Packed.width t * mixing t ≤ Packed.width t * (mixing t + tied t) := Nat.mul_le_mul_left _ (by omega)
  have hfree : ∀ x ∈ at'.val, servedBit c x.val = false := by
    intro x hx
    rw [h.served.2 x.val (lt_of_lt_of_le (hat.2 x hx).1 hWm)]
    simpa [namedCovers] using (hat.2 x hx).2
  unfold packed.program.Packed.mixed
  step with serve_once_spec hL hR at' h.served.1 (fun x hx => lt_of_lt_of_le (hat.2 x hx).1 hWm) hat.1 hfree
    as ⟨c1, hc1, hc1l, hc1b⟩
  have hw1 : c1.wide = c.wide := by rw [hc1]
  have hl1 : c1.layout = c.layout := by rw [hc1]
  rw [hw1, hl1]
  have hcl : (Slice.len at').val = at'.val.length := by simp [Slice.len]
  have ha2 : ([x, y] : List program.Wires).length = (2#usize).val := by simp
  step with Prog.show_products_spec h.wide.1 (Array.make 2#usize [x, y] ha2) (d := x) none none (Slice.len at')
    (by exact hx) (by exact hy) (Option.Rel.none) (by rw [hcl]; exact hpp) (by rw [hcl]; omega)
    as ⟨places, p, hp1, hp2, hp3, hp4⟩
  unfold packed.program.Layout.mixing_values
  have hrw : rest t false = Packed.width t * mixing t := by simp [rest]
  have hc0 : (count t false).1 = rest t false + start t 11 + 24 := by simp [count]
  have hmv : Packed.width t * mixing t ≤ (count t false).1 := by omega
  step as ⟨i1, hi1⟩
  · rw [hL.width, hL.mixing]; omega
  step as ⟨first, hfirst⟩
  · rw [hi1, hL.plain, hL.width, hL.mixing]; exact hmv
  have hf : first.val = (count t false).1 - rest t false := by
    rw [hfirst, hi1, hL.plain, hL.width, hL.mixing, hrw]
  step with mixed_masks c.layout hL hR at' first hf (fun a ha => (hat.2 a ha).1) (alloc.vec.Vec.with_capacity U32 (Slice.len at')) (by simp [alloc.vec.Vec.with_capacity])
    as ⟨masks1, hm1⟩
  have hpl0 : places.start.val = mw.count := by
    have := hp2; simp only [Prog.Places, Prog.showProducts_fst] at this; exact this.1
  have hdm : (alloc.vec.Vec.deref masks1).val.map (·.val) = maskWires t (at'.val.map (·.val)) := by
    simpa [alloc.vec.Vec.deref] using hm1
  have hlistpre : (mw.showProducts vx vy none at'.len.val).2.PreList ((alloc.vec.Vec.deref masks1).val.map (·.val)) := by
    rw [hdm]
    have hl : (mw.showProducts vx vy none at'.len.val).2.lists = mw.lists := rfl
    simp only [Prog.PreList, hl, maskWires, List.length_map]
    have := hfits.2; rw [hcl] at *; omega
  step with Prog.list_spec hp1 (alloc.vec.Vec.deref masks1) hlistpre as ⟨masks2, p1, hl1, hl2, hl3⟩
  step with to_vec32_spec as ⟨v, hv⟩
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
  have hn1 : c1.named = c.named := by rw [hc1]
  step as ⟨v1, hv1⟩
  set L := maskWires t (at'.val.map (·.val)) with hLdef
  set M1 := (mw.showProducts vx vy none at'.val.length).2 with hM1
  set M2 := (M1.list L).2 with hM2
  have hcl' : at'.len.val = at'.val.length := hcl
  rw [hcl'] at hp1 hp2 hp4 hl1 hl2
  rw [hdm] at hl1 hl2
  have hf0 := h.wide.2.1
  have hLlen : L.length = at'.val.length := by simp [hLdef, maskWires]
  have hplain : ∀ j < at'.val.length, L.getD j 0 < (count t false).1 ∧
      (count t false).1 - rest t false ≤ L.getD j 0 ∧
      L.getD j 0 - ((count t false).1 - rest t false) = (at'.val.getD j 0#u32).val := by
    intro j hj
    have ha := (hat.2 _ (List.getElem_mem hj)).1
    simp [hLdef, maskWires, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    omega
  have hone : mw.one = (count t false).1 := by simp [Prog.one, h.dealt.1, h.dealt.2.1]
  have hper : (if at'.val.length = 0 then 0 else vx.len / at'.val.length) * at'.val.length ≤ vx.len := by
    rw [if_neg (by omega)]; exact Nat.div_mul_le_self _ _
  have hM1f : M1.Fine (ptsW t V) := claim_fine' hf0 hpp.2.2.2.1.1 hpp.2.2.2.1.2.1 hpp.2.2.2.1.2.2.1
    (by rw [Nat.mul_comm] at hper ⊢; exact hper) (by rw [← hpp.1]; rw [Nat.mul_comm] at hper ⊢; exact hper) (.inl rfl) _ _
  have hadd := Prog.list_adds hM1f L
  rw [hLlen] at hadd
  have hmaskHas : M2.Has (M1.list L).1 at'.val.length fun _ j => V false (at'.val.getD j 0#u32).val := by
    refine Prog.list_has hLlen fun j hj => ?_
    obtain ⟨h1, h2, h3⟩ := hplain j hj
    have hw1 : M1.one = mw.one := rfl
    refine ⟨by have := hM1f.one; rw [hw1, hone] at this; omega, fun ys => ?_⟩
    rw [(hM1f.dealt _ (by rw [hw1, hone]; omega)).2 ys]
    simp only [Prog.dealtVal, show M1.dealt = mw.dealt from rfl, h.dealt.1, h.dealt.2.1, ptsW]
    rw [if_pos h1, if_neg (by simp), lastFirst, if_neg (by omega), h3]
  obtain ⟨hadd2, hhas2⟩ := Prog.unmasked_calls hadd.fine hmaskHas (mw.count, mw.count + at'.val.length)
  have hM2c : M2.count = mw.count + at'.val.length := by simp [hM2, hM1, Prog.list, Prog.showProducts, Prog.claim, Prog.count]
  have hM2w : M2.wires = mw.wires := rfl
  have hpre2 : M2.PreLanes [((M1.list L).1, .one), (Wv.rep M2.one ((M1.list L).1).len, .shown places.start.val)] := by
    have hlv : ((M1.list L).1).len = at'.val.length := by simp [Prog.list, hLlen]
    have hmade := hmaskHas.made
    have hone2 := hadd.fine.one
    refine ⟨by simp, ?_, ?_⟩
    · simp only [List.headD_cons, Prog.PreNode, hlv, hM2w]; have := hfits.1; omega
    · intro z hz
      simp only [List.headD_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hz ⊢
      rcases hz with rfl | rfl
      · exact ⟨rfl, hmade, fun e he => by simp [By.one, By.reads] at he⟩
      · refine ⟨by simp [Wv.rep], fun i hi => ?_, ?_⟩
        · simp [Wv.rep, Wv.get]; exact hone2
        · intro e he
          simp only [By.reads, Wv.rep, hlv] at he
          split_ifs at he
          cases he; rw [hM2c, hpl0]; omega
  step with Prog.unmasked_spec hl1 hl2 places hpre2 (by rw [hpl0]; omega) as ⟨w, p2, hu1, hu2, hu3⟩
  have hpf : (mw.showProducts vx vy none at'.val.length).1 = (mw.count, mw.count + at'.val.length) := Prog.showProducts_fst _ _ _ _ _
  have hpe : places.end.val = mw.count + at'.val.length := by
    have := hp2; simp only [Prog.Places, hpf] at this; exact this.2
  rw [hpl0, hpe] at hu1 hu2
  rw [hpf]
  set U := M2.unmasked (M1.list L).1 (mw.count, mw.count + at'.val.length) with hU
  have hext : Ext c.wide p2 := hp3.trans (hl3.trans hu3)
  have hg : mw.Grows U.2 (3 * at'.val.length) :=
    ((Prog.claim_grows mw _ _ _ _ _ _ _).trans (hadd.grows.trans hadd2.grows)).mono (by omega)
  have hUc : U.2.claims = M1.claims := rfl
  have hpos : ∀ r ∈ p2.claims.val, 0 < r.len.val := hext.2.2.2 h.records.1
  have hlanded : p2.received = c.wide.received := landed_of h.wide.1 hu1 hext.2.2.1 hpos hg.same.2.2.2.1
  have hforms := hp4 (c.wide.claims.val.map fun r => (r.len.val, r.per.val)) c.wide.received.val ⟨rfl, rfl⟩
  have hpcl : p2.claims.val = p.claims.val := by
    apply claims_eq_of (hl3.trans hu3).2.2.1 hpos
    have e1 := hu1.claims; have e2 := hp1.claims
    have s1 := congrArg List.length e1; have s2 := congrArg List.length e2
    simp only [List.length_map] at s1 s2
    rw [flatMap_cw_length] at s1 s2
    rw [s1, s2, hUc]
  obtain ⟨rl, hrl, hrlen⟩ : ∃ r, p2.claims.val = c.wide.claims.val ++ [r] ∧ r.len.val = at'.val.length := by
    obtain ⟨hf1, -⟩ := hforms
    rw [Prog.addForm, if_neg (by omega)] at hf1
    obtain ⟨e, he⟩ := hp3.2.2.1
    rw [hpcl, ← he]
    rw [← he, List.map_append] at hf1
    have := List.append_cancel_left hf1
    cases e with
    | nil => simp at this
    | cons r e =>
      cases e with
      | cons r2 e => simp at this
      | nil => simp at this; exact ⟨r, rfl, this.1⟩
  have hsum1 : c1.summed = c.summed := by rw [hc1]
  have hnx1 : c1.next = c.next := by rw [hc1]
  have hrd1 : c1.reads = c.reads := by rw [hc1]
  have hsh1 : c1.reveals = c.reveals := by rw [hc1]
  have hop1 : c1.outputs = c.outputs := by rw [hc1]
  have hou1 : c1.outs = c.outs := by rw [hc1]
  have hti1 : c1.ties = c.ties := by rw [hc1]
  have hUcount : U.2.count = mw.count + at'.val.length := by
    rw [← hM2c]; rfl
  refine ⟨Is.addNamed h (e := (places.start, { kind := .Mixed, covers := v }, .Mixed masks2)) ?_ hg hadd2.fine, hu2, hext, hg, ⟨rfl, hsum1, hnx1, hrd1, hsh1, hop1⟩, hou1,
    ⟨rl, hrl, hrlen, hlanded⟩, ⟨?_, ?_⟩, ?_⟩
  · have hpre3 : c.wide.claims.val <+: p2.claims.val := hext.2.2.1
    refine ⟨⟨hu1, hg.claims⟩, ⟨hpre3, hlanded, hpos⟩, ⟨hpl0, ?_, ?_⟩, ⟨?_, trivial⟩, ⟨?_, fun x hx => ?_⟩, ⟨hc1l, fun x => ?_⟩,
      .inl ⟨rfl, hou1⟩, ?_, ?_, ?_, ?_, hext, fun mm hmm => ?_⟩
    · simp [hv]; omega
    · simp [hv, hUcount]
    · simp
    · simpa [hv] using hat.1
    · rw [hv] at hx; exact ⟨lt_of_lt_of_le (hat.2 x hx).1 hWm, (hat.2 x hx).2⟩
    · show servedBit c1 x = _
      rw [hc1b, hv]
    · simp [hti1]
    · simp [hv1, hn1]
    · intro y hy h1 h2
      rw [hv] at hy
      have := (hat.2 y hy).1
      omega
    · rw [hc1]
    · cases hmm
      have hvm : wv masks2 = (M1.list L).1 := hl2.1.symm
      refine ⟨by rw [hvm]; exact hl2.ext_of hu3.1 hu3.2.1, ?_, fun a ha => by rw [hv] at ha; exact (hat.2 a ha).1⟩
      rw [hvm]
      have := hmaskHas.grows hadd2.grows
      simpa [hv] using this
  · show (v1.val.map _) = _
    rw [hv1, hn1]; simp [hpl0, hv]
  · show c.named.val <+: v1.val
    rw [hv1, hn1]; exact List.prefix_append _ _
  · exact hhas2

end Refine.MoulinMajorityFull.Packed
