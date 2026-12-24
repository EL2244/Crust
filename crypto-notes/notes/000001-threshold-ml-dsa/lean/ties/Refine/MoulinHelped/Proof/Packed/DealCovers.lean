import Refine.MoulinHelped.Proof.Packed.DealStreams
import Refine.MoulinHelped.Proof.Packed.Interp
import Refine.MoulinHelped.Proof.Packed.Weights
open Refine.Moulin Moulin MoulinMajority MoulinHelped MoulinHelped.Packed
/-! # dealing.rs: the ties and the covers -/
noncomputable section
namespace Refine.Helped.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Aeneas.Std.ControlFlow
open Moulin.Engine (nth)
open Refine.Helped.Audit (Tab Is IsP tab_slice tab_vec tab_p vec_range')
variable {G : Setup} {X : Tables} {role : Role} {skew : ℕ} {ch : channel.Channel} {H : Here G} {l : packed.layout.Layout} {t : MoulinHelped.Task G}

/-- ties: for each mixing dealing, the values of the plain polynomials at the slots under the inverse of Sylvester's matrix, and
then the values at 0 of the kept polynomials. fs (k g' + s') is the value of plain dealing g' at slot s', and fz the kept values at 0. -/
theorem ties_spec (hl : LayoutIs l t) (slots zero : Slice field.Fp) {fs fz : ℕ → Fp}
    (hs : Tab (Is fpLaws) slots.val (t.slots * mixing t) fs) (hz : Tab (Is fpLaws) zero.val (t.slots * tied t) fz) :
    packed.dealing.ties l slots zero ⦃ r => Tab (Is fpLaws) (show alloc.vec.Vec field.Fp from r).val (t.slots * (mixing t + tied t))
      (fun n => if n < t.slots * mixing t then
        unmix (fun p => fs (t.slots * (n / t.slots - n / t.slots % polysPerUnit t + p % polysPerUnit t) + p / polysPerUnit t)) (polysPerUnit t * (n % t.slots) + n / t.slots % polysPerUnit t)
        else fz (n - t.slots * mixing t)) ⦄ := by
  have F := hl.facts; have m := hl.max; have ck := F.c_k; have := F.c_le; have := F.c_pos; have := F.k63; have := F.k2; have ek := hl.k; have ec := hl.c
  have sm := hl.small; have N := n_val
  have b1 : t.slots * mixing t ≤ 63 * 2 ^ 20 := Nat.mul_le_mul (by omega) (by omega)
  have b2 : t.slots * tied t ≤ 63 * 2 ^ 25 := Nat.mul_le_mul (by omega) (by omega)
  set U := Check.ceilDiv (11 * t.attempts) (Packed.width t)
  have hU : mixing t = polysPerUnit t * U := rfl
  let out (x : ℕ) := unmix (fun p => fs (t.slots * (x / t.slots - x / t.slots % polysPerUnit t + p % polysPerUnit t) + p / polysPerUnit t)) (polysPerUnit t * (x % t.slots) + x / t.slots % polysPerUnit t)
  have place {u p : ℕ} (hu : u < U) (hp : p < polysPerUnit t * t.slots) : p / polysPerUnit t < t.slots ∧
      t.slots * (polysPerUnit t * u + p % polysPerUnit t) + p / polysPerUnit t < t.slots * mixing t := by
    have a2 : p / polysPerUnit t < t.slots := Nat.div_lt_of_lt_mul hp
    exact ⟨a2, split_lt a2 (split_lt (Nat.mod_lt _ (by omega)) hu)⟩
  have index (u p : Usize) (hu : u.val < U) (hp : p.val < polysPerUnit t * t.slots) {β} {k : Usize → Result β} {Q}
      (hk : ∀ i : Usize, i.val = t.slots * (polysPerUnit t * u.val + p.val % polysPerUnit t) + p.val / polysPerUnit t → k i ⦃ Q ⦄) :
      (do let i2 ← l.c * u; let i3 ← p % l.c; let i4 ← i2 + i3; let i5 ← l.k * i4; let i6 ← p / l.c; let i7 ← i5 + i6; k i7) ⦃ Q ⦄ := by
    obtain ⟨a2, a3⟩ := place hu hp
    have a1 : polysPerUnit t * u.val + p.val % polysPerUnit t < mixing t := split_lt (Nat.mod_lt _ (by omega)) hu
    rw [← ek, ← ec] at a3; rw [← ec] at a1
    step as ⟨i2, h2⟩; step as ⟨i3, h3⟩; step as ⟨i4, h4⟩
    rw [← h2, ← h3, ← h4] at a3
    step as ⟨i5, h5⟩; step as ⟨i6, h6⟩; step as ⟨i7, h7⟩
    exact hk i7 (by rw [h7, h5, h6, h4, h2, h3, ek, ec])
  have : l.c.val * l.k.val = polysPerUnit t * t.slots := by rw [ec, ek]
  unfold packed.dealing.ties packed.dealing.ties_loop0
  refine spec_bind (zeros_fp _) fun o0 ho0 => ?_
  simp only [secret_new, bind_tc_ok]
  step as ⟨ck', h0⟩
  refine spec_bind (zeros_fp ck') fun un hun => spec_bind over_256_spec fun ov hov => ?_
  step as ⟨V, hV⟩
  replace hV : V.val = U := by rw [hV, hl.mixing, ec, hU, Nat.mul_div_cancel_left _ (by omega)]
  rw [show slots.len.val = t.slots * mixing t by simpa using hs.1] at ho0
  refine spec_bind (Circ.span_loop _ (fun u (z : alloc.vec.Vec field.Fp × alloc.vec.Vec field.Fp) => (∃ f, Tab IsP z.2.val (polysPerUnit t * t.slots) f) ∧
      Tab IsP z.1.val (t.slots * mixing t) fun x => if x / t.slots < polysPerUnit t * u then out x else 0)
    (fun r : alloc.vec.Vec field.Fp => Tab IsP r.val (t.slots * mixing t) out) _ _ _ (by simp) ⟨⟨_, by rwa [h0, this] at hun⟩, ho0.congr fun _ _ => by simp⟩
    (fun u it it' ⟨w, z⟩ _ hu e ⟨⟨f0, I⟩, J⟩ => ?_) fun it it' ⟨w, z⟩ e ⟨_, J⟩ => ?_) fun r hr => ?_
  · have hu : u.val < U := by omega
    have lz := I.len
    let f (p : ℕ) := fs (t.slots * (polysPerUnit t * u.val + p % polysPerUnit t) + p / polysPerUnit t)
    unfold packed.dealing.ties_loop0.body packed.dealing.ties_loop0_loop0 packed.dealing.ties_loop0_loop1
    simp only [e, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut, secret_deref, secret_deref_mut]
    refine spec_bind (Circ.span_loop _ (fun q (y : alloc.vec.Vec field.Fp) => Tab IsP y.val (polysPerUnit t * t.slots) fun p => if p < q then f p else f0 p)
      (fun y : alloc.vec.Vec field.Fp => Tab IsP y.val (polysPerUnit t * t.slots) f) _ _ _ (by simp) (by simpa using I)
      (fun p jt jt' y _ hp e K => ?_) fun jt jt' y e K => ?_) fun y hy => ?_
    · have hp : p.val < polysPerUnit t * t.slots := by simpa [show z.val.length = _ from lz] using hp
      obtain ⟨a2, a3⟩ := place hu hp
      unfold packed.dealing.ties_loop0_loop0.body
      simp only [e, bind_tc_ok, secret_deref_mut]
      refine index u p hu hp fun i hi => spec_bind (tab_slice slots i hs (by omega)) fun x hx => ?_
      rw [hi] at hx
      refine spec_bind (put_vec y p K hp (g := fun j => if j < p.val + 1 then f j else f0 j) fun j _ hj => ?_) fun ⟨_, back⟩ hb =>
        (spec_ok _).2 ⟨_, rfl, hb x (by rwa [if_pos (by omega)])⟩
      exact if_congr (by omega) rfl rfl
    · unfold packed.dealing.ties_loop0_loop0.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, K.congr fun j hj => if_pos (by simpa [show z.val.length = _ from lz] using hj)⟩
    refine spec_bind (sylvester_spec _ field.Fp.Insts.CoreOpsArithAddFpFp field.Fp.Insts.CoreOpsArithSubFpFp IsP Circ.add_spec Circ.sub_spec y.slice f
      (by rw [show y.slice.val.length = _ from hy.len]; omega) hy.2) fun s ⟨s1, s2⟩ => ?_
    have hs' : Tab IsP s.val (polysPerUnit t * t.slots) (mix f) := ⟨s1.trans hy.len, s2⟩
    have ls := hs'.len
    refine spec_bind (Circ.span_loop _ (fun q (r : alloc.vec.Vec field.Fp) => Tab IsP r.val (t.slots * mixing t) fun x =>
        if x / t.slots < polysPerUnit t * u.val ∨ x / t.slots / polysPerUnit t = u.val ∧ polysPerUnit t * (x % t.slots) + x / t.slots % polysPerUnit t < q then out x else 0)
      (fun r : alloc.vec.Vec field.Fp => Tab IsP r.val (t.slots * mixing t) fun x => if x / t.slots < polysPerUnit t * (u.val + 1) then out x else 0)
      _ _ _ (by simp) (by simpa using J) (fun p jt jt' r _ hp e K => ?_) fun jt jt' r e K => ?_) fun r hr => (spec_ok _).2 ⟨_, rfl, ⟨_, hs'⟩, hr⟩
    · have hp : p.val < polysPerUnit t * t.slots := by simpa [ls] using hp
      obtain ⟨a2, a3⟩ := place hu hp
      have pc := Nat.mod_lt p.val (show 0 < polysPerUnit t by omega); have pd := Nat.div_add_mod p.val (polysPerUnit t)
      unfold packed.dealing.ties_loop0_loop1.body
      simp only [e, bind_tc_ok, secret_deref, secret_deref_mut]
      refine spec_bind (Pₘ := fun x => IsP x (unmix f p.val)) ?_ fun x hx => index u p hu hp fun i hi => ?_
      · unfold unmix
        split
        · rw [if_pos (by scalar_tac)]
          exact spec_bind (tab_vec ⟨s⟩ p hs' hp) fun y hy => Circ.mul_spec _ _ _ _ hov hy
        · rw [if_neg (by scalar_tac)]
          exact spec_mono (tab_vec ⟨s⟩ p hs' hp) fun y hy => by rwa [mix, if_neg (by scalar_tac)] at hy
      refine spec_bind (put_vec r i K (by omega) (g := fun x => if x / t.slots < polysPerUnit t * u.val ∨ x / t.slots / polysPerUnit t = u.val ∧
        polysPerUnit t * (x % t.slots) + x / t.slots % polysPerUnit t < p.val + 1 then out x else 0)
        fun j _ hj => if_congr (or_congr_right (and_congr_right fun c => ⟨by omega, fun d => ?_⟩)) rfl rfl) fun ⟨_, back⟩ hb => (spec_ok _).2 ⟨_, rfl, hb x ?_⟩
      · by_contra a
        have e1 := split_eq (Nat.mod_lt (j / t.slots) (show 0 < polysPerUnit t by omega)) pc
          (show polysPerUnit t * (j % t.slots) + j / t.slots % polysPerUnit t = polysPerUnit t * (p.val / polysPerUnit t) + p.val % polysPerUnit t by omega)
        exact hj (by rw [hi, ← e1.1, ← e1.2, ← c, Nat.div_add_mod, Nat.div_add_mod])
      · simp only [out]
        rw [hi, div_form a2, Nat.mul_add_mod, Nat.mod_eq_of_lt a2, div_form pc, Nat.mul_add_mod, Nat.mod_mod, Nat.add_zero, if_pos (.inr ⟨rfl, by omega⟩),
          Nat.add_sub_cancel, pd]
        exact hx
    · unfold packed.dealing.ties_loop0_loop1.body
      simp only [e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, K.congr fun j _ => if_congr ?_ rfl rfl⟩
      have q1 : polysPerUnit t * (j % t.slots) + j / t.slots % polysPerUnit t < polysPerUnit t * t.slots := split_lt (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
      have q2 := Nat.div_add_mod (j / t.slots) (polysPerUnit t); have q3 := Nat.mod_lt (j / t.slots) (show 0 < polysPerUnit t by omega)
      rw [show (alloc.vec.Vec.len (⟨s⟩ : alloc.vec.Vec field.Fp)).val = polysPerUnit t * t.slots from ls, and_iff_left q1, Nat.mul_succ]
      refine ⟨fun a => a.elim (by omega) fun a => by rw [← a]; omega, fun a => (lt_or_ge _ _).imp_right fun b => ?_⟩
      rw [show j / t.slots = polysPerUnit t * u.val + (j / t.slots - polysPerUnit t * u.val) by omega, div_form (by omega)]
  · unfold packed.dealing.ties_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, J.congr fun x hx => if_pos (by rw [hV, ← hU]; exact Nat.div_lt_of_lt_mul hx)⟩
  refine spec_mono (secret_extend _ fp_clone r zero (by rw [hr.1, hz.1]; omega)) fun y hy => ?_
  rw [hy, Nat.mul_add]
  exact (hr.congr fun x hx => (if_pos hx).symm).append (hz.congr fun x _ => by rw [if_neg (by omega), Nat.add_sub_cancel_left])

/-- mix under one row of weights. -/
theorem mix_one {ι : Type} (hw : Usize.max = 2 ^ 64 - 1) {ls : List ι} (hl : ls.Nodup) (hm : ls.length ≤ 256) {s : Finset ι} (hs : ∀ j, j ∈ s ↔ j ∈ ls)
    {rows : Slice field.Fp} {D : Usize} {v : ι → ℕ → Fp} (hr : Tab IsP rows.val (D.val * ls.length) (rowsOf ls D.val v))
    {ws : Slice (alloc.vec.Vec field.Fp)} {w : ι → Fp} (hg : ∀ x ∈ ws.val, Goods fpLaws x.val)
    (he : ws.val.map (fun x => x.val.map fpLaws.val) = [ls.map w]) {out : Slice field.Fp} (ho : Tab IsP out.val D.val 0) (hD : D.val ≤ 2 ^ 32) :
    shamir.mix field.Fp.Insts.Moulin_coreFieldScalar rows D ws out (Array.make 2#usize [1#usize, 0#usize]) ⦃ r =>
      Tab IsP r.val D.val fun y => ∑ j ∈ s, w j * v j y ⦄ := by
  have lw : ws.val.length = 1 := by simpa using congrArg List.length he
  have ld : rows.val.length / D.val ≤ 256 := by rw [hr.1]; exact Nat.div_le_of_le_mul (Nat.mul_le_mul_left _ hm)
  refine spec_mono (points_mix_spec (X := ⟨0, 0, 0, 0, 0⟩) fpLaws rows D ws out _ (tab_goods hr) hg (tab_goods ho) (by omega) (by omega) fun g hg r hr => ?_)
    fun r ⟨a, b, c⟩ => tab_of b (a.trans ho.1) fun y hy => ?_
  · simp [Array.make]; omega
  · have := mixL_getD_at (rows.val.map fpLaws.val) D.val (ws.val.map fun x => x.val.map fpLaws.val) (out.val.map fpLaws.val) 1 0
      (fun g r g' r' _ h1 _ h2 e => by simp only [List.length_map, lw] at h1 h2; omega) hy (r := 0) (by simp [lw]) (by simpa [ho.1] using hy)
    rw [one_mul, zero_mul, add_zero] at this
    rw [show (Array.make 2#usize [1#usize, 0#usize]).val[0]!.val = 1 by simp [Array.make],
      show (Array.make 2#usize [1#usize, 0#usize]).val[1]!.val = 0 by simp [Array.make]] at c
    have lc : (colL (rows.val.map fpLaws.val) D.val y).length = ls.length := by simp [colL, hr.1, Nat.mul_div_cancel_left _ (Nat.zero_lt_of_lt hy)]
    rw [c, this, he, List.getD_cons_zero, weighL_sum _ _ ls.length (by simp) lc]
    refine sum_list hl hs _ _ fun i hi => ?_
    have lt : D.val * i + y < D.val * ls.length := split_lt hy hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (lc ▸ hi), List.getElem_map]
    simp only [colL, List.getElem_map, List.getElem_range, tab_map hr]
    rw [List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, List.getElem_range, rowsOf_at hi hy]
theorem own_row_spec (hw : Usize.max = 2 ^ 64 - 1) (row ties others : Slice field.Fp) (k : Usize) {ov : field.Fp} {a : Fp} (ha : IsP ov a) {D M : ℕ} {f g : ℕ → Fp}
    (hr : row.val.length = D) (ht : Tab IsP ties.val M f) (ho : Tab IsP others.val D g) (hk : k.val ≤ 64) (hD : D ≤ 2 ^ 32) (gr : Goods fpLaws row.val) :
    packed.dealing.own_row row k ov ties others ⦃ r => Tab IsP r.val D fun x => a * ((if k.val * x < M then f (k.val * x) else 0) - g x) ⦄ := by
  have lt := ht.1
  unfold packed.dealing.own_row packed.dealing.own_row_loop
  refine Circ.span_loop _ (fun q (r : Slice field.Fp) => Tab IsP r.val D fun x => if x < q then a * ((if k.val * x < M then f (k.val * x) else 0) - g x)
    else (row.val.map fpLaws.val).getD x 0) _ _ _ _ (by simp) (tab_of gr hr fun _ _ => rfl) (fun x it it' r _ hx e I => ?_) fun it it' r e I => ?_
  · have hx : x.val < D := by simpa [hr] using hx
    have : k.val * x.val ≤ 64 * 2 ^ 32 := Nat.mul_le_mul hk (by omega)
    have lr := I.1
    unfold packed.dealing.own_row_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    refine spec_bind (Pₘ := fun y => IsP y (if k.val * x.val < M then f (k.val * x.val) else 0)) ?_ fun y hy => ?_
    · split
      · rw [if_pos (by scalar_tac)]
        step as ⟨j, hj⟩
        exact hj ▸ tab_slice ties j ht (by scalar_tac)
      · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 Circ.zero_fp
    refine spec_bind (tab_slice others x ho hx) fun z hz => spec_bind (Circ.sub_spec _ _ _ _ hy hz) fun u hu => spec_bind (Circ.mul_spec _ _ _ _ ha hu) fun w hw' => ?_
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hr', Slice.set_val_eq]
    exact I.set (by rwa [if_pos (by omega)]) fun j _ _ => if_congr (by omega) rfl rfl
  · unfold packed.dealing.own_row_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I.congr fun x hx => if_pos (by simpa [hr] using hx)⟩
theorem tie_late (t : MoulinHelped.Task G) (i : Party G) (o : PartyState G) {g : ℕ} (h : mixing t + tied t ≤ g) (s : ℕ) : Packed.tie t i o g s = 0 := by
  rw [Packed.tie, if_neg (by omega), if_neg (by omega)]
/-- covers: the entry of the told covers, and the party's points of the covers, for ties that are the model's. -/
theorem covers_spec (hc : ChannelIs role true skew ch H) (hr : role ≠ .follower) (hN : H.Named X) (hl : LayoutIs l H.l.task)
    (hi : H.l.party ∈ H.l.task.parties) {ties : Slice field.Fp}
    (ht : Tab (Is fpLaws) ties.val (H.l.task.slots * (mixing H.l.task + tied H.l.task)) (fun n => Packed.tie H.l.task H.l.party H.own (n / H.l.task.slots) (n % H.l.task.slots)))
    (entry : alloc.vec.Vec U8) (he : entry.val.length ≤ 2 ^ 40) :
    packed.dealing.covers (X := X.ext) ch l ties entry ⦃ r =>
      bytes (show alloc.vec.Vec U8 from r.2).val = bytes entry.val ++ MoulinHelped.pack [(false, (H.l.task.slots - 1) * coverDealings H.l.task)] (toldCovers H.l.task H.l.party H.own) ∧
      Fps (show alloc.vec.Vec field.Fp from r.1).val (Packed.width H.l.task * coverDealings H.l.task) (covers H.l.task H.l.party H.own) ⦄ := by
  set t := H.l.task with et
  set i := H.l.party with ei
  have hg := hc.group; have s := hg.sound; have m := s.max; have F := hl.facts; have cs := F.counts; have k2 := F.k2; have k63 := F.k63; have ek := hl.k
  have w := F.width_le; have ew := hl.width; have sm := hl.small
  have so := parties_eq F; have lo : t.partyList.length ≤ 128 := s.olds_le; have mi := mem_olds.2 hi
  have me : ch.me.val = t.partyList.idxOf i := by rw [hc.me_eq hr, placeOf, so]
  have p := List.idxOf_lt_length_of_mem mi
  set M := mixing t + tied t with hM
  have MD : M ≤ coverDealings t := Nat.le_add_right _ _
  let wt (r : ℕ) (j : Party G) : Fp := (weight G.point t.parties j (slotAt r)).1
  let z (j : Party G) (g : ℕ) : Fp := half false (nth ((H.own.streams j).1 (.deal false)) g)
  unfold packed.dealing.covers packed.dealing.covering
  refine spec_bind hl.coverings_spec fun D hD => spec_bind hg.olds_spec fun ol hol => spec_bind (points_numbers_spec fpLaws _) fun ns ⟨gn, en⟩ => ?_
  replace en : ns.val.map fpLaws.val = t.partyList.map fun j => (G.point j : Fp) := by
    rw [en, deref_val, show ch.group.old.val.map (·.val) = nats ch.group.old.val from rfl, hg.old, numL, List.map_map]; rfl
  have ln : ns.val.length = t.partyList.length := by simpa using congrArg List.length en
  refine spec_bind (streams_spec (h := false) (L := fpLaws) side_p hc hr hN hl.ok.packed (.inr ⟨rfl, label_deal⟩) (side := ol.deref) (sd := t.partyList) (by rwa [deref_val])
    (List.subset_append_left _ _) (sort_nodup _ _) D (by omega) true) fun rows hrows => ?_
  refine spec_bind (slots_spec fpLaws 0#usize l.k (by simp) (by omega)) fun sl ⟨gs, esl⟩ =>
    spec_bind (weights_spec fpLaws ns.deref ns.len sl.deref (by rwa [deref_val]) (by rwa [deref_val]) (by simp)) fun ws ⟨gw, ews⟩ => ?_
  replace ews : ws.val.map (fun x => x.val.map fpLaws.val) = (List.range t.slots).map fun r => t.partyList.map (wt r) := by
    rw [ews, deref_val, deref_val, esl, en, List.map_map, show List.range' (0#usize : Usize).val (l.k.val - (0#usize : Usize).val) = List.range l.k.val from
      List.range_eq_range'.symm, ek]
    refine List.map_congr_left fun r _ => List.ext_getElem (by simp [ln]) fun a h1 h2 => ?_
    simp only [Function.comp, List.getElem_map, List.getElem_range]
    exact (weight_fst_list G.point (L := t.partyList) (sort_nodup _ _) (fun j => mem_olds.symm) (by simpa using h2) _).symm
  have lw : ws.val.length = t.slots := by simpa using congrArg List.length ews
  have b1 : D.val * (ch.me.val + 1) ≤ D.val * t.partyList.length := Nat.mul_le_mul_left _ (by omega)
  have b2 : D.val * t.partyList.length ≤ 2 ^ 21 * 128 := Nat.mul_le_mul (by omega) lo
  have b3 : (t.slots - 1) * D.val ≤ 64 * 2 ^ 21 := Nat.mul_le_mul (by omega) (by omega)
  have b4 : l.width.val * D.val ≤ 128 * 2 ^ 21 := Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.mul_succ] at b1
  step as ⟨w0, e0⟩
  have h0 : Tab IsP w0.val t.partyList.length fun a => (t.partyList.map (wt 0)).getD a 0 := by
    have : w0.val.map fpLaws.val = t.partyList.map (wt 0) := by
      have := congrArg (·[0]?) ews
      simpa [List.getElem?_eq_getElem (show 0 < ws.val.length by omega), List.getElem?_range (show 0 < t.slots by omega), ← e0] using this
    exact tab_of (gw _ (e0 ▸ List.getElem_mem _)) (by simpa using congrArg List.length this) fun _ _ => by rw [this]
  refine spec_bind (tab_vec w0 ch.me h0 (by omega)) fun f hf => spec_bind (Circ.inv_spec f _ hf) fun ov hov => spec_bind (zeros_fp D) fun o0 ho0 => ?_
  rw [me, List.getD_eq_getElem _ _ (by simpa using p), List.getElem_map, List.getElem_idxOf] at hov
  simp only [secret_new, secret_deref, secret_deref_mut, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
  refine spec_bind (Pts.vec_to ws 1#usize (by simp; omega)) fun w1 e1 => ?_
  have r0 : Tab IsP (alloc.vec.Vec.deref rows).val (D.val * t.partyList.length) (rowsOf t.partyList D.val fun j g => if j = i then 0 else z j g) := by
    rw [deref_val]
    refine hrows.congr fun y hy => ?_
    have hk : y / D.val < t.partyList.length := Nat.div_lt_of_lt_mul hy
    rw [drawnAt, List.getD_eq_getElem _ _ hk, rowsOf, List.getElem?_eq_getElem hk, Option.elim_some]
    by_cases c : t.partyList[y / D.val] = i
    · rw [if_neg (by simp [c, ei]), if_pos c]; rfl
    · rw [if_pos ⟨hk, c⟩, if_neg c]; rfl
  refine spec_bind (mix_one m (ls := t.partyList) (sort_nodup _ _) (by omega) (s := t.parties) (fun j => mem_olds.symm) r0 (ws := w1) (w := wt 0)
    (fun x hx => gw x (List.mem_of_mem_take (e1 ▸ hx))) (by rw [e1, List.map_take, ews, ← List.map_take, List.take_range]; simp [show min 1 t.slots = 1 by omega])
    (out := o0.slice) ho0 (by omega)) fun ot hot => ?_
  step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
  have : D.val * i2.val = D.val * ch.me.val + D.val := by rw [h2, Nat.mul_succ]
  step as ⟨i3, h3⟩
  have lr : rows.val.length = D.val * t.partyList.length := hrows.1
  have sl8 : (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice field.Fp) rows ⟨i1, i3⟩) ⦃ s back => s.val = rows.val.slice i1.val i3.val ∧
      ∀ y : Slice field.Fp, (back y).val = rows.val.setSlice! i1.val y.val ⦄ := by
    step as ⟨s, back, q1, q2, q3⟩
    exact ⟨q1, fun y => by rw [q3]; simp [alloc.vec.Vec.setSlice!, Slice.setSlice!, alloc.vec.Vec.val]⟩
  refine spec_bind sl8 fun ⟨s8, back⟩ ⟨e8, hb⟩ => ?_
  have t8 := hrows.slice (a := i1.val) (b := i3.val) (by omega)
  refine spec_bind (own_row_spec m s8 ties (alloc.vec.Vec.deref ⟨ot⟩) l.k hov (D := D.val) (by rw [show s8.val = _ from e8, t8.1]; omega) ht
    (by rw [deref_val]; exact hot) (by omega) (by omega) (by rw [show s8.val = _ from e8]; exact tab_goods t8)) fun own hown => ?_
  replace hown : Tab IsP own.val D.val fun g => (cover t i H.own i g).1 := hown.congr fun g _ => by
    have e : (if l.k.val * g < t.slots * M then Packed.tie t i H.own (l.k.val * g / t.slots) (l.k.val * g % t.slots) else 0) = Packed.tie t i H.own g 0 := by
      rw [ek, Nat.mul_div_cancel_left _ (by omega), Nat.mul_mod_right]
      split
      · rfl
      · exact (tie_late t i _ (by by_contra a; exact ‹¬ _› (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))) 0).symm
    rw [e, ← Finset.add_sum_erase _ _ hi, if_pos rfl, mul_zero, zero_add, cover, if_pos rfl]
    simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, Prod.fst_mul, Prod.fst_sub, Prod.fst_sum, Prod.fst_inv, ofP, weightIn, if_pos hi]
    refine congrArg₂ _ rfl (congrArg₂ _ rfl (sum_congr rfl fun j hj => ?_))
    rw [if_neg (ne_of_mem_erase hj), if_pos (mem_of_mem_erase hj)]; rfl
  have r1 : Tab IsP (back own).val (D.val * t.partyList.length) (rowsOf t.partyList D.val fun j g => (cover t i H.own j g).1) := by
    rw [hb, h1, me]
    refine (own_rows (h := false) (L := fpLaws) (sort_nodup _ _) mi hrows hown).congr fun y _ => ?_
    congr 1; funext j g
    by_cases c : j = i
    · exact (if_pos c).trans (by rw [c])
    · exact (if_neg c).trans (by rw [cover, if_neg c]; rfl)
  step as ⟨i4, h4⟩
  rw [← ek, ← h4] at b3
  step as ⟨i5, h5⟩
  refine spec_bind (zeros_fp i5) fun t0 ht0 => spec_bind (Pts.vec_from ws 1#usize (by simp; omega)) fun w2 e2 => ?_
  step as ⟨i6, h6⟩
  refine spec_bind (mix_tab m (ls := t.partyList) (sort_nodup _ _) (by omega) (s := t.parties) (fun j => mem_olds.symm) (rows := (back own).deref) (D := D) (W := i6)
    (by rw [deref_val]; exact r1) (ws := w2) (w := fun r => wt (r + 1)) (fun x hx => gw x (List.mem_of_mem_drop (e2 ▸ hx))) ?_ (out := t0.slice)
    (tab_goods ht0) (by rw [show t0.slice.val.length = _ from ht0.1, h5, h6, h4]) (by omega) (by omega)) fun tl htl => ?_
  · rw [e2, List.map_drop, ews, h6, ek, show t.slots = t.slots - 1 + 1 by omega, List.range_succ_eq_map]; simp [Function.comp_def]
  rw [show t0.slice.val.length = _ from ht0.1, h5, h4, h6, ek, hD] at htl
  step as ⟨i8, h8⟩
  replace h8 : i8.val = M := by rw [h8, ek]; simp [ht.1, Nat.mul_div_cancel_left _ (show 0 < t.slots by omega)]
  step as ⟨i9, h9⟩
  have b5 : i8.val * i9.val ≤ (t.slots - 1) * coverDealings t := by rw [h8, h9, ek, Nat.mul_comm]; exact Nat.mul_le_mul_left _ MD
  rw [h4, ek, hD] at b3
  step as ⟨i10, h10⟩
  let u (n : ℕ) : Fp := ∑ j ∈ t.parties, wt (n % (t.slots - 1) + 1) j * (cover t i H.own j (n / (t.slots - 1))).1
  let tie (n : ℕ) : Fp := Packed.tie t i H.own (n / (t.slots - 1)) (n % (t.slots - 1) + 1)
  unfold packed.dealing.covers_loop
  refine spec_bind (Circ.span_loop _ (fun q (r : alloc.vec.Vec field.Fp) => Tab IsP r.val ((t.slots - 1) * coverDealings t) fun n => if n < q then u n - tie n else u n)
    (fun r : alloc.vec.Vec field.Fp => HoldsP r.val ((t.slots - 1) * coverDealings t) (toldCovers t i H.own)) _ _ _ (by simp) htl
    (fun n it it' r _ hn e I => ?_) fun it it' r e I => ?_) fun tl2 h2' => ?_
  · have hn' : n.val / (t.slots - 1) < M := Nat.div_lt_of_lt_mul (by rw [← ek, ← h9, Nat.mul_comm, ← h8]; omega)
    have c1 := Nat.mod_lt n.val (show 0 < t.slots - 1 by omega)
    have c2 : t.slots * (n.val / (t.slots - 1)) + (n.val % (t.slots - 1) + 1) < t.slots * M := split_lt (by omega) hn'
    have c3 : t.slots * M ≤ 63 * 2 ^ 26 := Nat.mul_le_mul k63 (by omega)
    unfold packed.dealing.covers_loop.body
    simp only [e, bind_tc_ok, secret_deref, secret_deref_mut]
    refine spec_bind (tab_vec r n I (by omega)) fun x hx => ?_
    have pv := put_vec r n I (by omega) (g := fun j => if j < n.val + 1 then u j - tie j else u j) fun j _ hj => if_congr (by omega) rfl rfl
    rw [alloc.vec.Vec.index_mut_slice_index] at pv
    step as ⟨j1, g1⟩; step as ⟨j2, g2⟩
    rw [g1, ek] at g2
    have : l.k.val * j2.val = t.slots * (n.val / (t.slots - 1)) := by rw [ek, g2]
    step as ⟨j3, g3⟩; step as ⟨j4, g4⟩; step as ⟨j5, g5⟩
    rw [g4, ek] at g5
    step as ⟨j6, g6⟩; step as ⟨j7, g7⟩
    refine spec_bind (tab_slice ties j7 ht (by omega)) fun y hy => spec_bind (Circ.sub_spec _ _ _ _ hx hy) fun v hv =>
      spec_bind pv fun ⟨_, bk⟩ hbk => (spec_ok _).2 ⟨_, rfl, hbk v ?_⟩
    rw [if_neg (lt_irrefl _), show j7.val = t.slots * (n.val / (t.slots - 1)) + (n.val % (t.slots - 1) + 1) by omega, div_form (by omega), Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega)] at hv
    rwa [if_pos (by omega)]
  · unfold packed.dealing.covers_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, tab_p.1 (I.congr fun n hn => ?_)⟩
    have : (if n < i10.val then u n - tie n else u n) = u n - tie n := by
      split
      · rfl
      · rw [show tie n = 0 from tie_late t i _ ((Nat.le_div_iff_mul_le (by omega)).2 (by rw [← hM, ← h8, ← ek, ← h9]; omega)) _, sub_zero]
    rw [this]
    simp only [toldCovers, cut, if_pos hn, ofP, through, Finset.sum_apply, Pi.smul_apply, Prod.fst_sum, smul_eq_mul, Prod.fst_mul, u, tie, wt]
  refine spec_bind (Bits.write_p (s := alloc.vec.Vec.deref tl2) (by rwa [deref_val]) (by omega)) fun bs hbs => ?_
  have lb : bs.val.length ≤ 2 ^ 40 := by rw [← bytes_length, hbs, Byte.pack_length, Bits.size_one]; simp [MoulinHelped.width]; omega
  refine spec_bind (secret_extend _ (fun _ => rfl) entry _ (by rw [deref_val]; omega)) fun en' hen => ?_
  step as ⟨k1, f1⟩; step as ⟨k2', f2⟩
  have : D.val * k2'.val = D.val * ch.me.val + D.val := by rw [f2, Nat.mul_succ]
  step as ⟨k3, f3⟩
  refine spec_bind (vec_range' r1 k1 k3 D.val (by omega) (by omega)) fun s17 h17 => ?_
  step as ⟨k4, f4⟩
  refine spec_bind (outputs_spec (h := false) (L := fpLaws) side_p hc hr hN hl (.inr ⟨rfl, label_deal⟩) hi (f := fun g => (cover t i H.own i g).1)
    (h17.congr fun g hg => by rw [f1, me, rowsOf_at p hg, List.getElem_idxOf]) (by omega) k4 (by rw [f4, ew])) fun r hr' => (spec_ok _).2 ⟨?_, ?_⟩
  · rw [hen, bytes_append, deref_val, hbs]
  · rw [f4, ew, hD] at hr'
    refine Fps.of hr'.1 fun n hn => Pts.fp1_congr (hr'.2 n hn) ?_
    simp only [covers, outputs, Prod.fst_sum, Prod.fst_mul, Prod.pow_fst, Prod.fst_natCast]
    refine sum_congr rfl fun j _ => congrArg _ ?_
    by_cases c : j = i
    · rw [if_pos c]; exact if_pos c
    · rw [if_neg c]; exact if_neg c
end Refine.Helped.Packed
