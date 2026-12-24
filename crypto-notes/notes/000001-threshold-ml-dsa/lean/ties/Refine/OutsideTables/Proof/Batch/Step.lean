import Refine.OutsideTables.Proof.Batch.Work
import Refine.OutsideTables.Proof.Draw
/-! # The start and a step -/
noncomputable section
namespace Refine.OutsideTables.Proof.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.batch (Lift Nonces Kits Layout)
open outside_tables.key (Share)
open seed_engine.program (Plan Wire Public)
open seed_engine.run (Run)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (Source Loose Admits Sized planes places deg ringBits madeKits inSlot)
open Refine.Frazil.Proof hiding rows_holds numbers_holds orders_holds
open Refine.Frazil.Batch hiding worked Drawn IsMade Starts Steps Finishes form_nonces_spec cover_spec nonces_spec kits_spec AfterNonces AfterKits begin_spec keys_loop rest_spec all_odd_spec attempt_spec kit_spec kit_loop_spec made_spec attempts_loop kits_loop
open Refine.Frazil.Script renaming vec → toVec
set_option linter.unusedSimpArgs false
open Refine.Frazil (Three Serves Seeded)
section
variable {p : Profile} {o : Order} {L : Layout} {r : Run} [X : Ext]
theorem keys_loop (sh : Share) (row : Loose p) (hs : sh.ring.val.length = p.slots.val ∧ ∀ v ∈ sh.ring.val, v.val.length = deg p * 2816)
    {d : draw.Drawn} (hd : Planed p o d) (hL : Laid p o L r.plan) (hT : Took p o L r) (h0 : r.done.val = 0) (r₀ : Run) (h₀ : Like r r₀) :
    batch.Batch.begin_loop ⟨0#usize, alloc.vec.Vec.len L.nonces⟩ r₀ L.nonces d sh ⦃ r' d' => d' = d ∧ Like r r' ∧
      r' = (L.nonces.val.zipIdx.flatMap (early p o (asBase sh) (asDrawn d))).foldl give r₀ ⦄ := by
  have hh := held_facts p o
  unfold batch.Batch.begin_loop
  refine index_loop _ (fun k r' => Like r r' ∧ r' = ((L.nonces.val.zipIdx.take k).flatMap (early p o (asBase sh) (asDrawn d))).foldl give r₀) _ _ _ _
    (by simp) ⟨h₀, rfl⟩ ?_ ?_
  · rintro s it it' r' hs' e ⟨hl, hr⟩
    have hs' : s.val < L.nonces.val.length := by simpa using hs'
    obtain ⟨s1, -, -⟩ := slot_facts row (hL.shaped.slots.1 ▸ hs')
    obtain ⟨-, gk, gm⟩ := hL.nonces _ (zip_mem hs')
    obtain ⟨lr, lr'⟩ := hd.1 _ s1
    have lk : s.val < sh.ring.val.length := hs.1 ▸ s1
    have lk' := hs.2 _ (List.getElem_mem lk)
    rw [getElem!_pos d.r.val _ lr] at lr'
    have lt {w ring c} (h : Given r.plan w ring c) : w.val < r.store.points.val.length := by
      obtain ⟨x, hx, -⟩ := h
      exact hT.room.1 ▸ (List.getElem?_eq_some_iff.1 hx).1
    simp only [batch.Batch.begin_loop.body, e, bind_tc_ok, minus_eq]
    step as ⟨n, en⟩
    step as ⟨v, ev⟩
    step with minus_spec (m := deg p) (count := 256 * tries p o s.val) v.deref (by rw [dval, ev]; exact lr') as ⟨w, lw, hw⟩
    simp only [dval] at hw
    step with give_wide_spec r' n.minus w (hl.plan ▸ en ▸ gm) (hl.stage ▸ hT.ready.1) (by rw [hl.done, h0]; omega)
      (by rw [hl.small, hT.ready.2, lw]) (hl.plan ▸ held_ring hL) (by omega) (by rw [hl.room, en]; exact lt gm) as ⟨r1, h1⟩
    have l1 : Like r r1 := h1 ▸ hl.give (en ▸ gm) _
    step as ⟨n1, en1⟩
    step as ⟨k, ek⟩
    step with clone_spec as ⟨k1, ek1⟩
    step with give_wide_spec r1 n1.key k1 (l1.plan ▸ en1 ▸ gk) (l1.stage ▸ hT.ready.1) (by rw [l1.done, h0]; omega)
      (by rw [l1.small, hT.ready.2, ← ek1, ek, lk']) (l1.plan ▸ held_ring hL) (by omega) (by rw [l1.room, en1]; exact lt gk) as ⟨r2, h2⟩
    refine ⟨_, rfl, h2 ▸ l1.give (en1 ▸ gk) _, ?_⟩
    rw [zip_take hs', List.flatMap_append, List.foldl_append, ← hr, h2, h1, planes_of row.degree.1 hh.1 lw (hw _ (by omega)),
      planes_of (v := k1.val) row.degree.1 hh.1 (by rw [← ek1, ek, lk']) fun _ _ => rfl, ← ek1, ek, en, en1, ev]
    simp [early, lr, lk, asBase, asDrawn]
  · rintro it it' r' e ⟨hl, hr⟩
    simp only [batch.Batch.begin_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, hl, by rw [hr, List.take_of_length_le (by simp)]⟩

end
variable {p : profile.Profile} {o : order.Order}
theorem inner_counts (o : order.Order) : (inner o).attempts.val = count o 0 ∧ (inner o).kits.val = count o 1 :=
  ⟨(Proof.Gr.nats_at ..).symm, (Proof.Gr.nats_at ..).symm⟩
theorem made_kits (row : Row p) (o : order.Order) : madeKits p.inner (inner o) = count o 1 := by
  rw [madeKits, if_pos row.base.2.1]; exact (inner_counts o).2
theorem kitsIn_eq (W : Words64) (row : Row p) (f : Fits p o) {s : ℕ} (hs : s < slots p) : kitsIn p.inner (inner o) s = count o 1 / slots p := by
  obtain ⟨c, e⟩ := f.2.2.2.2.1
  rw [kitsIn, inSlot, made_kits row, inner_slots W row, e, Nat.mul_div_cancel_left _ (by omega),
    show slots p * c + slots p - 1 - s = slots p * c + (slots p - 1 - s) by omega, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
theorem planed (W : Words64) (row : Row p) (f : Fits p o) {σ : Source} (hσ : σ.deg = deg p.inner) {d} (h : Drew σ p o d) :
    Planed p.inner (inner o) d := by
  have e := inner_slots W row
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · have := rows_length hσ (e ▸ h.r) hs
    rwa [← (inner_counts o).1] at this
  · rw [kitsIn_eq W row f (e ▸ hs)]
    exact rows_length (c := fun _ => count o 1 / slots p) hσ (by rw [e]; exact h.scaled) hs
theorem no_gammas (row : Row p) {L : Layout} (S : Shaped p.inner (inner o) L) : L.gammas.val = [] :=
  List.eq_nil_of_length_eq_zero (S.slots.2.2.trans (if_pos row.base.2.1))

/-- The nonces that a step forms. -/
theorem forms_of (W : Words64) (sh : Share) (hs : FitShare sh) (B : batch.Batch) (d) (r : Run) (f : Fits sh.record.profile B.order)
    (L : Laid sh.record.profile.inner (inner B.order) B.layout r.plan) (pass : ¬ Refuses B.layout r) :
    if dueNonces B.layout r = [] then (worked sh B d r).x = B.x else B.x.val.val = [] → Nonces sh.record.profile (worked sh B d r) := by
  have e : (asBase sh).group.profile = sh.record.profile.inner := hs.record.group.2
  have := Frazil.Batch.forms_holds (asBase sh) (asBatch B) (asDrawn d) r (e ▸ hs.record.row.base.1.toLoose) (e ▸ fits_admits W hs.record.row f) (e ▸ L)
  simp only [Frazil.Batch.worked, Formed, e] at this
  split
  · exact (if_pos ‹_›).mp this
  · exact fun empty => (if_neg ‹_›).mp this empty pass

variable [X : Ext]
theorem work_spec {aes} (R : Standard X aes) (sh : Share) (k) (B : batch.Batch) (hs : FitShare sh) (hk : Seeded k) (hf : Serves k.terms sh.record.profile.inner)
    (f : Fits sh.record.profile B.order) (hL : Laid sh.record.profile.inner (inner B.order) B.layout B.run.plan) (hT : Took sh.record.profile.inner (inner B.order) B.layout B.run)
    (hD : B.run.done.val ≠ 0 → Drawn sh.record.profile B) (hx : B.x.val.val.length < 2 ^ 30) :
    batch.Batch.work B sh k ⦃ res B' => if Refuses B.layout B.run then res = .Err .Test else ∃ d,
      (if B.run.done.val = 0 then Drew (ofBatch aes k (bytes B.run.rid.val)) sh.record.profile B.order d else d = B.drawn) ∧
      Drawn sh.record.profile (worked sh B d B.run) ∧ res = .Ok () ∧ B' = worked sh B d B.run ⦄ := by
  have W := R.words
  have row : Row sh.record.profile := hs.record.row
  have lo : Loose sh.record.profile.inner := row.base.1.toLoose
  have ho := fits_admits W row f
  unfold batch.Batch.work Run.impl.done Run.impl.rid
  simp only [bind_tc_ok]
  refine spec_bind (Pₘ := fun y : batch.Batch × Share => y.2 = sh ∧ ∃ d,
    (if B.run.done.val = 0 then Drew (ofBatch aes k (bytes B.run.rid.val)) sh.record.profile B.order d else d = B.drawn) ∧
    (∃ σ : Source, σ.deg = deg sh.record.profile.inner ∧ Drew σ sh.record.profile B.order d) ∧ Like B.run y.1.run ∧ y.1 = { B with drawn := d, run := y.1.run } ∧
    y.1.run = (if B.run.done.val = 0 then afterJoin sh.record.profile.inner (inner B.order) (asBase sh) B.layout (asDrawn d) else []).foldl give B.run) ?_
    fun ⟨B1, sh1⟩ ⟨e0, d, h1, ⟨σ, hσ, hd⟩, l1, e1, r1⟩ => ?_
  · split
    · have h0 : B.run.done.val = 0 := by scalar_tac
      refine spec_bind (draws_holds X aes R k hk |>.2 _ _ B.run.rid B.without row hf f) fun d hd => ?_
      unfold batch.Batch.begin
      simp only [bind_assoc_eq]
      refine spec_bind (keys_loop sh lo ⟨hs.ring.1.trans (inner_slots W row).symm, fun v hv => (hs.ring.2 v hv).1⟩
        (planed W row f (σ := ofBatch aes k (bytes B.run.rid.val)) hf.deg hd) hL hT h0 B.run (.refl _)) fun ⟨r2, d2⟩ ⟨e3, l2, h2⟩ => ?_
      simp only [Std.uncurry_apply_pair, bind_tc_ok, spec_ok]
      refine ⟨trivial, d, (if_pos h0).mpr hd, ⟨ofBatch aes k (bytes B.run.rid.val), hf.deg, hd⟩, l2, by rw [e3], ?_⟩
      rw [if_pos h0, afterJoin, no_gammas row hL.shaped]; exact h2
    · have h0 : B.run.done.val ≠ 0 := by scalar_tac
      exact (spec_ok _).2 ⟨rfl, B.drawn, (if_neg h0).mpr rfl, hD h0, .refl _, rfl, by rw [if_neg h0]; rfl⟩
  dsimp only at e0 l1 e1 r1
  subst e0
  have eL : B1.layout = B.layout := by rw [e1]
  have eD : B1.drawn = d := by rw [e1]
  have pl := planed W row f hσ hd
  simp only [Std.uncurry_apply_pair]
  have bad : (if B.run.done = 1#usize then batch.Batch.odd B1 else ok false) ⦃ b =>
      (b = true ↔ B.run.done.val = 1 ∧ OddIn B.run (allLifts B.layout)) ⦄ := by
    split
    · rename_i e
      refine spec_mono (all_odd_spec B1 fun l hl' s hs => ?_) fun b hb => by rw [hb, l1.odd, e, eL]; simp
      rw [l1.publics, hT.room.2]
      exact (hL.lifts l (eL ▸ hl')).2 s (List.mem_append_left _ (by simpa using hs))
    · rename_i e
      have : B.run.done.val ≠ 1 := fun c => e (UScalar.eq_of_val_eq c)
      exact (spec_ok _).2 ⟨nofun, fun h => absurd h.1 this⟩
  refine spec_bind bad fun b hb => spec_bind (small_on lo.toTabled) fun e he => ?_
  refine spec_bind (nonces_spec B1 e.m lo row.base.1.bare.redraws ho he.2.1 eL hL hT l1 (by rw [e1]; exact hx)) fun ⟨a, B2⟩ ⟨l2, e2, h2⟩ => ?_
  simp only [Std.uncurry_apply_pair]
  by_cases o2 : ∃ x ∈ dueNonces B.layout B.run, OddAt B.run x
  · rw [(if_pos o2).mp h2]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on, spec_ok]
    exact (if_pos (.inr (.inl o2))).mpr rfl
  obtain ⟨rfl, r2⟩ := (if_neg o2).mp h2
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  have eD2 : B2.drawn = d := by rw [e2]; exact eD
  refine spec_bind (kits_spec (o := inner B.order) B2 lo (by rw [e2]; exact eL) (eD2 ▸ pl) hL hT l2) fun ⟨c, B3⟩ ⟨l3, e3, h3⟩ => ?_
  simp only [Std.uncurry_apply_pair]
  by_cases o3 : ∃ x ∈ dueKits B.layout B.run, OddIn B.run (ofKits x.1)
  · rw [(if_pos o3).mp h3]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on, spec_ok]
    exact (if_pos (.inr (.inr o3))).mpr rfl
  obtain ⟨rfl, r3⟩ := (if_neg o3).mp h3
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  split
  · rename_i t
    exact (spec_ok _).2 ((if_pos (.inl (hb.1 t))).mpr rfl)
  · rename_i t
    have no : ¬ Refuses B.layout B.run := fun h => h.elim (fun h => t (hb.2 h)) fun h => h.elim o2 o3
    refine (spec_ok _).2 ((if_neg no).mpr ⟨d, h1, ⟨σ, hσ, hd⟩, rfl, ?_⟩)
    show B3 = _
    rw [e3, r3, r2, r1, eD2, e2, e1, worked, gifts, List.foldl_append, List.foldl_append]
    rfl

theorem steps : Steps := by
  intro aes R sh k B reply a r p o hs hk hf f e
  unfold batch.Batch.step
  cases a with
  | Err x => simp [e, core.result.Result.Insts.CoreOpsTry.branch, passed_on]
  | Ok _ =>
    intro hL hT hD hx
    obtain ⟨⟨res, B'⟩, ew, h⟩ := spec_imp_exists (work_spec R sh k { B with run := r } hs hk hf f hL hT hD hx)
    simp only [e, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, ew, uncurry_apply_pair]
    split
    · rename_i no
      rw [(if_pos no).mp h]
      simp [passed_on]
    · rename_i no
      obtain ⟨d, h1, h2, rfl, rfl⟩ := (if_neg no).mp h
      exact ⟨d, h1, h2, by simp only [bind_tc_ok, uncurry_apply_pair]; rfl, forms_of R.words sh hs B d r f hL no⟩

theorem starts : Starts := by
  intro sh k salt q o without
  unfold batch.Batch.start
  have e : order.Order.inner o = ok (inner o) := by
    unfold order.Order.inner inner
    simp only [Proof.Gr.aget o.counts 0#usize (by simp), Proof.Gr.aget o.counts 1#usize (by simp),
      Proof.Gr.aget o.counts 2#usize (by simp), bind_tc_ok]; rfl
  simp only [Std.uncurry_apply_pair, e, bind_tc_ok]
  refine bind_congr (m := Result) fun x => ?_
  rcases x with ⟨L, G⟩ | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, lift]
  rw [show (Std.Array.empty U8).to_slice = (toVec ([] : List U8)).deref from Slice.ext _ _ (by simp [dval, toVec_nil, Std.Array.empty])]
  refine bind_congr (m := Result) fun x => ?_
  rcases x with ⟨r, out⟩ | e
  · simp [core.result.Result.Insts.CoreOpsTry.branch, draw.Drawn.Insts.CoreDefaultDefault.default, zeroize.Zeroizing.new, toVec_nil,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default, alloc.vec.Vec.with_capacity]
  · simp [core.result.Result.Insts.CoreOpsTry.branch, passed_on]

end Refine.OutsideTables.Proof.Batch
