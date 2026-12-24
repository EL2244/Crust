import Refine.SeedEngineFirm.Proof.Dispute.Base
import Refine.SeedEngineFirm.Proof.Dispute.Places
import Refine.SeedEngineFirm.Proof.Trace.Last
import Refine.SeedEngine.Proof.Terms.Base
/-! # The lists of places, points and basic wires -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

theorem basic_spec {P : Plan} (h : Framed P) (w : Wire) (hw : w.val < P.nodes.val.length) : sums.basic P w ⦃ r => (r = true ↔ Basic P w.val) ⦄ := by
  unfold sums.basic
  simp only [alloc.vec.Vec.index_slice_index]
  refine spec_bind (node_at w hw) ?_
  rintro _ rfl
  refine spec_bind (Pₘ := fun a : Wire => a.val < P.nodes.val.length ∧
    (Basic P w.val ↔ (∃ r i, (node P a.val).op = .Drawn r i) ∨ ∃ U, (node P a.val).op = .OfSet U)) ?_ ?_
  · have := (h.nodes _ hw).2.2.2.2
    split <;> rename_i e <;> simp only [e, spec_ok, Basic] at this ⊢
    case h_3 => exact ⟨this.2.1.trans hw, trivial⟩
    all_goals exact ⟨hw, trivial⟩
  rintro a ⟨ha, e⟩
  refine spec_bind (node_at a ha) ?_
  rintro _ rfl
  rw [e]
  split <;> simp [*]
theorem last_to_spec (l : Slice Usize) (x : Usize) (_ : (nats l.val).Pairwise (· ≤ ·)) (h0 : l.val ≠ []) (h1 : (nats l.val)[0]! ≤ x.val) :
    sums.last_to l x ⦃ r => r.val < l.val.length ∧ (nats l.val)[r.val]! ≤ x.val ∧ (r.val + 1 < l.val.length → x.val < (nats l.val)[r.val + 1]!) ⦄ := by
  unfold sums.last_to sums.last_to_loop
  refine loop.spec_decr_nat (fun a : Usize × Usize => a.2.val - a.1.val) (fun a => a.1.val < a.2.val ∧ a.2.val ≤ l.val.length ∧
    (nats l.val)[a.1.val]! ≤ x.val ∧ (a.2.val < l.val.length → x.val < (nats l.val)[a.2.val]!)) _ _ _ ?_
    ⟨by simpa using List.length_pos_iff.2 h0, by simp, h1, by simp⟩
  rintro ⟨low, high⟩ ⟨k1, k2, k3, k4⟩
  dsimp only at k1 k2 k3 k4
  simp only [sums.last_to_loop.body]
  step as ⟨i, ei⟩
  split
  · next c =>
    have c : 1 < i.val := by scalar_tac
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨m, em⟩
    have hm : m.val < l.val.length := by omega
    refine spec_bind (Slice.index_usize_spec l m hm) fun y ey => ?_
    have ey : (nats l.val)[m.val]! = y.val := by rw [ey, getElem!_pos (nats l.val) _ (by simpa using hm)]; simp [nats]
    split
    · next d => exact (spec_ok _).2 ⟨by dsimp only; omega, k2, by rw [ey]; scalar_tac, k4, by dsimp only; omega⟩
    · next d => exact (spec_ok _).2 ⟨by dsimp only; omega, hm.le, k3, fun _ => by rw [ey]; scalar_tac, by dsimp only; omega⟩
  · next c =>
    have c : high.val = low.val + 1 := by scalar_tac
    exact (spec_ok _).2 ⟨by omega, k3, c ▸ k4⟩

/-- Points and values modulo 2^n have at most 22 bits. -/
theorem points_bits {len s} (h : Facts b len) (hs : Stands b.P s b.x) {w} (hw : w < b.P.nodes.val.length) :
    ∀ n l, b.x.points w = .two n l → n ≤ 22 := fun n l e => by
  obtain ⟨k1, -, k2, k3⟩ := h.wires
  have k4 := k3 (node b.P w) (by rw [node, getElem!_pos b.P.nodes.val _ hw]; exact List.getElem_mem _)
  have k5 : checkBits b.P = firmBits b.P := by simp [checkBits, k2, firmBits]
  rw [hs.held w hw n l e, heldBits]
  rcases k4 with (r | r | r | r) | (r | r) | ⟨k, -, ⟨r, c⟩ | ⟨r, c⟩⟩ <;> simp only [r, held, k5] <;> (try split_ifs) <;> omega
theorem value_bits {bits m ring count d x} (h : IsVec m 1 ring count d x) (hr : FirmRing bits ring) (hb : bits ≤ 22) :
    ∀ n l, x = .two n l → n ≤ 22 := by
  rintro n l rfl
  cases d <;> simp only [IsVec] at h
  all_goals obtain ⟨⟨k, rfl, h⟩, -⟩ := h; rcases hr with (r | r | r | r) | (r | r) | ⟨k', -, ⟨r, c⟩ | ⟨r, c⟩⟩ <;> cases r
  · have := h.2.2.2 trivial; omega
  · omega
theorem maskOf_mem {P : Plan} {w a} (h : maskOf P w = some a) : (w, a) ∈ given P := by
  obtain ⟨⟨w', a'⟩, e, rfl⟩ := Option.map_eq_some_iff.1 h
  have := List.mem_filter.1 (List.mem_of_getLast? e)
  obtain rfl : w' = w := by simpa using this.2
  exact this.1
theorem shownOf_mem {P : Plan} {w a} (h : shownOf P w = some a) : (a.1, w, a.2) ∈ given P := by
  obtain ⟨⟨m, w', a'⟩, e, rfl⟩ := Option.map_eq_some_iff.1 h
  have := List.mem_filter.1 (List.mem_of_getLast? e)
  obtain rfl : w' = w := by simpa using this.2
  exact this.1
theorem point_spec (h : On C I u b) (hs : Stored u.store b) (hc : IsCache cache b) (w : Wire) (i : Usize) (hw : w.val < b.P.nodes.val.length)
    (hi : i.val < (node b.P w.val).count.val) (hr : classOf (node b.P w.val).ring = C.cls) :
    sums.point I u cache w i ⦃ r => IsValue C (IsWhole (node b.P w.val).ring) r (point C b w.val i.val) ⦄ := by
  have L := h.laws
  have F := h.facts.plan.1.toFramed
  have firm := h.facts.wires.2.2.2 (node b.P w) (by rw [node, getElem!_pos b.P.nodes.val _ hw]; exact List.getElem_mem _)
  have ring : (node b.P w.val).ring = C.whole ∨ C.narrow (node b.P w.val).ring :=
    (Classical.em _).elim (fun k => .inl ((L.classes _ firm hr).1 k)) fun k => .inr ((L.classes _ firm hr).2 k)
  have S := hs.1
  have lw : w.val < u.store.points.val.length := S.points.1 ▸ hw
  have masks : Tab (fun a : Wire × Public => (a.1.val, a.2.val)) cache.masks.val b.P.nodes.val.length (maskOf b.P) := hc.2.1
  unfold sums.point
  simp only [alloc.vec.Vec.index_slice_index, h.sees.1, L.rings.1, bind_tc_ok]
  refine spec_bind (node_at w hw) ?_
  rintro _ rfl
  refine spec_bind (L.base F.terms _ rfl) fun base hb => spec_bind (Batch.Proof.point_spec _ w lw) ?_
  rintro _ rfl
  refine spec_bind (Terms.there_spec (S.points.2 _ lw)) fun there ht => ?_
  refine spec_bind (alloc.vec.Vec.index_usize_spec _ w (hw.trans_eq masks.length.symm)) fun o eo => ?_
  have eo : o.map _ = maskOf b.P w.val := eo ▸ masks.get _
  have own (t : (b.x.points w.val).There) : (do
      let d ← store.Store.point u.store w
      sums.Value.of I base (node b.P w.val).ring d (node b.P w.val).count i) ⦃ r =>
      IsValue C (IsWhole (node b.P w.val).ring) r (C.lane (node b.P w.val).ring (b.x.points w.val) i.val) ⦄ :=
    spec_bind (Batch.Proof.point_spec _ w lw) fun d e => e ▸ value_of L F.terms hb ring (.inr rfl) (S.points.2 _ lw) t (points_bits h.facts S hw) hi
  split
  · next t =>
    have t := ht.1 t
    refine spec_mono (own t) fun r hr => ?_
    rw [point]; split <;> simpa [t] using hr
  next t =>
  have t : ¬ (b.x.points w.val).There := fun k => t (ht.2 k)
  obtain ⟨a, ha, ta⟩ := (hs.2 _ hw).resolve_left t
  split
  · rw [← eo] at ha; cases ha
  next op _ =>
  obtain ⟨out, p⟩ := op
  obtain rfl : a = (out.val, p.val) := by rw [← eo] at ha; exact (Option.some.inj ha).symm
  obtain ⟨ring', count, k1, k2, k3⟩ := given_facts F (maskOf_mem ha)
  have lo : out.val < u.store.points.val.length := S.points.1 ▸ k2.1
  have lp : p.val < u.store.publics.val.length := S.publics.1 ▸ k3.1
  have v1 := S.points.2 _ lo
  have v2 := (S.publics.2 _ lp).resolve_right fun e => k3.2.2.2 e.1
  dsimp only at k1 k2 k3
  rw [k3.2.1, k3.2.2.1, ← k1.2.1, ← k1.2.2] at v2
  rw [k2.2.1, k2.2.2, ← k1.2.1, ← k1.2.2] at v1
  refine spec_bind (Batch.Proof.public_spec _ p lp) fun d e => spec_bind (e ▸ value_of L F.terms hb ring (.inl rfl) v2 (h.facts.shown _ k3.1)
    (value_bits v2 firm h.facts.wires.1) hi) fun reply h1 => spec_bind (Batch.Proof.point_spec _ out lo) fun d' e' =>
    spec_bind (e' ▸ value_of L F.terms hb ring (.inr rfl) v1 ta (points_bits h.facts S k2.1) hi) fun y h2 =>
    spec_mono (value_minus L F.terms hb h2 h1) fun r hr => ?_
  rw [point, show maskOf b.P w.val = some (out.val, p.val) from ha]
  simpa [t] using hr
theorem Known.small {P : Plan} (h : Known P C) : (C.Wide ↔ ∃ n, C.small = .Z n) := by
  cases h <;> simp [Dead.Wide, Dead.cls, deadK, deadF, deadP, deadL, fieldK, fieldF, fieldP, fieldL, checkK, checkF, checkP, classOf, zRing]
theorem carried_spec {H} {J : Held H} {held carried} (h : On C I u b) (hh : IsHeld C b J held carried) (n : Usize) (hn : Carries C b n.val) :
    sums.carried J held C.small n ⦃ r => Option.Rel (Loose C) r (carried n.val) ⦄ := by
  have L := h.laws
  have hP := h.facts.plan.1.terms
  have k := hh n hn
  unfold sums.carried
  refine spec_bind (Pₘ := fun o => o.isSome = true ↔ C.Wide) (by
    rw [L.known.small]; unfold field.width; split <;> simp [*]) fun o ho => ?_
  cases o
  swap
  · have c := ho.1 rfl
    rw [if_pos c] at k
    refine spec_bind k fun r hr => ?_
    rw [← hr]
    cases r with
    | none => simp
    | some a => simp [ct.open, Loose, c]
  · have c : ¬ C.Wide := fun e => by simpa using ho.2 e
    rw [if_neg c] at k
    refine spec_bind k fun r hr => ?_
    rw [← hr.1]
    cases r with
    | none => simp
    | some a =>
      obtain ⟨base, -, hb⟩ := spec_imp_exists (L.base hP C.whole rfl)
      simp only [branch_some, ct.open, bind_tc_ok]
      exact spec_bind ((L.smalls hP base hb).pt a (.inr (hr.2 a rfl))) fun y hy => (spec_ok _).2 (.some hy.1.loose)
/-- The coefficients of the link, made at the first call. -/
theorem link_spec [X : Ext] {aes} (A : Aes X aes) (W : Words64) (hu : Sees u b) (hf : Facts b u.views.val.length) (hc : IsCache cache b) :
    sums.Cache.link cache u ⦃ r c => IsCache c b ∧ (r.isSome ↔ b.link.isSome) ∧
      ∀ t ∈ r, ∃ y ∈ b.link, ∃ L ∈ b.P.link, Trace.IsTrace b.P y.1 (b.views (L.after.val + 3)) y.2 t ⦄ := by
  unfold sums.Cache.link
  refine spec_bind (Pₘ := fun o => (o.isSome ↔ b.link.isSome) ∧
    ∀ t ∈ o, ∃ y ∈ b.link, ∃ L ∈ b.P.link, Trace.IsTrace b.P y.1 (b.views (L.after.val + 3)) y.2 t) ?_ fun o ho => ?_
  · have k := hf.link
    split
    · rw [hu.1]
      split
      · next e => rw [e] at k; simp [k.1]
      · next L e =>
        rw [e] at k
        obtain ⟨k1, k2, k3, k4⟩ := k
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 k2
        have := u.views.property
        step as ⟨i, ei⟩
        refine spec_bind (Slice.index_usize_spec _ i (by simp; omega)) fun g eg => ?_
        have eg : bytes g.val = b.views (L.after.val + 3) := by
          rw [← hu.2.2.1 _ k4, Slots.view, getElem!_pos _ _ (by simpa using k4), eg]; simp [ei]
        refine spec_bind ((traces X aes A W b.P u.store b.x k1 hu.2.2.2).1 u.rid g u.without y.1 y.2 (by rw [hu.2.1, k3, hy])) fun t ht => ?_
        refine (spec_ok _).2 ⟨by simp [k2], fun t' e' => ⟨y, hy, L, e, ?_⟩⟩
        cases e'
        exact eg ▸ ht
    · next t e =>
      obtain ⟨y, hy, k⟩ := hc.2.2.2.2 t e
      exact (spec_ok _).2 ⟨by simp [e, show b.link = some y from hy], hc.2.2.2.2⟩
  · simp only [core.option.Option.as_ref, bind_tc_ok]
    exact (spec_ok _).2 ⟨⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, ho.2⟩, ho⟩

end Refine.SeedEngineFirm.Dispute
