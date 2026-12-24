import Refine.MoulinMajorityFull.Proof.PackedRunOpen
import Refine.MoulinMajorityFull.Proof.PackedRunRules
open Refine.MoulinMajorityFull.Packed Rust MoulinMajority.Packed
open moulin_majority_full.packed.prepare
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type} {C : Setting G Self S}

omit X in
theorem field_new {N : Usize} (r : wire.Route) (e : Std.Array wire.Vector N) :
    wire.Field.new r e ⦃ c => c.kind.val = routeKind r ∧ c.entry.val = e.val ∧ c.other_entry = c.entry ∧ c.from = routeFrom r ∧
      c.to = routeTo r ⦄ := by
  unfold wire.Field.new
  refine spec_bind (new_loop_spec _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]; scalar_tac)) fun l hl => ?_
  refine spec_mono (field_of_spec _ _) fun c ⟨h1, _, _, h4, h5, h6, h7, _⟩ => ⟨h1, ?_, by rw [h4, h5], h6, h7⟩
  rw [h4, hl]
  simp [alloc.vec.Vec.with_capacity]
omit X in
theorem word_field {t : MoulinMajority.Task G} {n kept} {v : wire.Vector} (hv : OctetsIs v 64) :
    wire.Field.new .Added (Array.make 1#usize [v]) ⦃ c => FieldIs t n kept c (.word 64) ∧ Thin c ⦄ :=
  spec_mono (field_new _ _) fun c ⟨a, b, d, e, f⟩ => ⟨⟨by rw [e]; rfl, fun _ => ⟨by rw [e]; nofun, by rw [f]; nofun⟩, a, ⟨v, b, hv⟩, e⟩,
    by rw [b]; simp, by rw [d, b]; simp, by rw [f]; nofun⟩
omit X in
theorem fresh_spec (hub : Option batch.CoordinatorPart) (k : Usize) (hk : k.val < 2) : batch.fresh_of hub k ⦃ _ => True ⦄ := by
  cases hub with
  | none => exact (spec_ok _).2 trivial
  | some h =>
    unfold batch.fresh_of
    step as ⟨a, _⟩
    simp only [Std.lift, bind_tc_ok]
    exact spec_mono (to_vec_val _ _ fun _ => rfl) fun _ _ => trivial
omit X in
theorem told_loop (told : Slice (alloc.vec.Vec U8)) (h : (owned told.val).flatten.length ≤ Usize.max) :
    deal_round_loop0 ⟨0#usize, told.len⟩ (alloc.vec.Vec.new U8) told ⦃ v => bytes v.val = (owned told.val).flatten ⦄ := by
  unfold deal_round_loop0
  refine Turns.span_loop _ (fun p (v : alloc.vec.Vec U8) => bytes v.val = (owned (told.val.take p)).flatten) _ _ _ _ (by simp) rfl ?_ ?_
  · intro p it it' u hp e I
    have hp : p.val < told.val.length := by simpa using hp
    have next : (owned (told.val.take (p.val + 1))).flatten = bytes u.val ++ bytes told.val[p.val].val := by
      rw [I, List.take_add_one, List.getElem?_eq_getElem hp, owned, owned, List.map_append, List.flatten_append]; simp
    have le : (owned (told.val.take (p.val + 1))).flatten.length ≤ (owned told.val).flatten.length := by
      conv_rhs => rw [← List.take_append_drop (p.val + 1) told.val]
      rw [owned, owned, List.map_append, List.flatten_append, List.length_append]; omega
    simp only [Std.uncurry, deal_round_loop0.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    refine spec_bind (Audit.extend_spec _ (fun _ => rfl) u _ (by
      rw [next, List.length_append, bytes, bytes, List.length_map, List.length_map] at le; rw [Audit.deref_val, hw]; omega))
      fun u' hu => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [next, hu, Audit.deref_val, hw]; simp [bytes]
  · intro it it' u e I
    simp only [Std.uncurry, deal_round_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩

theorem deal_meets (hC : C.Ok) {x : Self} {s : S} (γ : ℕ → Broadcast G) (hx : C.At 2 x s) {tries : Usize} (ht : tries.val = C.t.attempts) :
    Meets X.toTables (C.line) endKind (deal_round C.I x tries C.cls C.coord)
      ((earlyP C.p (staged C.t C.i γ 1 1)).run s) (C.line x)
      fun r z v => ∃ d γ', r = .Ok d ∧ v.1 = .done γ' ∧ Past 1 γ γ' ∧ Dealt2 C d z γ' v.2 := by
  have ok' := hC.task
  have big := wide_max hC.wide
  obtain ⟨a, ea, hc⟩ := hC.laws.quorumFits x s hx
  obtain ⟨o, v, eo, ev⟩ := hC.laws.hashes x s hx
  obtain ⟨-, -, -, m1, m2, -, -, -, -, new⟩ := (Packed.sizes G C.t ok').sizes
  have small : Small C.t := by
    have := (Packed.sizes G C.t ok').sizes
    simp only [Small, Task.partyList, Task.receiverList, new, List.length_append, Finset.length_sort, Finset.card_empty, deg] at *; omega
  unfold deal_round
  simp only [show C.run.quorum x = ok a from ea, show C.run.link x = ok o from eo, alloc.sync.Arc.Insts.CoreCloneClone.clone,
    alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, alloc.vec.Vec.with_capacity]
  refine meets_pre (quorum_count_spec hc small .Old) fun i hi => ?_
  have hi : i.val = C.t.parties.card := by rw [hi]; simp [sideParties, Task.partyList]
  refine meets_pre (Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac)) fun i1 h1 => ?_
  have told : link.TOLD.val = 192 := by unfold link.TOLD; rfl
  refine meets_pre (Usize.mul_spec (x := link.TOLD) (y := i1) (by scalar_tac)) fun i2 h2 => ?_
  refine meets_pre (vector_bytes_spec i2) fun w hw => meets_pre (field_new _ _) fun f ⟨f1, f2, f3, f4, f5⟩ => ?_
  refine meets_pre (alloc.vec.Vec.push_spec _ _ (by simp; omega)) fun fs1 e1 => meets_pre (vector_bytes_spec _) fun w1 hw1 => ?_
  refine meets_pre (word_field (t := C.t) (n := 1) (kept := false) hw1) fun g ⟨g1, g2⟩ => ?_
  refine meets_pre (alloc.vec.Vec.push_spec _ _ (by simp [e1]; omega)) fun fs e2 => ?_
  have efs : fs.val = [f, g] := by rw [e2, e1]; rfl
  have oct : OneOctets f.entry (octetsAt C.t 1 true) ∧ OneOctets f.entry (octetsAt C.t 1 false) := by
    have : i2.val = 192 * (C.t.parties.card - 1) := by scalar_tac
    constructor <;> exact ⟨w, f2, by simpa [octetsAt, ok'.packed, ← this] using hw⟩
  have hfs : List.Forall₂ (FieldIs C.t 1 false) fs.val [.octets C.t.partyList, .word 64] := efs ▸
    .cons ⟨by rw [f4]; rfl, fun _ => ⟨by rw [f4]; nofun, by rw [f5]; nofun⟩, f1, oct.1, f3 ▸ oct.2⟩ (.cons g1 .nil)
  have rest {F : core.result.Result (packed.deal.PackedPoints × link.received.Received) End × Self →
      Result (core.result.Result packed.prepare.Flow End × Self)}
      (hok : ∀ pts ld x' nu rid on o' own, link.received.Received.common ld 2#usize = ok (Std.Array.to_slice nu) → C.run.rid x' = ok rid →
        audit.Rounding.of C.cls a.val rid nu = ok on → C.run.link x' = ok o' →
        (if o'.isNone then link.received.Received.impl.held ld 0#usize >>= fun h =>
          deal_round_loop0 ⟨0#usize, h.len⟩ (alloc.vec.Vec.new U8) h else ok (alloc.vec.Vec.new U8)) = ok own →
        F (.Ok (pts, ld), x') = opening C.run x' a.val pts tries on own)
      (herr : ∀ e x', F (.Err e, x') = ok (.Err e, x')) :
      Meets X.toTables C.line endKind (do
        let d1 ← (alloc.vec.Vec.new (alloc.vec.Vec U8)).push v
        let v2 ← batch.fresh_of C.coord 0#usize
        let d2 ← d1.push v2
        packed.deal.exchange_packed_deal C.run x tries fs d2 >>= F) ((earlyP C.p (staged C.t C.i γ 1 1)).run s) (C.line x)
        fun r z v => ∃ d γ', r = .Ok d ∧ v.1 = .done γ' ∧ Past 1 γ γ' ∧ Dealt2 C d z γ' v.2 := by
    refine meets_pre (alloc.vec.Vec.push_spec _ _ (by simp; omega)) fun d1 u1 => ?_
    obtain ⟨v2, ev2, -⟩ := spec_imp_exists (fresh_spec C.coord 0#usize (by simp))
    rw [ev2, bind_tc_ok]
    refine meets_pre (alloc.vec.Vec.push_spec _ _ (by simp [u1]; omega)) fun d2 u2 => ?_
    refine meets_staged (Q := fun d x' _ s' => C.At 3 x' s' ∧ LayoutIs d.1.layout C.t ∧
        Packed.Holds C.t C.party C.party (C.V s') (valsQ C.t C.i (C.p.own s')) (covers C.t C.i (C.p.own s'))
          d.1.plain d.1.kept d.1.kept_q d.1.covers ∧
        (∃ nu : Std.Array U8 64#usize, link.received.Received.common d.2 2#usize = ok (Std.Array.to_slice nu) ∧ bytes nu.val = C.R.nu s') ∧
        (C.party = false → ∃ h, link.received.Received.impl.held d.2 0#usize = ok h ∧ (owned h.val).flatten = C.R.told s' ∧
          (C.R.told s').length ≤ Usize.max))
      (meets_weaken (hC.laws.deal x s γ tries fs d2 o v v2 hx ht hfs (fun c m => by
        rw [efs] at m
        rcases List.mem_pair.1 m with rfl | rfl
        exacts [by rw [Thin, f3, f2, f5]; simp [routeTo], g2]) (by rw [u2, u1]; rfl) eo ev ev2) (fun _ _ h => h)
        fun r x' w ⟨h1, _, pts, ld, y, e1, e2, h⟩ => ⟨(pts, ld), y, e1, e2, h1, h⟩) ?_ fun e x' => ⟨x', herr e x', rfl⟩
    rintro ⟨pts, ld⟩ x' r s' ⟨h3, hL, hH, ⟨nu, en, hn⟩, hh⟩
    obtain ⟨rid, er, hr⟩ := hC.laws.sid x' s' h3
    obtain ⟨o', eo', hm, -⟩ := hC.laws.linked x' s' (.inl ⟨3, h3⟩)
    obtain ⟨own, eown, hown⟩ : ∃ own : alloc.vec.Vec U8, (if o'.isNone then link.received.Received.impl.held ld 0#usize >>= fun h =>
        deal_round_loop0 ⟨0#usize, h.len⟩ (alloc.vec.Vec.new U8) h else ok (alloc.vec.Vec.new U8)) = ok own ∧
        (C.party = false → bytes own.val = C.R.told s') := by
      cases o' with
      | none =>
        obtain ⟨h, eh, h1, h2⟩ := hh hm.symm
        obtain ⟨own, e, ho⟩ := spec_imp_exists (told_loop h (h1 ▸ h2))
        exact ⟨own, by rw [if_pos (by simp), show link.received.Received.impl.held ld 0#usize = ok h from eh, bind_tc_ok, e], fun _ => ho.trans h1⟩
      | some L => exact ⟨_, if_neg (by simp), fun e => absurd (hm.trans e) (by simp)⟩
    rw [hok pts ld x' nu rid ⟨C.cls, a.val.f, rid, nu⟩ o' own en er rfl eo' eown, if_pos (test_other (by omega))]
    obtain ⟨_, e, fl, rfl, hD⟩ := spec_imp_exists (opening_spec hC (Function.update γ (1 + 1) r) h3 hc hL hH ht
      (on := ⟨C.cls, a.val.f, rid, nu⟩) ⟨rfl, hc.f, hr, hn⟩ hown)
    rw [e]
    exact meets_done ⟨fl, _, rfl, rfl, fun e he => Function.update_of_ne (by omega) _ _, hD⟩
  have back (nu : Std.Array U8 64#usize) :
      core.array.TryFromArrayCopySlice.try_from 64#usize core.marker.CopyU8 (Std.Array.to_slice nu) = ok (.Ok nu) := by
    simp [core.array.TryFromArrayCopySlice.try_from]
  have loops : deal_round_loop1 = deal_round_loop0 := rfl
  cases o with
  | none =>
    obtain rfl : alloc.vec.Vec.new U8 = v := by simpa [batch.key_hashes_of] using ev
    refine rest (fun pts ld x' nu rid on o' own e1 e2 e3 e4 e5 => ?_) fun e x' => by simp [Std.uncurry, branch_err', residual_err']
    simp only [Std.uncurry, branch_ok', bind_tc_ok, e1, back, core.result.Result.expect, e2, e3, e4, core.mem.drop, opening]
    cases o' <;> simp only [Option.isNone, core.option.Option.is_none, if_true, Bool.false_eq_true, if_false] at e5 ⊢
    · rw [← bind_assoc, e5, bind_tc_ok]
    · obtain rfl : alloc.vec.Vec.new U8 = own := by simpa using e5
      rfl
  | some L =>
    simp only [show link.Link.key_hashes L = ok v from ev, bind_tc_ok, loops]
    refine rest (fun pts ld x' nu rid on o' own e1 e2 e3 e4 e5 => ?_) fun e x' => by simp [Std.uncurry, branch_err', residual_err']
    simp only [Std.uncurry, branch_ok', bind_tc_ok, e1, back, core.result.Result.expect, e2, e3, e4, core.mem.drop, opening]
    cases o' <;> simp only [Option.isNone, core.option.Option.is_none, if_true, Bool.false_eq_true, if_false] at e5 ⊢
    · rw [← bind_assoc, e5, bind_tc_ok]
    · obtain rfl : alloc.vec.Vec.new U8 = own := by simpa using e5
      rfl
end Refine.MoulinMajorityFull.PackedRun
