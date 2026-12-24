import Refine.MoulinMajorityFull.Proof.PackedRunDeal
import Refine.MoulinMajorityFull.Proof.PackedRunFour
import Refine.MoulinMajorityFull.Proof.PackedRunFourth
open Common Refine.MoulinMajorityFull.Packed _root_.Rust MoulinMajority MoulinMajority.Packed
open moulin_majority_full.dist moulin_majority_full.ntt moulin_majority_full.packed.prepare
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type} {C : Setting G Self S}

omit X in
theorem dy_loop (hw : System.Platform.numBits = 64) (held : Slice (alloc.vec.Vec U8)) {b : Bool} {n : ℕ} {f : ℕ → Fq} (hn : n ≤ 2 ^ 20)
    (h : owned held.val = if b then [] else [MoulinMajority.pack [(true, n)] (ofQ f)]) (v : alloc.vec.Vec field.Fq) (hv : v.val = []) :
    audit_rounds_loop0 ⟨0#usize, held.len⟩ v held ⦃ r => Audit.Tab IsQ r.val (if b = true then 0 else n) f ⦄ := by
  have big := wide_max hw
  have len : held.val.length = if b then 0 else 1 := by have := congrArg List.length h; cases b <;> simpa [owned] using this
  unfold audit_rounds_loop0
  refine Turns.span_loop _ (fun p (u : alloc.vec.Vec field.Fq) => Audit.Tab IsQ u.val (if p = 0 then 0 else n) f) _ _ _ _ (by simp)
    (by rw [hv]; exact .nil _) ?_ ?_
  · intro p it it' u hp e I
    have hp : p.val < held.val.length := by simpa using hp
    obtain rfl : b = false := by cases b; rfl; simp [len] at hp
    have p0 : p.val = 0 := by simp [len] at hp; omega
    rw [if_pos p0] at I
    have ey : bytes (held.val[p.val]).val = MoulinMajority.pack [(true, n)] (ofQ f) := by
      have := List.getElem_of_eq h (i := p.val) (by simpa [owned] using hp); simpa [owned, p0] using this
    have ly : (held.val[p.val]).val.length = Form.size [(true, n)] := by
      have := congrArg List.length ey; rwa [Byte.pack_length, bytes, List.length_map] at this
    have sz : Form.size [(true, n)] ≤ 2 ^ 23 := by rw [Bits.size_one]; simp only [MoulinMajority.width]; simp; omega
    simp only [Std.uncurry, audit_rounds_loop0.body, e, bind_tc_ok]
    step as ⟨w, hw'⟩
    refine spec_bind (Bits.read_values_spec fqLaws rfl (by rw [Audit.bits_q]; decide) (by rw [Audit.bits_q]; decide) _
      (by rw [Audit.deref_val, hw', ly]; omega)) fun x ⟨g, ex⟩ => ?_
    rw [Audit.deref_val, hw', ly, Audit.bits_q, show 8 * Form.size [(true, n)] / 23 = n from Bits.count_of_size true n, ey,
      show Bits.taken 23 n _ = _ from Bits.taken_pack true n _] at ex
    have T : Audit.Tab IsQ x.val n f := tab_wordsQ (ex.trans (by simp [Bits.wordsOf, ofQ])) g
    refine spec_bind (Audit.extend_spec _ (fun _ => rfl) u _ (by rw [Audit.deref_val, I.1, T.1]; omega)) fun u' hu =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hu, List.length_eq_zero_iff.1 I.1, Audit.deref_val, if_neg (by omega)]; exact T
  · intro it it' u e I
    simp only [Std.uncurry, audit_rounds_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by cases b <;> simpa [len] using I⟩

theorem audit_meets (hC : C.Ok) {x : Self} {s : S} {γ : ℕ → Broadcast G} {fl : packed.prepare.Flow} (h : Dealt2 C fl x γ s) :
    Meets X.toTables (line2 C) endKind (audit_rounds C.I x fl C.cls C.coord)
      ((earlyP C.p (staged C.t C.i γ 2 2)).run s) (C.line x)
      fun r z v => ∃ d γ', r = .Ok d ∧ v.1 = .done γ' ∧ Past 2 γ γ' ∧ After4 C d z γ' v.2 := by
  obtain ⟨mw, ms, st, hB, r1, r2, sq⟩ := h
  have ok' := hC.task
  have big := wide_max hC.wide
  obtain ⟨⟨-, k2, -⟩, ⟨-, -, -, -, -, -, u7⟩, -⟩ := Packed.sizes G C.t ok'
  have t32 := (Packed.attempts_bounds ok').2
  obtain ⟨o, eo, hm, -⟩ := hC.laws.linked x s (.inl ⟨3, st.stage⟩)
  unfold audit_rounds packed.prepare.Flow.sizes
  simp only [LawfulMonad.bind_assoc, bind_tc_ok, Std.uncurry, alloc.vec.Vec.with_capacity]
  refine meets_pre (pk_div_ceil_spec _ _ (by rw [st.pk.layout.k]; omega)) fun c h3 => ?_
  have h3 : c.val = polysPerUnit C.t := by rw [h3, st.pk.layout.k, show N.val = 256 by unfold N; rfl]; rfl
  refine meets_pre (candidates_packed_spec _ (by rw [st.attempts]; exact t32)) fun count hcount => ?_
  have hcount : count.val = C.t.candidates := by rw [hcount, st.attempts, ← audits_packed ok']; rfl
  refine meets_pre (empty_field .Dealt ok'.packed 2 true) fun f0 ⟨e0, ef0, g0, t0⟩ => ?_
  have co : COORDINATES.val = 2816 := by unfold COORDINATES; rfl
  refine meets_pre (Usize.mul_spec (x := COORDINATES) (y := count) (by scalar_tac)) fun i hi => ?_
  have hi : i.val = 2816 * C.t.candidates := by scalar_tac
  refine meets_pre (vector_values_q_spec i) fun v hv => meets_pre (field_new _ _) fun f ⟨f1, f2, f3, f4, f5⟩ => ?_
  refine meets_pre (field_from_spec _ _) fun f' ef => meets_pre (alloc.vec.Vec.push_spec _ _ (by simp [ef0]; omega)) fun fs1 e1 => ?_
  refine meets_pre (vector_bytes_spec _) fun w1 hw1 => meets_pre (word_field (t := C.t) (n := 2) (kept := true) hw1) fun g ⟨g1, g2⟩ => ?_
  refine meets_pre (alloc.vec.Vec.push_spec _ _ (by simp [e1, ef0]; omega)) fun fs e2 => ?_
  refine meets_pre (alloc.vec.Vec.push_spec _ _ (by simp; omega)) fun d1 u1 => ?_
  have efs : fs.val = [e0, f', g] := by rw [e2, e1, ef0]; rfl
  have gf : FieldIs C.t 2 true f' (.toCoordinator (C.t.rounders.sort (· ≤ ·)) [(true, 2816 * C.t.candidates)]) :=
    ef ▸ ⟨rfl, fun _ => ⟨nofun, by rw [show _ = f.to from rfl, f5]; nofun⟩, f1, by rw [VecsAre, show _ = f.entry.val from rfl, f2]; exact .cons (hi ▸ hv) .nil, f3⟩
  have rest (e : alloc.vec.Vec U8) (he : bytes e.val = if C.party = true ∧ C.i ∈ C.t.rounders then
      MoulinMajority.pack [(true, 2816 * C.t.candidates)] (C.t.plan.roundingMessage C.t C.i (C.p.own s)) else [])
      {F : core.result.Result (link.received.Received × Usize) End × Self × packed.program.Packed → Result (core.result.Result (audit.Drawn ×
        alloc.vec.Vec (Std.Array program.Masked 3#usize) × program.Wires) End × Self × packed.prepare.Flow)}
      (hok : ∀ ld x' p dr d h dy, link.received.Received.common ld 3#usize = ok dr → audit.Drawn.packed fl.on.rid dr fl.attempts = ok d →
        link.received.Received.impl.held ld 2#usize = ok h → audit_rounds_loop0 ⟨0#usize, h.len⟩ fl.dy h = ok dy →
        F (.Ok (ld, 1#usize), x', p) = build4 p c fl.attempts >>= fun z => fourth C.I x' fl C.cls C.coord d z.1 z.2.1 { p with wide := z.2.2 } dy)
      (herr : ∀ e x' p, F (.Err e, x', p) = ok (.Err e, x', { fl with packed := p })) :
      Meets X.toTables (line2 C) endKind (do
        let d2 ← d1.push e
        let v2 ← batch.fresh_of C.coord 1#usize
        let d3 ← d2.push v2
        exchange_packed C.run x fl.packed fl.ground true fs d3 false >>= F) ((earlyP C.p (staged C.t C.i γ 2 2)).run s) (C.line x)
        fun r z v => ∃ d γ', r = .Ok d ∧ v.1 = .done γ' ∧ Past 2 γ γ' ∧ After4 C d z γ' v.2 := by
    refine meets_pre (alloc.vec.Vec.push_spec _ _ (by simp [u1]; omega)) fun d2 u2 => ?_
    obtain ⟨v2, ev2, -⟩ := spec_imp_exists (fresh_spec C.coord 1#usize (by simp))
    rw [ev2, bind_tc_ok]
    refine meets_pre (alloc.vec.Vec.push_spec _ _ (by simp [u2, u1]; omega)) fun d3 u3 => ?_
    obtain ⟨w1, w3, -, -, -, w6⟩ := st.rests.room
    have fly := send_meets hC (n := 3) le_rfl (by omega) st.stage st.r3 st.pk hB st.ground
      (fun e m k => by rw [sq e (List.mem_of_mem_drop m)] at k; cases k) (absurd · (by omega)) (fun _ => ⟨r1, r2⟩) st.rests.reads
      ⟨w1.mono (by omega), w3.mono (by omega), by omega⟩ (fun _ => st.rests.ready.2) (absurd · (by omega)) (more := fs) (data := d3)
      (by rw [(further_eq ok'.packed).1, efs]; exact .cons g0 (.cons gf (.cons g1 .nil))) (fun y m => by
        simp only [efs, List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl
        exacts [t0, by rw [ef]; exact ⟨by rw [show _ = f.entry.val from rfl, f2]; simp, by rw [show _ = f.other_entry.val from rfl, f3, f2]; simp,
          by rw [show _ = f.to from rfl, f5]; nofun⟩, g2]) (by
        rw [(further_eq ok'.packed).1, u3, u2, u1]
        have fr := hC.laws.fresh x s v2 st.stage ev2
        have told : ((sentAt C.t γ C.i 3).body (C.p.own s)).toCoordinator = C.t.plan.roundingMessage C.t C.i (C.p.own s) := by rw [sentAt_three]
        cases hm' : C.party <;> simp [owned, entryAt, Field.senders, told, bytes] <;> simp [bytes, hm'] at he fr <;> simp [he, fr] <;> exact ite_self _)
    refine meets_staged (Q := fun d z r s' => d.2.val = giveAt 3 + 1 ∧ (if 3 = 4 then C.Mid d.1 z.1 s' else C.At (3 + 1) z.1 s') ∧
      LandsAt C.party C.t C.i C.R 3 d.1 r (C.p.own s) (C.p.own s') s' ∧ ∃ ms', Flew C 3 γ s fl.packed mw ms r s' z.2 ms') fly ?_
      fun e z => ⟨_, herr e z.1 z.2, rfl⟩
    rintro ⟨ld, first⟩ ⟨x', p⟩ r s' ⟨hf, h4, hL, ms', hF⟩
    obtain rfl : first = 1#usize := UScalar.eq_of_val_eq hf
    obtain ⟨er, ⟨dr, edr, sv, au, ro⟩, hd, ehd, hh⟩ := hL.three rfl
    have rid : bytes fl.on.rid.val = C.R.sid s' := by rw [hF.views.sid]; exact st.on.2.2.1
    obtain ⟨d, ed, hD⟩ := spec_imp_exists (Audit.packed_spec ok'.packed fl.on.rid dr fl.attempts st.attempts t32 (rid ▸ sv))
    have hD : Audit.DrawnIs d C.t r.audited r.rows := by rw [au, ro, ← rid]; exact hD
    obtain ⟨dy, edy, hdy⟩ := spec_imp_exists (dy_loop hC.wide hd (by omega) hh fl.dy (List.length_eq_zero_iff.1 (by simpa using st.dy.1)))
    have test : Packed.Test C.t (Function.update γ 3 r) 3 := by
      rw [test_three, Function.update_self]; exact ⟨hD.card, hD.within⟩
    obtain ⟨s1, -, -, s4, s5⟩ := st.rests.summed
    have st4 := st.next hC (by omega) ⟨⟨.refl _ _, st.rests.taken.1, st.rests.taken.2, Nat.le_add_right _ _, fun _ => st.rests.room.2.2.2.2.1 (by omega)⟩,
      .refl _ _, Nat.le_add_right _ _, st.rests.room.2.2.2.1, s4, s1, s5⟩ hB hF h4 (fun _ => ⟨er, test⟩) (absurd · (by omega)) hdy
    rw [hok ld x' p dr d hd dy edr ed ehd edy, if_pos test]
    refine meets_pre (build4_spec hC st4 c h3) fun z ⟨mw', b1, b2, b3, b4⟩ => ?_
    refine meets_weaken (fourth_meets hC (fl := fl) st4 rfl (by unfold Drawn; rw [Function.update_self]; exact hD) b1 rfl b2 b3 b4)
      (fun _ _ h => h) fun _ _ _ ⟨y, γ', e1, e2, pa, h⟩ => ⟨y, γ', e1, e2, fun e he => ?_, h⟩
    rw [pa e (by omega), Function.update_of_ne (by omega)]
  have a2 : (1#usize : Usize) + 2#usize = ok 3#usize := by
    obtain ⟨z, e, h⟩ := spec_imp_exists (Usize.add_spec (x := 1#usize) (y := 2#usize) (by scalar_tac))
    rw [e]; exact congrArg ok (UScalar.eq_of_val_eq h)
  have a1 : (1#usize : Usize) + 1#usize = ok 2#usize := by
    obtain ⟨z, e, h⟩ := spec_imp_exists (Usize.add_spec (x := 1#usize) (y := 1#usize) (by scalar_tac))
    rw [e]; exact congrArg ok (UScalar.eq_of_val_eq h)
  have l2 : audit_rounds_loop2 = audit_rounds_loop0 := rfl
  have l3 : audit_rounds_loop3 = audit_rounds_loop1 := rfl
  simp only [show C.run.link x = ok o from eo, bind_tc_ok]
  cases o with
  | none =>
    refine rest _ (by rw [← hm]; simp) (fun ld x' p dr d h dy e1 e2 e3 e4 => ?_)
      fun e x' p => by simp only [Std.uncurry, branch_err', residual_err', bind_tc_ok]
    simp only [Std.uncurry, branch_ok', bind_tc_ok, a2, a1, e1, e2, e3, e4, core.mem.drop, build4, fourth, LawfulMonad.bind_assoc,
      alloc.vec.Vec.with_capacity]
    rfl
  | some L =>
    have hm : C.party = true := hm.symm
    simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, l2, l3]
    refine meets_pre (hC.laws.rounded x s L fl.on _ _ st.stage eo st.on fun k => ?_) fun e he => rest e (by simpa [hm] using he)
      (fun ld x' p dr d h dy e1 e2 e3 e4 => ?_) fun e x' p => by simp only [Std.uncurry, branch_err', residual_err', bind_tc_ok]
    · have c1 := st.cx; have c2 := st.mq
      rw [if_pos (by simp [Setting.keeps, hm, k])] at c1 c2
      exact ⟨c1.deref, c2.deref⟩
    simp only [Std.uncurry, branch_ok', bind_tc_ok, a2, a1, e1, e2, e3, e4, core.mem.drop, build4, fourth, LawfulMonad.bind_assoc,
      alloc.vec.Vec.with_capacity, secret.Secret.Insts.CoreOpsDerefDeref.deref]
    rfl
end Refine.MoulinMajorityFull.PackedRun
