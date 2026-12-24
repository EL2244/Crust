import Refine.MoulinMajorityFull.Proof.PackedDealRun
import Refine.MoulinMajorityFull.Proof.PackedRunCarry
import Refine.MoulinMajorityFull.Proof.PackedRunPartyArcs
import Refine.MoulinMajorityFull.Proof.PackedRunPartyCarry
open Refine.MoulinMajorityFull.Packed _root_.Rust MoulinMajority MoulinMajority.Packed
open moulin_majority_full.link.Link.Insts moulin_majority_full.packed.deal
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun.Party
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Common
open Classical
open Moulin.Engine (nth)
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}
variable {x₀ x : link.Link} {H₀ H : Here G}

omit X in
theorem parts_of {t : MoulinMajority.Task G} {j : Party G} {n : ℕ} {u : Bytes} (h : (cutBy [Field.pieceAt t j (.packed n)] u).isSome) :
    ∃ y, u = (Byte.givenParts t j n y).flatten := by
  obtain ⟨p, e, f⟩ := (cut_isSome_iff _ _).1 h
  obtain ⟨v, w, rfl, hw⟩ : ∃ v w, u = MoulinMajority.pack (Field.pieceAt t j (.packed n)).1 v ++ w ∧ w.length = 0 := by
    cases f with | cons a b => cases b; obtain ⟨v, w, rfl, hw⟩ := a; exact ⟨v, w, by simpa using e.symm, hw⟩
  rw [List.length_eq_zero_iff.1 hw, List.append_nil]
  set g0 := gotAt t j n (false, false, gives t false n)
  set g1 := gotAt t j n (true, false, gives t true n)
  set g2 := gotAt t j n (true, true, if n = 2 then (count t true).2 else 0)
  obtain ⟨⟨v0, e0⟩, r0⟩ := Bits.packs_cons.1 ⟨v, (rfl : MoulinMajority.pack [(false, g0.length), (false, g1.length), (true, g2.length)] v = _)⟩
  obtain ⟨⟨v1, e1⟩, v2, e2⟩ := Bits.packs_cons.1 r0
  have at' (z) (i : ℕ) (hi : i < (gotAt t j n z).length) : (gotAt t j n z).idxOf ((gotAt t j n z).getD i 0) = i := by
    rw [List.getD_eq_getElem _ _ hi]; exact (List.nodup_range.filter _).idxOf_getElem i hi
  refine ⟨fun b e => if b then ((v1 (g1.idxOf e)).1, (v2 (g2.idxOf e)).2) else v0 (g0.idxOf e), ?_⟩
  show MoulinMajority.pack [(false, g0.length), (false, g1.length), (true, g2.length)] v = _
  rw [← List.take_append_drop (Form.size [(false, g0.length)]) (MoulinMajority.pack _ v), e0,
    ← List.take_append_drop (Form.size [(false, g1.length)]) (List.drop _ _), e1, e2]
  simp only [Byte.givenParts, vectors, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  congr 1
  · exact Byte.pack_congr _ _ _ (fun i l => by simp [Form.span, span] at l; simp only [Bool.false_eq_true, if_false]; rw [at' _ i l])
      fun i l => by simp [Form.span, span] at l
  congr 1
  · exact Byte.pack_congr _ _ _ (fun i l => by simp [Form.span, span] at l; simp only [if_true]; rw [at' _ i l]) fun i l => by simp [Form.span, span] at l
  · exact Byte.pack_congr _ _ _ (fun i l => by simp [Form.span, span] at l) fun i l => by simp [Form.span, span] at l; simp only [if_true]; rw [at' _ i l]

omit X in
theorem made_congr {m} {t : MoulinMajority.Task G} {i : Party G} {o o' : PartyState G} (h : MadeIs m t i o) (e : o'.streams = o.streams) : MadeIs m t i o' := by
  obtain ⟨k, a, b⟩ := o; obtain ⟨k', a', b'⟩ := o'
  obtain rfl : k' = k := e
  exact ⟨h.plain, h.kept, h.kept_q, h.covers, h.ok⟩
theorem hashes_law (hS : Start x₀ H₀) (h : At x₀ H₀ 2 x H) :
    x.key_hashes ⦃ r => bytes r.val = (H.l.task.partners H.l.party).flatMap (toldOf H) ⦄ :=
  link.Link.key_hashes_spec (h.frame.t ▸ hS.fits) h.link nofun (by have := h.count.1; omega) (h.runs hS)

theorem deal_law (hS : Start x₀ H₀) (h : At x₀ H₀ 2 x H) (γ : ℕ → Broadcast G) {tries : Usize} (ht : tries.val = H₀.l.task.attempts)
    {more : alloc.vec.Vec wire.Field} {data : alloc.vec.Vec (alloc.vec.Vec U8)} {v v'}
    (hm : List.Forall₂ (FieldIs H₀.l.task 1 false) more.val [.octets H₀.l.task.partyList, .word 64]) (thin : ∀ c ∈ more.val, Thin c)
    (hd : data.val = [v, v']) (hv : x.key_hashes = ok v) :
    Meets X.toTables (·.line) endKind (exchange_packed_deal Moulin_majority_fullPrepRunning x tries more data)
      ((sendOn (partyRole X.K) true (sentAt H₀.l.task γ H₀.l.party 2)).run H) x.line fun r x' w => At x₀ H₀ 3 x' w.2 ∧
        (partyViews G).Keeps 2 H w.2 ∧ ∃ pts ld y, r = .Ok (pts, ld) ∧ w.1 = .done y ∧ LayoutIs pts.layout H₀.l.task ∧
          Packed.Holds H₀.l.task true true (valsOf true H₀.l.task H₀.l.party w.2.own) (valsQ H₀.l.task H₀.l.party w.2.own)
            (covers H₀.l.task H₀.l.party w.2.own) pts.plain pts.kept pts.kept_q pts.covers ∧
          ∃ nu : Std.Array U8 64#usize, link.received.Received.common ld 2#usize = ok (Std.Array.to_slice nu) ∧ bytes nu.val = w.2.l.ditherSalt := by
  have ok' := hS.packed
  have big := wide_max hS.wide
  have et := h.frame.t; have es := h.frame.party
  have cr : QuorumIs x.quorum.val H₀.l.task := et ▸ h.link.group
  have lm : more.val.length = 2 := hm.length_eq
  unfold exchange_packed_deal
  simp only [Moulin_majority_fullPrepRunning, Moulin_majority_fullPrepRunning.shared_deals, link.Link.impl.deals,
    Moulin_majority_fullPrepRunning.quorum, Moulin_majority_fullPrepRunning.carry, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
    packed.deal.packed_dealing, packed.deal.packed_taking, Moulin_majority_fullPrepRunning.link, bind_tc_ok, alloc.vec.Vec.with_capacity]
  refine meets_pre (Q := (· = x.deals)) (by
    cases x.deals <;> simp [core.option.Option.Insts.CoreCloneClone.clone, alloc.sync.Arc.Insts.CoreCloneClone.clone]) ?_
  rintro _ rfl
  refine meets_pre (Q := fun d : alloc.sync.Arc packed.deal.PackedDeals => DealsIs d.val H₀.l.task) ?_ fun deals hD => ?_
  · cases e : x.deals with
    | none => exact spec_bind (deal_of_spec hS.wide ok' cr tries ht) fun d hd => (spec_ok _).2 hd
    | some d => exact (spec_ok _).2 (hS.deals d (h.code.2.2.1 ▸ e))
  refine meets_pre (Usize.add_spec (x := more.len) (y := 1#usize) (by scalar_tac)) fun _ _ => ?_
  refine meets_pre (pack_field_spec hS.wide ok' cr hD) fun f ⟨hf, _, ef, ef'⟩ => ?_
  refine meets_pre (alloc.vec.Vec.push_spec _ _ (by simp; omega)) fun f1 e1 => ?_
  refine meets_pre (Audit.extend_spec _ field_clone f1 _ (by rw [e1, Audit.deref_val, lm]; simp; omega)) fun fs e2 => ?_
  obtain ⟨⟨made, entry⟩, em, hM, hE⟩ := spec_imp_exists (deal_packed_spec (h.ready hS) (et ▸ hD))
  simp only [em, Std.uncurry, bind_tc_ok]
  refine meets_pre (Usize.add_spec (x := data.len) (y := 1#usize) (by have := congrArg List.length hd; scalar_tac)) fun _ _ => ?_
  refine meets_pre (alloc.vec.Vec.push_spec _ _ (by simp; omega)) fun a1 u1 => ?_
  refine meets_pre (append_spec a1 _ (by rw [u1, hd]; simp; omega)) fun dt u2 => ?_
  have efs : fs.val = f :: more.val := by rw [e2, e1, Audit.deref_val]; rfl
  have edt : dt.val = [entry, v, v'] := by rw [u2, u1, hd]; rfl
  have eF : H₀.l.task.rounds.getD (2 - 1) [] = [.packed 2, .octets H₀.l.task.partyList, .word 64] := by rw [rounds_pk ok'.packed]; rfl
  have hv' := (spec_ok _).1 (hv ▸ hashes_law hS h)
  have n1 : H.l.n = 1 := by have := h.count.1; omega
  have fly := send_party hS h (by omega) (fs := fs) (dt := dt) (b := packBody H₀.l.task H₀.l.party H.own) (echo := ∅) (lists := false)
    (kept := false) (by rw [eF, efs]; exact .cons hf hm) (fun c m => by
      rw [efs] at m
      rcases List.mem_cons.1 m with rfl | m
      · rw [ef, ef']; simp
      · exact ⟨(thin c m).1.trans (by omega), (thin c m).2.1.trans (by omega)⟩) (by rw [edt, efs]; simp [lm])
    (fun i hi g e m => by
      rw [eF] at e
      rcases i with _ | _ | _ | i <;> simp [codeFields] at e <;> subst e
      · simp only [edt, List.getElem_cons_zero, show bytes entry.val = _ from hE, Here.entry, entryBytes, et, es, List.flatMap_def,
          show (H.staged .other).l.task = H₀.l.task from et, show (H.staged .other).l.party = H₀.l.party from es]
        exact gives_pure _ _
      · simp only [edt, List.getElem_cons_succ, List.getElem_cons_zero, hv', Here.entry, show (H.staged .other).l.n = 1 from n1, List.flatMap_def]
        exact gives_map _ (gives_mapM _ _ fun _ _ => gives_map _ (gives_fn _ _) _) _
      · cases m) (fun ⟨g, m, tg⟩ => by rw [eF] at m; simp at m; rcases m with rfl | rfl | rfl <;> cases tg) nofun
  rw [sendOn_party, ← bind_pure (StateT.run _ H)]
  refine meets_seq (R₁ := _) fly ?_ fun e z => ⟨z, by simp only [Std.uncurry, branch_err', residual_err', bind_tc_ok], rfl⟩
  rintro _ x' ⟨_, _⟩ ⟨ld, y, H', rfl, rfl, rfl, a3, hF⟩
  obtain ⟨u, eu, fit, hh⟩ := hF.given hS h (by omega) 0#usize rfl
  obtain ⟨z, ez⟩ := parts_of fit
  have et' := a3.frame.t; have es' := a3.frame.party
  have own : (tailed H' y).own.streams = H.own.streams := by funext j; show (H'.streams j).getD 0 = _; rw [hF.frame.named]; rfl
  have hM' : MadeIs made (tailed H' y).l.task (tailed H' y).l.party (tailed H' y).own := by
    rw [et', es', ← et, ← es]; exact made_congr hM own
  obtain ⟨pts, ep, hH, hL⟩ := spec_imp_exists (take_packed_spec (a3.ready hS) (et' ▸ hD) hM' u z (by rw [et', es']; exact ez)
    (tailed H' y).own rfl fun b k hk => by
      rw [et', es'] at *
      have c2 := (Packed.sizes G _ ok').counts
      have c0 : (count H₀.l.task false).2 = 0 := rfl
      have p3 : place H₀.l.task b 3 = (count H₀.l.task b).1 := by cases b <;> simp [place, Finset.sum_range_succ, gives]
      have p2 : place H₀.l.task b 2 = 0 := by cases b <;> simp [place, Finset.sum_range_succ, gives]
      show (tailed H' y).received b _ k = _
      rw [hh, Task.receives, if_neg ok'.packed]
      simp only [p2, p3, Nat.sub_zero]
      rw [if_pos ⟨Nat.zero_le _, by cases b <;> omega⟩])
  obtain ⟨kept, common, private', l, b1, -, b3, -, hLd, hcf, -, hc, -⟩ := hF.reads hS h
  rw [eF] at b3
  obtain ⟨s, es2, word, l64⟩ := word_at b1 hLd hcf hc (by rw [b3]; rfl) (by rw [b3]; simp) 2#usize (by rw [b3]; simp)
    (fun i' _ hi => by have : i' < 2 := hi; interval_cases i' <;> simp only [b3] <;> nofun) (by simp only [b3]; rfl)
  simp only [Std.uncurry, branch_ok', bind_tc_ok, eu, ep]
  rw [et', es'] at hH; rw [et'] at hL
  have nv : (Std.Array.from (n := 64#usize) s.val l64).val = s.val := Std.Array.from_val _ _
  exact fun _ => ⟨_, x', rfl, rfl, a3, hF.keeps h, pts, ld, _, rfl, rfl, hL, hH, Std.Array.from s.val l64,
    es2.trans (congrArg ok (Slice.ext _ _ ((Std.Array.val_to_slice _).trans nv).symm)),
    (congrArg bytes nv).trans (word.trans (hF.sets.nu.trans (if_pos n1)).symm)⟩
end Refine.MoulinMajorityFull.PackedRun.Party
