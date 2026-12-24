import Refine.MoulinMajorityFull.Proof.ReshareRounds
import Refine.MoulinMajorityFull.Proof.ReshareRows
import Refine.MoulinMajorityFull.Proof.ReshareRowsReads
import Refine.MoulinMajorityFull.Proof.ReshareTrade
open _root_.Rust MoulinMajority MoulinMajority.ResharingField
open moulin_majority_full.field.Fp.Insts moulin_majority_full.field.Fq.Insts
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem rows_reshare (hok : G.Ok) {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} {i : Party G} {keep : OutputShares} {x : link.Link}
    {H : Here G} (hx : LinkRel .committed x H) (hA : ReshareAt H S key ρ i 5) (hi : i ∈ (Task.reshare S key ρ : MoulinMajority.Task G).receivers)
    {r : KP × ResharingField.Kq} {v : alloc.vec.Vec wire.Field} (hv : resharing.rows = ok v)
    {entry : alloc.vec.Vec U8}
    (hcut : cut (16, 32) (((rowsSent (.reshare S key ρ) i r).body keep).entry i) = ((rowsSent (.reshare S key ρ) i r).body keep).entry i)
    (he : bytes entry.val = MoulinMajority.pack [(false, 16), (true, 32)] (((rowsSent (.reshare S key ρ) i r).body keep).entry i)) :
    LandsLate (partyRole X.K) keep (·.line) X.toTables (link.Link.Insts.Moulin_majority_fullPrepRunning.carry x v (vecOne entry))
      (rowsSent (.reshare S key ρ) i r) H x.line fun ld x' _ l H' => LinkRel .committed x' H' ∧ x'.passed = x.passed ∧
        x'.keys = x.keys ∧ ReshareAt H' S key ρ i 6 ∧
        ∃ (okOP okNP okOQ okNQ : Prop) (zo zn : Vals),
          AtZero field.Fp.Insts.Moulin_majority_fullFieldScalar Check.IsP ld 0#usize .Old 0#usize 16 (fun k => (zo k).1) okOP ∧
          AtZero field.Fp.Insts.Moulin_majority_fullFieldScalar Check.IsP ld 0#usize .New 0#usize 16 (fun k => (zn k).1) okNP ∧
          AtZero field.Fq.Insts.Moulin_majority_fullFieldScalar Check.IsQ ld 0#usize .Old 1#usize 32 (fun k => (zo k).2) okOQ ∧
          AtZero field.Fq.Insts.Moulin_majority_fullFieldScalar Check.IsQ ld 0#usize .New 1#usize 32 (fun k => (zn k).2) okNQ ∧
          (okOP ∧ okOQ ↔ (fit G.point (Task.reshare S key ρ : MoulinMajority.Task G).parties (Task.reshare S key ρ : MoulinMajority.Task G).f l).isSome) ∧
          (okNP ∧ okNQ ↔ (fit G.point (Task.reshare S key ρ : MoulinMajority.Task G).receivers (G.f ρ) l).isSome) ∧
          (∀ c, fit G.point (Task.reshare S key ρ : MoulinMajority.Task G).parties (Task.reshare S key ρ : MoulinMajority.Task G).f l = some c →
            (∀ k < 16, (c 0 k).1 = (zo k).1) ∧ ∀ k < 32, (c 0 k).2 = (zo k).2) ∧
          (∀ c, fit G.point (Task.reshare S key ρ : MoulinMajority.Task G).receivers (G.f ρ) l = some c →
            (∀ k < 16, (c 0 k).1 = (zn k).1) ∧ ∀ k < 32, (c 0 k).2 = (zn k).2) := by
  set t : MoulinMajority.Task G := .reshare S key ρ with htdef
  have ht : H.l.task = t := hA.task
  have hme : H.l.party = i := hA.me
  have hok' : t.Ok := ht ▸ hA.ok
  have hnp : NewPoints t := ht ▸ hA.np
  have hnew : t.receivers ≠ ∅ := fun h => by
    have : (G.members ρ).Nonempty := hok'.2.2.2.2.2
    exact this.ne_empty h
  have hs := rows_from_spec (G := G)
  rw [hv] at hs
  obtain ⟨c, hvc, hfrom, hc⟩ := (spec_ok _).1 hs
  have hfl : H.l.task.rounds.getD H.l.n [] = [rowsEcho H.l.task] := by rw [ht, hA.count]; exact reshare_round5 S key ρ
  have htt : H.l.task.attempts = 0 := by rw [ht]; rfl
  have hall : allParties H.l.task = H.l.task.partyList ++ H.l.task.receiverList := rfl
  have hin : H.l.party ∈ H.l.task.receiverList := by rw [hme, ht]; exact (Finset.mem_sort _).2 hi
  have hflight : LinkRoundK .committed v (vecOne entry) H ((rowsSent t i r).body keep) (rowsSent t i r).echo
      (rowsSent t i r).lists false .other := by
    rw [← ht, ← hme]
    have htf := tradeFits_echo hA.attempts htt "rows" (H.l.task.partyList ++ H.l.task.receiverList) H.l.task.receiverList [(false, 16), (true, 32)] hfl hvc
      (.inr (.inl hfrom)) (Finset.sort_nodup _ _) (by rw [← hall]; exact allParties_length_le hok hA.ok) (by decide)
      (by decide) hA.seeds hA.runs hA.part (fun j hj hne => hA.keys j (by rw [hall]; exact hj) hne)
      (by rw [hA.count]; omega)
    exact echoRound_gen hok hA.ok hA.np hA.small hA.attempts htt (by rw [hA.count]; omega) "rows"
      (H.l.task.partyList ++ H.l.task.receiverList) H.l.task.receiverList [(false, 16), (true, 32)] (by decide) hfl hvc
      (fun kept => hc H.l.task H.l.n kept (by rw [ht]; exact hnew)) (by decide) hin (Finset.sort_nodup _ _)
      (le_trans (by rw [hall]; simp) (allParties_length_le hok hA.ok))
      (fun j hj _ => by
        rcases List.mem_append.1 hj with h | h
        · exact Finset.mem_union_left _ ((Finset.mem_sort _).1 h)
        · exact Finset.mem_union_right _ ((Finset.mem_sort _).1 h))
      (fun _ j hj hne => hA.keys j (by rw [hall]; exact List.mem_append_right _ hj) hne)
      (fun _ => List.mem_append_right _ hin) (fun _ => by rw [ht, hme]; exact hcut) (fun _ => by rw [ht, hme]; exact he) htf
  refine meets_weaken (landsLate_reshare hok hx hA (by norm_num) (rowsSent t i r) hflight) (fun _ _ h => h) ?_
  rintro t' x' w ⟨d, y0, rfl, hw, hR, hp, hkk, -, hA', y, H'', hO, hhf, hr, hl⟩
  refine ⟨d, y0, rfl, hw, hR, hp, hkk, hA', ?_⟩
  have hnd : ((rowsEcho H.l.task).senders H.l.task).Nodup := by rw [ht]; exact olds_news_nodup t hok'
  obtain ⟨kept, common, private', hL, hcf, hfs, hlst⟩ :=
    landed_one_listed hO hhf hA.attempts hfl hnd (.inr ⟨_, _, _, _, _, rfl⟩)
  have hfr : ∀ h0, (d.fields.val[0]'h0).from = .All := fun h0 => by
    simp only [hfs, hvc, List.getElem_cons_zero]; exact hfrom
  rw [ht] at hL hcf hlst
  rw [hl]
  exact rows_reads hok hok' hnp hL hcf hfr hlst

def ReshareRowsAt (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (i : Party G)
    (kr : alloc.sync.Arc (secret.Secret (alloc.vec.Vec U8))) : ℕ → link.Link → Here G → Prop
  | 3, x, H => LinkRel .committed x H ∧ ReshareAt H S key ρ i 5 ∧ x.passed.bv = LinkMath.owed [moulin_majority_full.key.COINS.val] ∧
      x.keys = kr
  | 4, x, H => LinkRel .committed x H ∧ ReshareAt H S key ρ i 6 ∧ x.passed.bv = LinkMath.owed [moulin_majority_full.key.COINS.val] ∧
      x.keys = kr
  | 5, x, H => LinkRel .committed x H ∧ ReshareAt H S key ρ i 6 ∧
      x.passed.bv = LinkMath.owed [moulin_majority_full.key.COINS.val, moulin_majority_full.key.LISTS.val] ∧ x.keys = kr
  | _, x, H => LinkRel .committed x H ∧ ReshareAt H S key ρ i 6 ∧
      x.passed.bv = LinkMath.owed [moulin_majority_full.key.COINS.val, moulin_majority_full.key.LISTS.val, moulin_majority_full.key.TIES.val] ∧ x.keys = kr

omit X in
theorem note_rel {x : link.Link} {H : Here G} (hx : LinkRel .committed x H) (c : U32) (hc : c.val < 64)
    (o : core.result.Result Unit End) :
    ∃ x', link.Link.Insts.Moulin_majority_fullPrepRunning.noted x c o = ok (o, x') ∧ LinkRel .committed x' H ∧ x'.line = x.line ∧
      x'.passed.bv = x.passed.bv ||| LinkMath.bitOf o.ok? c.val ∧ x'.keys = x.keys := by
  obtain ⟨r', hr, h1, h2⟩ := spec_imp_exists (link.Link.note_spec x c hc o)
  obtain ⟨hl, hn, hb, hsl⟩ := hx
  refine ⟨r'.2, ?_, ⟨?_, hn, hb, ?_⟩, ?_, ?_, by rw [h2]⟩
  · show link.Link.note x c o = _
    rw [hr, ← h1]
  · rw [h2]
    exact ⟨hl.group, hl.place, hl.keys, hl.sid, hl.digest, hl.round, hl.runs, hl.erased, hl.early, hl.seeds, hl.mode,
      hl.showing⟩
  · rw [h2]; exact hsl
  · rw [h2]
  · rw [h2]

theorem reshare_rows_party (hok : G.Ok) {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} (i : Party G)
    (kr : alloc.sync.Arc (secret.Secret (alloc.vec.Vec U8))) (hi : i ∈ (Task.reshare S key ρ : MoulinMajority.Task G).receivers) (keep : OutputShares) (r : KP × ResharingField.Kq)
    (entry : alloc.vec.Vec U8)
    (hcut : cut (16, 32) (((rowsSent (.reshare S key ρ) i r).body keep).entry i) = ((rowsSent (.reshare S key ρ) i r).body keep).entry i)
    (he : bytes entry.val = MoulinMajority.pack [(false, 16), (true, 32)] (((rowsSent (.reshare S key ρ) i r).body keep).entry i)) :
    ReshareRows (.reshare S key ρ) i link.Link.Insts.Moulin_majority_fullPrepRunning (·.line) (partyRole X.K) keep ρ r (ReshareRowsAt S key ρ i kr) entry := by
  refine ⟨fun x H v ⟨hx, hA, hp, hk⟩ hv => ?_, fun x H o ⟨hx, hA, hp, hk⟩ => ?_, fun x H o ⟨hx, hA, hp, hk⟩ => ?_⟩
  · refine meets_weaken (rows_reshare hok hx hA hi hv hcut he) (fun _ _ h => h) ?_
    rintro t' x' w ⟨d, y0, rfl, hw, hR, hpp, hkk, hA', rest⟩
    exact ⟨d, y0, rfl, hw, ⟨hR, hA', by rw [hpp]; exact hp, hkk.trans hk⟩, rest⟩
  · obtain ⟨x', e, hR, hl, hp', hk'⟩ := note_rel hx moulin_majority_full.key.LISTS (by unfold moulin_majority_full.key.LISTS; decide) o
    refine ⟨x', e, fun ho => ⟨hR, hA, ?_, hk'.trans hk⟩, hl⟩
    subst ho
    rw [hp', hp]
    simp only [LinkMath.owed, List.foldl_cons, List.foldl_nil]
    rfl
  · obtain ⟨x', e, hR, hl, hp', hk'⟩ := note_rel hx moulin_majority_full.key.TIES (by unfold moulin_majority_full.key.TIES; decide) o
    refine ⟨x', e, fun ho => ⟨hR, hA, ?_, hk'.trans hk⟩, hl⟩
    subst ho
    rw [hp', hp]
    simp only [LinkMath.owed, List.foldl_cons, List.foldl_nil]
    rfl

end Refine.MoulinMajorityFull
