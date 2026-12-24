import Refine.MoulinMajorityFull.Proof.ReshareCoin
import Refine.MoulinMajorityFull.Proof.ReshareFields
import Refine.MoulinMajorityFull.Proof.ReshareSumRound
open _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem reshare_round4 (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) :
    (Task.reshare S key ρ : MoulinMajority.Task G).rounds.getD 4 [] = [coinEcho (Task.reshare S key ρ : MoulinMajority.Task G)] := by
  simp [Task.rounds, coinEcho]

theorem coin_reshare (hok : G.Ok) {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} {i : Party G} {keep : OutputShares} {x : link.Link}
    {H : Here G} (hx : LinkRel .committed x H) (hA : ReshareAt H S key ρ i 4) {fld : wire.Field} (hC : CoinField fld)
    {coins : alloc.vec.Vec U8}
    (hcut : H.l.party ∈ H.l.task.partyList →
      cut (16, 32) (((coinSent H.l.task H.l.party).body keep).entry H.l.party) = ((coinSent H.l.task H.l.party).body keep).entry H.l.party)
    (he : H.l.party ∈ H.l.task.partyList →
      bytes coins.val = MoulinMajority.pack [(false, 16), (true, 32)] (((coinSent H.l.task H.l.party).body keep).entry H.l.party)) :
    LandsLate (partyRole X.K) keep (·.line) X.toTables (link.Link.Insts.Moulin_majority_fullPrepRunning.carry x (vecOne fld) (vecOne coins))
      (coinSent H.l.task H.l.party) H x.line fun ld x' _ l H' => LinkRel .committed x' H' ∧ x'.passed = x.passed ∧
        x'.keys = x.keys ∧ ReshareAt H' S key ρ i 5 ∧
        ∃ (okP okQ : Prop) (z : Vals),
          AtZero field.Fp.Insts.Moulin_majority_fullFieldScalar Check.IsP ld 0#usize .Old 0#usize 16 (fun k => (z k).1) okP ∧
          AtZero field.Fq.Insts.Moulin_majority_fullFieldScalar Check.IsQ ld 0#usize .Old 1#usize 32 (fun k => (z k).2) okQ ∧
          (okP ∧ okQ ↔ (fit G.point H'.l.task.parties H'.l.task.f l).isSome) ∧
          ∀ c, fit G.point H'.l.task.parties H'.l.task.f l = some c → (∀ k < 16, (c 0 k).1 = (z k).1) ∧ ∀ k < 32, (c 0 k).2 = (z k).2 := by
  obtain ⟨a1, f, ha, hf, hfld⟩ := hC
  have hfl : H.l.task.rounds.getD H.l.n [] = [coinEcho H.l.task] := by rw [hA.task, hA.count]; exact reshare_round4 S key ρ
  have htt : H.l.task.attempts = 0 := by rw [hA.task]; rfl
  have hall : allParties H.l.task = H.l.task.partyList ++ H.l.task.receiverList := rfl
  have hseat : H.l.party ∈ H.l.task.partyList ++ H.l.task.receiverList := by
    rcases Finset.mem_union.1 hA.party with h | h
    · exact List.mem_append_left _ ((Finset.mem_sort _).2 h)
    · exact List.mem_append_right _ ((Finset.mem_sort _).2 h)
  have hflight : LinkRoundK .committed (vecOne fld) (vecOne coins) H ((coinSent H.l.task H.l.party).body keep)
      (coinSent H.l.task H.l.party).echo (coinSent H.l.task H.l.party).lists false .other := by
    have htf := tradeFits_echo hA.attempts htt "coin" H.l.task.partyList (H.l.task.partyList ++ H.l.task.receiverList) [(false, 16), (true, 32)] hfl
      (vecOne_val fld) (.inl (by rw [hfld])) (allParties_nodup hA.ok)
      (le_trans (by rw [hall]; simp) (allParties_length_le hok hA.ok)) (by decide) (by decide) hA.seeds hA.runs hA.part
      (fun j hj hne => hA.keys j (by rw [hall]; exact List.mem_append_left _ hj) hne) (by rw [hA.count]; omega)
    exact echoRound_gen hok hA.ok hA.np hA.small hA.attempts htt (by rw [hA.count]; omega) "coin" H.l.task.partyList
      (H.l.task.partyList ++ H.l.task.receiverList) [(false, 16), (true, 32)] (by decide) hfl (vecOne_val fld)
      (fun kept => coin_field_is ha hf hfld H.l.task (by rw [hA.task]; rfl) H.l.n kept) (by decide) hseat (allParties_nodup hA.ok)
      (allParties_length_le hok hA.ok)
      (fun j hj _ => (Finset.mem_sort _).1 hj)
      (fun _ j hj hne => hA.keys j (by rw [hall]; exact hj) hne)
      (fun h => (Finset.mem_sort _).2 (by simpa [coinSent] using h)) hcut he htf
  refine meets_weaken (landsLate_reshare hok hx hA (by norm_num) (coinSent H.l.task H.l.party) hflight) (fun _ _ h => h) ?_
  rintro t x' v ⟨d, w, rfl, hv, hR, hp, hkk, -, hA', y, H'', hO, hhf, hr, hl⟩
  refine ⟨d, w, rfl, hv, hR, hp, hkk, hA', ?_⟩
  have hnd : ((coinEcho H.l.task).senders H.l.task).Nodup := Finset.sort_nodup _ _
  obtain ⟨kept, common, private', hL, hc, hfs, hlst⟩ :=
    landed_one_listed hO hhf hA.attempts hfl hnd (.inr ⟨_, _, _, _, _, rfl⟩)
  have hfrom : ∀ h0, (d.fields.val[0]'h0).from = .Old := fun h0 => by
    simp only [hfs, vecOne_val, hfld, List.getElem_cons_zero]
  have e1 : v.2.l.task = H.l.task := by rw [hA'.task, hA.task]
  rw [e1, hl]
  exact coin_reads hok hA.ok hA.np hL hc hfrom hlst

def ReshareOpenAt (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (i : Party G)
    (kr : alloc.sync.Arc (secret.Secret (alloc.vec.Vec U8))) (n : ℕ) (x : link.Link) (H : Here G) : Prop :=
  LinkRel .committed x H ∧ ReshareAt H S key ρ i (3 + min n 2) ∧
    x.passed.bv = (if n = 3 then LinkMath.owed [moulin_majority_full.key.COINS.val] else LinkMath.owed []) ∧ x.keys = kr

theorem reshare_opens_party (hok : G.Ok) {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} (i : Party G)
    (kr : alloc.sync.Arc (secret.Secret (alloc.vec.Vec U8))) (keep : OutputShares)
    (sent coins : alloc.vec.Vec U8)
    (hsent : i ∈ (Task.reshare S key ρ : MoulinMajority.Task G).partyList →
      bytes sent.val = MoulinMajority.pack [(false, 2960), (true, 1312)] ((sumSent (.reshare S key ρ) i).body keep).sum)
    (hcut : i ∈ (Task.reshare S key ρ : MoulinMajority.Task G).partyList →
      cut (16, 32) (((coinSent (.reshare S key ρ) i).body keep).entry i) = ((coinSent (.reshare S key ρ) i).body keep).entry i)
    (hcoins : i ∈ (Task.reshare S key ρ : MoulinMajority.Task G).partyList →
      bytes coins.val = MoulinMajority.pack [(false, 16), (true, 32)] (((coinSent (.reshare S key ρ) i).body keep).entry i)) :
    ReshareOpens (.reshare S key ρ) i link.Link.Insts.Moulin_majority_fullPrepRunning (·.line) (partyRole X.K) keep (ReshareOpenAt S key ρ i kr)
      sent coins := by
  refine ⟨fun x H ⟨hx, hA, hp, hk⟩ => ?_, fun x H fld ⟨hx, hA, hp, hk⟩ hC => ?_, fun x H o ⟨hx, hA, hp, hk⟩ => ?_⟩
  · have ht := hA.task
    have hi := hA.me
    have hm := sums_reshare hok keep hx hA sent (by rw [ht, hi]; exact hsent)
    rw [ht, hi] at hm
    refine meets_weaken hm (fun _ _ h => h) ?_
    rintro r x' v ⟨dp, dq, y, rfl, hv, hR, hpp, hkk, hA', t1, t2⟩
    exact ⟨⟨hR, hA', by rw [hpp]; exact hp, hkk.trans hk⟩, dp, dq, y, rfl, hv, t1, t2⟩
  · have ht := hA.task
    have hi := hA.me
    have hL := coin_reshare hok hx hA hC (keep := keep) (coins := coins) (by rw [ht, hi]; exact hcut)
      (by rw [ht, hi]; exact hcoins)
    rw [ht, hi] at hL
    refine meets_weaken hL (fun _ _ h => h) ?_
    rintro r x' v ⟨d, w, rfl, hv, hR, hpp, hkk, hA', okP, okQ, z, hP, hQ, hok', hz⟩
    rw [hA'.task] at hok' hz
    exact ⟨d, w, rfl, hv, ⟨hR, hA', by rw [hpp]; exact hp, hkk.trans hk⟩, okP, okQ, z, hP, hQ, hok', hz⟩
  · obtain ⟨r, hr, h1, h2⟩ := spec_imp_exists (link.Link.note_spec x moulin_majority_full.key.COINS (by unfold moulin_majority_full.key.COINS; decide) o)
    obtain ⟨hl, hn, hb, hsl⟩ := hx
    refine ⟨r.2, ?_, fun ho => ⟨⟨?_, hn, hb, ?_⟩, hA, ?_, by rw [h2]; exact hk⟩, ?_⟩
    · show link.Link.note x moulin_majority_full.key.COINS o = _
      rw [hr, ← h1]
    · rw [h2]
      exact ⟨hl.group, hl.place, hl.keys, hl.sid, hl.digest, hl.round, hl.runs, hl.erased, hl.early, hl.seeds, hl.mode,
        hl.showing⟩
    · rw [h2]; exact hsl
    · rw [h2]
      subst ho
      simp only [if_false, show (2 : ℕ) ≠ 3 by decide] at hp
      simp only [if_true, hp, LinkMath.owed, List.foldl_cons, List.foldl_nil]
      rfl
    · rw [h2]

end Refine.MoulinMajorityFull
