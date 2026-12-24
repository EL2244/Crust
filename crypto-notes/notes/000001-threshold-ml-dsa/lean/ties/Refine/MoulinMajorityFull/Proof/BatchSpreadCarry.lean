import Refine.MoulinMajorityFull.Proof.BatchSpreadLast
import Refine.MoulinMajorityFull.Proof.BatchSpreadRows
import Refine.MoulinMajorityFull.Proof.BatchSpreadRun
import Refine.MoulinMajorityFull.Proof.OpenSpreadList
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull
namespace Spread
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {F : Type} {m : ℕ} [Fact m.Prime]
variable (s : Stage) (H₀ : Here G) (keep : OutputShares) (xv : OutputShares → Vals) (q' : Bool) (count : ℕ) (sp li : wire.Name)
variable {OpI : open.Opens F} (L : Laws OpI.fieldScalarInst m) (h : Half m) (points : secret.Secret (alloc.vec.Vec F))

theorem running (hok : G.Ok) (hw : System.Platform.numBits = 64) (hS : Coordinator.Sided OpI L h q')
    (hnew : H₀.l.task.receiverList = []) (hsz : H₀.l.task.partyList.length ≤ 128)
    (hfew : count < 2 ^ 22) {cr : quorum.Quorum} (hcr : QuorumIs cr H₀.l.task) (step : Step)
    (hf1 : (H₀.staged step).l.fields = [.batched (nameOf sp) (q', count)])
    (hf2 : ∀ l₁ : Link G, l₁.task = H₀.l.task → l₁.attempts = H₀.l.attempts → l₁.start = H₀.l.start → l₁.live = (H₀.staged step).l.live →
      l₁.n = H₀.l.n + 1 → l₁.fields = [.echo (nameOf li) H₀.l.task.partyList H₀.l.task.partyList [(q', H₀.l.task.groups count)]])
    (hgv0 : ∀ c, step ≠ .testValue c) (hseat : H₀.l.party ∈ H₀.l.task.parties) (hcount : 0 < count)
    (hpts : Goods L points.val)
    (hval : points.val.map L.val = halfRow h (cut (nOf q' count) (xv keep)) count) :
    RunningCore X.toTables link.Link.Insts.Moulin_majority_fullPrepRunning (·.line) (partyRole X.K) (SRel s H₀) (fun H => H.l.sid)
      (fun H => H.l.task) true (SRound s H₀ keep xv q' count sp li) (SOut s H₀ count sp li L h points cr) := by
  have core := Link.runningCoreKAt (X := X) hok s false
  refine ⟨?_, fun x H c o hR hc => ?_, fun x H hR => core.sid x H hR.1, fun x H hR => core.group x H hR.1,
    fun x H hR => core.link x H hR.1⟩
  · intro x H fs dt b echo lists spread st ⟨hL, hk, hle, hlive⟩ ⟨⟨⟨hF, hok', hfit, ht, hnp, hsm⟩, htf⟩, hgv, hsp, hec⟩
    obtain ⟨hx, hn, hb, hsl⟩ := hL
    refine meets_weaken (open_meets_exec (Link.send_kept_spec hok hx hn ht hnp hsm hF hok' hfit htf hsl)) (fun _ _ h => h) ?_
    rintro t x' ⟨v, H'⟩ ⟨⟨hx', hsl', ld, y, rfl, hv, hout, hfr, -, hkept⟩, l', hex⟩
    simp only at hv
    subst hv
    have hkk := sendHead_kept X.toTables b echo lists spread st H H' y _ _ hn hex
    have hll := sendHead_last X.toTables b echo lists spread st H H' y _ _ hex
    have hflown : (H.staged st).l.live = H.l.live ∧ (H.staged st).l.taken = H.l.taken := by
      cases st <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl (hgv _)
    refine ⟨⟨⟨hx', by rw [hfr.next]; omega, hfr.bare.trans hb, hsl'⟩, hk.trans hkk.1, by have := hkk.2.1; show H₀.l.n ≤ H'.l.n; omega,
      by rw [hll.2.2.1, hflown.1, hlive]⟩, ld, y, rfl, rfl, hout, fun hc => ?_, fun hc => ?_⟩
    ·
      obtain ⟨hnH, rfl, rfl, htk⟩ := hsp hc
      have hb' : H'.bare = false := hfr.bare.trans hb
      have htt : H'.l.task = H₀.l.task := hkk.1.t.trans hk.t
      have hss : H'.l.party = H₀.l.party := hkk.1.party.trans hk.party
      have h0 : h.other 0 := by rw [hS.half]; split_ifs <;> rfl
      have hcutO : ∀ k, h.other (cut (nOf q' count) (xv keep) k) := fun k => by
        rw [hS.half]; cases q' <;> simp [cut, nOf]
      have hcutZ : ∀ k, count ≤ k → cut (nOf q' count) (xv keep) k = 0 := fun k hk => by
        cases q' <;> simp [cut, nOf] <;> intro h' <;> omega
      have hs0 : (H₀.staged step).l.live = H₀.l.live ∧ (H₀.staged step).l.taken = H₀.l.taken := by
        cases step <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl (hgv0 _)
      have hfe : ({ H'.l with n := y.n } : Link G).fields = [.batched (nameOf sp) (q', count)] := by
        rw [hkept.fields, ← hf1]
        exact fields_congr hk.t hnH hk.attempts hk.start (by rw [hflown.1, hs0.1, hlive]) (by rw [hflown.2, hs0.2, htk])
      have hlast : H'.l.last.entry H'.l.party = codeword H₀.l.task.f (cut (nOf q' count) (xv keep)) (G.point H₀.l.party) := by
        rw [hkept.last, hss]; simp [spreadBody, hseat]
      have hgr : H'.l.task.groups count = groupsN count H₀.l.task.f := by rw [htt, groupsN_eq_per]; rfl
      obtain ⟨hoth, hzero⟩ := party_spread_lst hS hout hfr hb' hfe rfl (fun k => by
          rw [hlast]; exact (hS.sym _ _ _ _ hcutO).1)
        (fun k hk => by
          rw [hlast]
          have hg' : ceilDiv count (H₀.l.task.f + 1) ≤ k := by rw [htt] at hk; exact hk
          have hgk : count ≤ (H₀.l.task.f + 1) * k := by
            unfold ceilDiv at hg'
            have e := Nat.div_add_mod (count + (H₀.l.task.f + 1) - 1) (H₀.l.task.f + 1)
            have r := Nat.mod_lt (count + (H₀.l.task.f + 1) - 1) (show 0 < H₀.l.task.f + 1 by omega)
            have := Nat.mul_le_mul_left (H₀.l.task.f + 1) hg'
            omega
          refine hS.ext _ _ (hS.sym _ _ _ _ hcutO).1 h0 ?_
          rw [(hS.sym _ _ _ _ hcutO).2, h.zero]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hcutZ _ (by nlinarith), h.zero, mul_zero])
      refine ⟨hoth, fun j k hk => hzero j k (by rw [hgr]; exact hk), fun x' σ' hR' => ?_⟩
      obtain ⟨⟨hLx, -, -, -⟩, hk', -, -⟩ := hR'
      have hf1' : H₀.l.task.f + 1 < 2 ^ 32 := by have := f_lt_olds (hk.t ▸ ht); omega
      have hg22 : H'.l.task.groups count < 2 ^ 22 := by
        rw [htt]; unfold Task.groups ceilDiv
        exact lt_of_le_of_lt (Nat.div_le_of_le_mul (by rw [Nat.add_mul, one_mul]; have := Nat.le_mul_of_pos_right H₀.l.task.f hcount; omega)) hfew
      have hlenp : (alloc.vec.Vec.deref points).val.length = count := by
        rw [Audit.deref_val]; have := congrArg List.length hval; simpa [halfRow] using this
      have hrow : symbolsL ((alloc.vec.Vec.deref points).val.map L.val) (numL [G.point H'.l.party]) H'.l.task.f =
          halfRow h (H'.l.last.entry H'.l.party) (H'.l.task.groups count) := by
        rw [Audit.deref_val, hval, hlast, hgr, htt, hss]
        exact symbolsL_halfRow hS _ count hcutO hcutZ _ _
      refine spec_mono (party_spread_rows hS hw hok hout hfr hb' hfe rfl (by rw [htt, ← hk'.t]; exact hLx.group)
        (by rw [htt, hss, ← hk'.t, ← hk'.party]; exact hLx.place) (by rw [htt]; exact hk.t ▸ hkk.1.t ▸ hnp)
        (by rw [htt]; exact hnew) (by rw [htt]; exact hsz) (by rw [htt]; exact hf1') hg22 (alloc.vec.Vec.deref points)
        (by rw [Audit.deref_val]; exact hpts) (by rw [hlenp]; omega) hrow) fun rows hr => ?_
      have hgr0 : H₀.l.task.groups count = groupsN count H₀.l.task.f := by rw [groupsN_eq_per]; rfl
      simp only [htt] at hr
      rw [hgr0] at hr
      exact hr
    ·
      obtain ⟨hnH, rfl⟩ := hec hc
      have hb' : H'.bare = false := hfr.bare.trans hb
      have htt : H'.l.task = H₀.l.task := hkk.1.t.trans hk.t
      have hs0 : (H₀.staged step).l.live = H₀.l.live ∧ (H₀.staged step).l.taken = H₀.l.taken := by
        cases step <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl (hgv0 _)
      have hgr0 : H₀.l.task.groups count = groupsN count H₀.l.task.f := by rw [groupsN_eq_per]; rfl
      have hfe : ({ H'.l with n := y.n } : Link G).fields =
          [.echo (nameOf li) H'.l.task.partyList H'.l.task.partyList [(q', H₀.l.task.groups count)]] := by
        rw [hkept.fields, htt]
        exact hf2 (H.staged st).l hk.t hk.attempts hk.start (by rw [hflown.1, hs0.1, hlive]) hnH
      have hg22 : H₀.l.task.groups count < 2 ^ 22 := by
        unfold Task.groups ceilDiv
        exact lt_of_le_of_lt (Nat.div_le_of_le_mul (by rw [Nat.add_mul, one_mul]; have := Nat.le_mul_of_pos_right H₀.l.task.f hcount; omega)) hfew
      obtain ⟨hoth, hzero, hrows⟩ := listRows_party hS hw hok hout hfr hb' hfe (by rw [htt]; exact hcr)
        (by rw [htt]; exact hk.t ▸ hnp) (by rw [htt]; exact hk.t ▸ ht) (by rw [htt]; exact hk.t ▸ hsm)
        (by rw [htt]; exact hnew) hg22
      refine ⟨hoth, fun j k hk2 => hzero j k (by rw [hgr0]; exact hk2), fun q hq out hout' hroom => ?_⟩
      have := hrows q (by rw [htt]; exact hq) out hout' (by rw [hgr0]; exact hroom)
      rw [htt, hgr0] at this
      exact this
  · obtain ⟨x', hx', hR', hl'⟩ := core.noted x H c o hR.1 hc
    exact ⟨x', hx', ⟨hR', hR.2⟩, hl'⟩
end Spread
end Refine.MoulinMajorityFull
