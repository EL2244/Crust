import Refine.MoulinMajorityFull.Proof.ClaimKeepsRun
import Refine.MoulinMajorityFull.Proof.ClaimKeepsShowChain
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)
theorem keeps_show (hR : Reach k M) (d : Drawn) (h : Party G) (y : Handle) (f : Fault) (c : ℕ) :
    StepKeeps k N fin out last pq r M d (.ask h (.disclose y) f c) := by
  intro n w t hist u ht hn res hres hst
  obtain ⟨hnone, htie⟩ := ht.procs h
  cases hq : w.proc h with
  | none =>
    have hp : t.1.procs h = none := hnone.1 hq
    have hr : St.host k N (.ask h (.disclose y) f c) t.1 = Prog.ret (.word false, t.1) := by
      simp only [St.host, St.ask, hp]; rfl
    rw [fedQ_pure k N fin out last _ _ u t _ hr] at hres
    have hres' := (PMF.mem_support_pure_iff _ _).1 hres
    subst hres'
    have hkeep : (Move.ask h (.disclose y) f c : Move G).keep hist [] = hist := by simp [Move.keep, Move.isOra]
    have e1 : World.move k N (partyQ pq) (Tables.of k r d) u (.ask h (.disclose y) f c) w = (.word false, w) := by
      simp only [World.move, hq]
    rw [e1, hkeep]
    exact ⟨rfl, ht.mono k N fin out last pq (by omega)⟩
  | some q =>
    obtain ⟨p, hp⟩ : ∃ p, t.1.procs h = some p := Option.ne_none_iff_exists'.1 (fun e => by simp [hnone.2 e] at hq)
    obtain ⟨hpt, hc, hk1, hk2, hfl⟩ := htie q p hq hp
    have hpass : w.Passes k N h (.disclose y) ↔ t.1.Passes k N h p (.disclose y) := by
      simp [World.Passes, St.Passes, World.Admits, St.Admits, World.Caps, St.Caps, hc]
    by_cases hv : t.1.Passes k N h p (.disclose y) ∧ c < 2 ^ 64 ∧
        (f.fails = true → ∀ d, Public.disclose y ≠ .start d ∧ Public.disclose y ≠ .join d)
    · have hw : w.Passes k N h (.disclose y) ∧ c < 2 ^ 64 ∧
          (f.fails = true → ∀ d, Public.disclose y ≠ .start d ∧ Public.disclose y ≠ .join d) := ⟨hpass.2 hv.1, hv.2⟩
      let box : Box := ⟨u, f, w.disk h, c⟩
      let s₁ : SignerQ B W := { q with party := { q.party with host := q.party.host.enter box }, calls := q.calls + 1 }
      have hqc : q.calls < 2 ^ 39 := by rw [hpt.qcalls, ← hc]; exact hw.1.calls39
      let p₁ : Proc G := { p with calls := p.calls + 1 }
      by_cases hlk : (if p₁.dead ∨ y.1 ≠ p₁.number then none else p₁.runs.lookup y.2) = none
      · have hr : St.host k N (.ask h (.disclose y) f c) t.1 = Prog.ret (.sent none, t.1.put h p₁) := by
          simp only [St.host, St.ask, hp]; rw [if_pos hv]; simp only [St.disclose]; rw [hlk]; rfl
        rw [fedQ_pure k N fin out last _ _ u t _ hr] at hres
        have hres' := (PMF.mem_support_pure_iff _ _).1 hres
        subst hres'
        have hkeep : (Move.ask h (.disclose y) f c : Move G).keep hist [] = hist := by simp [Move.keep, Move.isOra]
        rw [hkeep]
        have hQ : (partyQ pq).call (Tables.of k r d) (.disclose y) box q = .ok (.sent none, s₁) := by
          show SignerQ.call pq (Tables.of k r d) (.disclose y) box q = _
          unfold SignerQ.call; rw [if_neg (not_not.2 hqc)]
          show s₁.showRun (pq.run (Tables.of k r d)) y = _
          have hnum : s₁.number = p.number := hpt.number
          unfold SignerQ.showRun SignerQ.own
          by_cases hy : y.1 = p.number
          · rw [if_pos (show y.1 = s₁.number by rw [hnum]; exact hy)]
            simp only
            have hdead : p.dead = !q.party.host.sound := hpt.mem.dead
            by_cases hd : p.dead = true
            · have hs : q.party.host.sound = false := by cases e : q.party.host.sound <;> simp_all
              obtain ⟨hw0, hr0⟩ := hpt.cleared hs
              have hs1 : s₁.party.host.sound = false := hs
              unfold PartyQ.showEnd
              rw [sound_cleared s₁.party hs1 hw0 hr0]
              first | (simp only [Functor.map, Aeneas.Std.bind_ok, pure]; rfl) | (simp only [Functor.map, Aeneas.Std.bind_ok, pure])
            · have hs : q.party.host.sound = true := by cases e : q.party.host.sound <;> simp_all
              have hs1 : s₁.party.host.sound = true := hs
              have hlk' : p.runs.lookup y.2 = none := by
                have : ¬ (p₁.dead ∨ y.1 ≠ p₁.number) := by simp [p₁, hd, hy]
                rw [if_neg this] at hlk; exact hlk
              have hwt : s₁.party.waiting y.2 = none := by
                cases e : s₁.party.waiting y.2 with
                | none => rfl
                | some x =>
                  obtain ⟨rr, hrr, r1, -, -, -⟩ := hpt.runs y.2 x.1 x.2.1 x.2.2 e
                  have : (p.runs.lookup y.2).isSome := by
                    rw [← r1]; exact lookup_isSome_of_mem hrr
                  simp [hlk'] at this
              unfold PartyQ.showEnd
              rw [sound_ok s₁.party hs1]
              simp only [hwt]
              first | (simp only [Functor.map, Aeneas.Std.bind_ok, pure]; rfl) | (simp only [Functor.map, Aeneas.Std.bind_ok, pure])
          · rw [if_neg (show ¬ y.1 = s₁.number by rw [hnum]; exact hy)]
            rfl
        have e1 : World.move k N (partyQ pq) (Tables.of k r d) u (.ask h (.disclose y) f c) w =
            w.take h (.disclose y) (.ok (.sent none, s₁)) := by
          simp only [World.move, hq]; rw [if_pos hw]; exact congrArg _ hQ
        rw [e1]
        refine ⟨(congrArg Prod.fst (take_keep' pq w h (.disclose y) (.sent none) s₁ rfl (ht.fit h))).trans rfl, ?_⟩
        have hled : LedgerTied k (Tables.of k r d) (t.st.put h p₁) t.held t.state
            (w.take h (.disclose y) (.ok (.sent none, s₁))).2 := by
          rw [take_keep' pq w h _ _ _ rfl (ht.fit h)]
          have hlg : ({ w with
                proc := update w.proc h (some s₁)
                calls := update w.calls h (w.calls h + 1)
                log := ⟨h, (w.started h).1, (w.started h).2, .disclose y, .sent none, w.disk h⟩ :: w.log } :
              World (partyQ pq) (Tables.of k r d)).ledger = w.ledger := by
            rw [ledger_cons w _ _ rfl]
            show Ledger.step (Tables.of k r d) w.ledger _ = w.ledger
            simp only [Ledger.step]
            exact files_same' w.ledger _ (by rw [ht.ledger.disks])
          have hap := aprr_of ht.ledger (hsp_put (p1 := p₁) hp (fun _ h => h) (fun _ _ h => h) rfl) (congrArg Ledger.approved hlg) (congrArg Ledger.runs hlg) rfl
          apply LedgerTied.congr ht.ledger (hap := hap.1) (hrr := hap.2)
          all_goals first | rfl | (rw [hlg]) | skip
          intro h' hne
          try rw [hlg]
          refine ht.ledger.grants h' ?_
          by_cases e : h' = h
          · subst e; rw [hq]; simp
          · simpa [update_of_ne e] using hne
        exact tied_word (ht := ht) (hh := fun _ h => h) (hq := hq) (hp := hp) (hf := rfl) (hro := rfl)
          (hready := by exact ht.ready h q p hq hp)
          (happ := approvedTied_enter (ht.approvals h q p hq hp) box (p.calls + 1))
          (hoapp := fun _ _ _ _ _ _ ha => ha) (hcalls := rfl) (hkg := ⟨Nat.le_succ_of_le hk1, Nat.le_succ_of_le hk2⟩)
          (hpt := procTied_enter (s' := t.st.put h p₁) hpt box hfl.symm ⟨rfl, rfl, rfl⟩ (p.calls + 1))
          (hoth := fun _ _ _ _ _ _ hpt1 => procTied_congr hpt1 ⟨rfl, rfl, rfl⟩) (hd := ⟨rfl, rfl, rfl, rfl⟩) (hled := hled)
          (hgood := ht.good) (hz := by intro y v hv; cases hv) (htitles := ht.titles) (hzr := by intro rb hb; cases hb)
          (hhost := ht.hosted h p hp) (htakes := takes_call _ q pq (.disclose y) box (ht.takes h q hq) _ (show SignerQ.call pq (Tables.of k r d) (.disclose y) box q = _ from hQ))
      · obtain ⟨rn, hrn⟩ := Option.ne_none_iff_exists'.1 hlk
        have hlive : ¬ (p₁.dead ∨ y.1 ≠ p₁.number) := by
          intro hc; rw [if_pos hc] at hrn; cases hrn
        rw [if_neg hlive] at hrn
        have hlk' : p.runs.lookup y.2 = some rn := hrn
        have hdead : p.dead = false := by simpa [p₁] using (not_or.1 hlive).1
        have hy : y.1 = p.number := by simpa [p₁] using (not_or.1 hlive).2
        obtain ⟨s', d', b', hpath, hres2⟩ := fed_path k N fin out last (Tables.of k r d) _ u t res hres
        have hr : St.host k N (.ask h (.disclose y) f c) t.1 = (fun yv : Option Bytes => ((.sent (yv.bind leaving) : Shown),
            (t.1.put h p₁).put h (p₁.dropOwner rn.owner))) <$> real (.abort rn.c) := by
          simp only [St.host, St.ask, hp]; rw [if_pos hv]; simp only [St.disclose]; rw [if_neg hlive, hrn]
        change Approvals.Path _ (St.host k N _ t.1) _ _ _ at hpath
        rw [hr] at hpath
        have key : WpRun k last (Tables.of k r d) ((fun yv : Option Bytes => ((.sent (yv.bind leaving) : Shown),
            (t.1.put h p₁).put h (p₁.dropOwner rn.owner))) <$> real (.abort rn.c)) (t.held, feedBelow t u, [])
            (fun a z' => ∃ yv, a = (.sent (yv.bind leaving), (t.1.put h p₁).put h (p₁.dropOwner rn.owner)) ∧
              GateRun k last (Tables.of k r d) (.inl (.inr (.abort rn.c))) (t.held, feedBelow t u, []) yv z') := by
          rw [wpRun_map, wpRun_real]; intro yv z' hg; exact ⟨yv, rfl, hg⟩
        obtain ⟨yv, hres1, hg⟩ := key _ _ hpath
        obtain ⟨hd', hl1, hl2⟩ := stop_post hg
        cases hwq' : q.party.waiting y.2 with
        | none =>
          have hmem : (y.2, rn) ∈ p.runs := mem_of_lookup hlk'
          obtain ⟨hcl, hfar, hrdy⟩ := hpt.closed (y.2, rn) hmem hwq'
          have hbelow : yv = none ∧ b' = feedBelow t u ∧ res.2.2 = [] := by
            by_cases hl : ∃ τ ∈ t.held.traces[rn.c]?, τ.live = true
            · exact lowerAct_stop_closed k last (Tables.of k r d) rn.c (feedBelow t u) hcl [] yv b' res.2.2 (hl1 hl)
            · exact hl2 hl
          obtain ⟨rfl, rfl, hpts⟩ := hbelow
          subst hd'
          have hs : q.party.host.sound = true := by
            have h1 := hpt.mem.dead
            cases e : q.party.host.sound with
            | true => rfl
            | false => rw [hdead, e] at h1; exact absurd h1 (by decide)
          have hQ : (partyQ pq).call (Tables.of k r d) (.disclose y) box q = .ok (.sent none, s₁) := by
            show SignerQ.call pq (Tables.of k r d) (.disclose y) box q = _
            unfold SignerQ.call; rw [if_neg (not_not.2 hqc)]
            show s₁.showRun (pq.run (Tables.of k r d)) y = _
            have hnum : s₁.number = p.number := hpt.number
            unfold SignerQ.showRun SignerQ.own
            rw [if_pos (show y.1 = s₁.number by rw [hnum]; exact hy)]
            simp only
            have hs1 : s₁.party.host.sound = true := hs
            have hwt : s₁.party.waiting y.2 = none := hwq'
            unfold PartyQ.showEnd
            rw [sound_ok s₁.party hs1]
            simp only [hwt]
            first | (simp only [Functor.map, Aeneas.Std.bind_ok, pure]; rfl) | (simp only [Functor.map, Aeneas.Std.bind_ok, pure])
          have e1 : World.move k N (partyQ pq) (Tables.of k r d) u (.ask h (.disclose y) f c) w =
              w.take h (.disclose y) (.ok (.sent none, s₁)) := by
            simp only [World.move, hq]; rw [if_pos hw]; exact congrArg _ hQ
          have hkeep : (Move.ask h (.disclose y) f c : Move G).keep hist res.2.2 = hist := by simp [Move.keep, Move.isOra, hpts]
          rw [e1, hkeep, hres2]
          obtain ⟨e3, e4⟩ := Prod.mk.inj hres1
          rw [e4]
          refine ⟨(congrArg Prod.fst (take_keep' pq w h (.disclose y) (.sent none) s₁ rfl (ht.fit h))).trans e3.symm, ?_⟩
          have hput : (t.1.put h p₁).put h (p₁.dropOwner rn.owner) = t.st.put h (p₁.dropOwner rn.owner) := put_put' _ _ _ _
          rw [hput]
          have hrun : ∀ e ∈ (p₁ : Proc G).runs, (s₁.party.waiting e.1).isSome → e.1 ≠ rn.owner ∧ e.2.owner ≠ rn.owner := by
            intro e he hws
            obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hws
            obtain ⟨rr, hrr, r1, r2, -, -⟩ := hpt.runs e.1 x.1 x.2.1 x.2.2 hx
            obtain ⟨n1, n2⟩ := hfar e.1 x.1 x.2.1 x.2.2 hx
            have he' := eq_of_fst_nodup hpt.nodup hrr he r1
            refine ⟨n1, ?_⟩
            rw [← he', r2]; exact n2
          have hled : LedgerTied k (Tables.of k r d) (t.st.put h (p₁.dropOwner rn.owner)) t.held t.state
              (w.take h (.disclose y) (.ok (.sent none, s₁))).2 := by
            rw [take_keep' pq w h _ _ _ rfl (ht.fit h)]
            have hlg : ({ w with
                  proc := update w.proc h (some s₁)
                  calls := update w.calls h (w.calls h + 1)
                  log := ⟨h, (w.started h).1, (w.started h).2, .disclose y, .sent none, w.disk h⟩ :: w.log } :
                World (partyQ pq) (Tables.of k r d)).ledger = w.ledger := by
              rw [ledger_cons w _ _ rfl]
              show Ledger.step (Tables.of k r d) w.ledger _ = w.ledger
              simp only [Ledger.step]
              exact files_same' w.ledger _ (by rw [ht.ledger.disks])
            have hap := aprr_of ht.ledger (hsp_put (p1 := p₁.dropOwner rn.owner) hp (fun _ h => h)
              (fun b rd hb => by rw [show (p₁.dropOwner rn.owner).ready = drop' p₁.ready rn.owner from rfl, lookup_drop'] at hb; split_ifs at hb; exact hb) rfl)
              (congrArg Ledger.approved hlg) (congrArg Ledger.runs hlg) rfl
            apply LedgerTied.congr ht.ledger (hap := hap.1) (hrr := hap.2)
            all_goals first | rfl | (rw [hlg]) | skip
            intro h' hne
            try rw [hlg]
            refine ht.ledger.grants h' ?_
            by_cases e : h' = h
            · intro h0; rw [e, hq] at h0; cases h0
            · simpa [update_of_ne e] using hne
          exact tied_word (ht := ht) (hh := fun _ h => h) (hq := hq) (hp := hp) (hf := rfl) (hro := rfl)
            (hready := by exact readyTied_dropStale (ht.ready h q p hq hp) rn.owner hrdy)
            (happ := approvedTied_dropStale (approvedTied_enter (ht.approvals h q p hq hp) box (p.calls + 1)) rn.owner hrun)
            (hoapp := fun _ _ _ _ _ _ ha => ha) (hcalls := rfl) (hkg := ⟨Nat.le_succ_of_le hk1, Nat.le_succ_of_le hk2⟩)
            (hpt := procTied_dropStale (procTied_enter (s' := t.st.put h (p₁.dropOwner rn.owner)) hpt box hfl.symm
              ⟨rfl, rfl, rfl⟩ (p.calls + 1)) (e := (y.2, rn)) hmem hwq')
            (hoth := fun _ _ _ _ _ _ hpt1 => procTied_congr hpt1 ⟨rfl, rfl, rfl⟩) (hd := ⟨rfl, rfl, rfl, rfl⟩) (hled := hled)
            (hgood := ht.good) (hz := by intro y v hv; cases hv) (htitles := ht.titles) (hzr := by intro rb hb; cases hb)
            (hhost := hosted_drop (ht.hosted h p hp) rn.owner)
            (htakes := takes_call _ q pq (.disclose y) box (ht.takes h q hq) _ (show SignerQ.call pq (Tables.of k r d) (.disclose y) box q = _ from hQ))
            (hlinks := ⟨fun e he => by simp only [Proc.dropOwner, List.mem_filter] at he; exact he.1,
              fun b rd hb => by simp only [Proc.dropOwner] at hb; rw [lookup_drop'] at hb; split_ifs at hb; exact hb⟩)
        | some x =>
          obtain ⟨e3, e4⟩ := Prod.mk.inj hres1
          subst hd'
          have hs2 : res.2.1 = (t.st.put h (p₁.dropOwner rn.owner), t.held, unfeed b') := by
            rw [hres2, e4]; exact congrArg (·, t.held, unfeed b') (put_put' _ _ _ _)
          have hkeep : (Move.ask h (.disclose y) f c : Move G).keep hist res.2.2 = hist ++ res.2.2 := by
            simp [Move.keep, Move.isOra]
          rw [hkeep]
          exact show_live k N fin out last pq r M hR ht (hn rfl) hst hq hp hw hqc hdead hy hlk' hwq' hg e3 hs2
    · have hr : St.host k N (.ask h (.disclose y) f c) t.1 = Prog.ret (.word false, t.1) := by
        simp only [St.host, St.ask, hp]; rw [if_neg hv]; rfl
      rw [fedQ_pure k N fin out last _ _ u t _ hr] at hres
      have hres' := (PMF.mem_support_pure_iff _ _).1 hres
      subst hres'
      have hkeep : (Move.ask h (.disclose y) f c : Move G).keep hist [] = hist := by simp [Move.keep, Move.isOra]
      have hw : ¬ (w.Passes k N h (.disclose y) ∧ c < 2 ^ 64 ∧
          (f.fails = true → ∀ d, Public.disclose y ≠ .start d ∧ Public.disclose y ≠ .join d)) := fun h' => hv ⟨hpass.1 h'.1, h'.2⟩
      have e1 : World.move k N (partyQ pq) (Tables.of k r d) u (.ask h (.disclose y) f c) w = (.word false, w) := by
        simp only [World.move, hq]; rw [if_neg hw]
      rw [e1, hkeep]
      exact ⟨rfl, ht.mono k N fin out last pq (by omega)⟩
end Refine.MoulinMajorityFull
