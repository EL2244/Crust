import Refine.MoulinMajorityFull.Proof.ClaimKeepsDrop
import Refine.MoulinMajorityFull.Proof.ClaimKeepsPure
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordTie
import Refine.MoulinMajorityFull.Proof.PartyTakesAll
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → Approvals.D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)
theorem Tied.mono {X : Tables} {n n' : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) (e : n ≤ n') :
    Tied k N fin out last X pq n' hist w t :=
  { ht with
    procs := fun h => ⟨(ht.procs h).1, fun q p hq hp => let x := (ht.procs h).2 q p hq hp
      ⟨x.1, x.2.1, x.2.2.1.trans e, x.2.2.2.1.trans e, x.2.2.2.2⟩⟩
    count := ⟨ht.count.1.trans (by omega), ht.count.2.1.trans (by omega), ht.count.2.2.trans (by omega)⟩ }

def stopAns (s : St G) (h : Party G) (y : Handle) (f : Fault) (c : ℕ) : Shown × St G :=
  match s.procs h with
  | none => (.word false, s)
  | some p => if s.Passes k N h p (.abort y) ∧ c < 2 ^ 64 ∧ (f.fails = true → ∀ d, Public.abort y ≠ .start d ∧ Public.abort y ≠ .join d)
      then (s.put h { p with calls := p.calls + 1 }).finish h { p with calls := p.calls + 1 } y else (.word false, s)
theorem relay_stop (s : St G) (h : Party G) (y : Handle) (f : Fault) (c : ℕ) :
    St.host k N (.ask h (.abort y) f c) s = Prog.ret (stopAns k N s h y f c) := by
  unfold stopAns
  cases hp : s.procs h with
  | none => simp only [St.host, St.ask, hp]; rfl
  | some p => simp only [St.host, St.ask, hp]; split_ifs <;> rfl

theorem lookup_isSome_of_mem {κ ν : Type} [DecidableEq κ] {l : List (κ × ν)} {a : κ × ν} (h : a ∈ l) :
    (l.lookup a.1).isSome := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    simp only [List.lookup]
    cases hx : (a.1 == x.1)
    · rcases List.mem_cons.1 h with e | h'
      · subst e; simp at hx
      · simpa [hx] using ih h'
    · simp [hx]

theorem sound_cleared {D B' J : Type} (m : PartyQ D B' J) (hs : m.host.sound = false) (hw : ∀ c, m.waiting c = none)
    (hr : ∀ b, m.ready b = none) : m.sound = (.error .source, m) := by
  unfold PartyQ.sound
  rw [if_neg (by simp [hs])]
  have e1 : (fun _ => none : ℕ → Option (ℕ × ℕ × Chain D)) = m.waiting := funext fun c => (hw c).symm
  have e2 : (fun _ => none : ℕ → Option B') = m.ready := funext fun b => (hr b).symm
  rw [e1, e2]
theorem sound_ok {D B' J : Type} (m : PartyQ D B' J) (hs : m.host.sound = true) : m.sound = (.ok (), m) := by
  unfold PartyQ.sound; rw [if_pos hs]

theorem keeps_stop (hR : Reach k M) (d : Drawn) (h : Party G) (y : Handle) (f : Fault) (c : ℕ) :
    StepKeeps k N fin out last pq r M d (.ask h (.abort y) f c) := by
  intro n w t hist u ht hn res hres hst
  rw [fedQ_pure k N fin out last _ _ u t _ (relay_stop k N t.1 h y f c)] at hres
  have hres' := (PMF.mem_support_pure_iff _ _).1 hres
  subst hres'
  have hkeep : (Move.ask h (.abort y) f c : Move G).keep hist [] = hist := by simp [Move.keep, Move.isOra]
  simp only [hkeep]
  obtain ⟨hnone, htie⟩ := ht.procs h
  cases hq : w.proc h with
  | none =>
    have hp : t.1.procs h = none := hnone.1 hq
    have e1 : World.move k N (partyQ pq) (Tables.of k r d) u (.ask h (.abort y) f c) w = (.word false, w) := by
      simp only [World.move, hq]
    have e2 : stopAns k N t.1 h y f c = (.word false, t.1) := by unfold stopAns; rw [hp]; rfl
    rw [e1, e2]
    exact ⟨rfl, ht.mono k N fin out last pq (by omega)⟩
  | some q =>
    obtain ⟨p, hp⟩ : ∃ p, t.1.procs h = some p := Option.ne_none_iff_exists'.1 (fun e => by simp [hnone.2 e] at hq)
    obtain ⟨hpt, hc, hk1, hk2, hfl⟩ := htie q p hq hp
    have hpass : w.Passes k N h (.abort y) ↔ t.1.Passes k N h p (.abort y) := by
      simp [World.Passes, St.Passes, World.Admits, St.Admits, World.Caps, St.Caps, hc]
    by_cases hv : t.1.Passes k N h p (.abort y) ∧ c < 2 ^ 64 ∧
        (f.fails = true → ∀ d, Public.abort y ≠ .start d ∧ Public.abort y ≠ .join d)
    · have hw : w.Passes k N h (.abort y) ∧ c < 2 ^ 64 ∧
          (f.fails = true → ∀ d, Public.abort y ≠ .start d ∧ Public.abort y ≠ .join d) := ⟨hpass.2 hv.1, hv.2⟩
      let box : Box := ⟨u, f, w.disk h, c⟩
      let s₁ : SignerQ B W := { q with party := { q.party with host := q.party.host.enter box }, calls := q.calls + 1 }
      have hqc : q.calls < 2 ^ 39 := by rw [hpt.qcalls, ← hc]; exact hw.1.calls39
      let p₁ : Proc G := { p with calls := p.calls + 1 }
      have hcall : (partyQ pq).call (Tables.of k r d) (.abort y) box q = .ok (s₁.endRun y) := by
        show SignerQ.call pq (Tables.of k r d) (.abort y) box q = _
        unfold SignerQ.call; rw [if_neg (not_not.2 hqc)]; rfl
      have e1 : World.move k N (partyQ pq) (Tables.of k r d) u (.ask h (.abort y) f c) w =
          w.take h (.abort y) (.ok (s₁.endRun y)) := by
        simp only [World.move, hq]; rw [if_pos hw]; exact congrArg _ hcall
      have e2 : stopAns k N t.1 h y f c = (t.1.put h p₁).finish h p₁ y := by
        unfold stopAns; rw [hp]; simp only; rw [if_pos hv]
      rw [e1, e2]
      have hnum : s₁.number = p₁.number := hpt.number
      by_cases hy : y.1 = p.number
      · have eq1 : s₁.endRun y = (.sent none, { s₁ with party := s₁.party.dropSteps y.2 }) := by
          unfold SignerQ.endRun SignerQ.own; rw [hnum, if_pos (show y.1 = p₁.number from hy)]
        have eq2 : (t.1.put h p₁).finish h p₁ y = (.sent none, t.1.put h (p₁.dropOwner y.2)) := by
          unfold St.finish; rw [if_pos (show y.1 = p₁.number from hy)]; simp only [St.put, Function.update_idem]
        rw [eq1, eq2]
        refine ⟨(congrArg Prod.fst (take_keep' pq w h (.abort y) (.sent none) { s₁ with party := s₁.party.dropSteps y.2 } rfl (ht.fit h))).trans rfl, ?_⟩
        have hled : LedgerTied k (Tables.of k r d) (t.st.put h (p₁.dropOwner y.2)) t.held t.state
            (w.take h (.abort y) (.ok (.sent none, { s₁ with party := s₁.party.dropSteps y.2 }))).2 := by
          rw [take_keep' pq w h _ _ _ rfl (ht.fit h)]
          have hlg : ({ w with
                proc := update w.proc h (some ({ s₁ with party := s₁.party.dropSteps y.2 }))
                calls := update w.calls h (w.calls h + 1)
                log := ⟨h, (w.started h).1, (w.started h).2, .abort y, .sent none, w.disk h⟩ :: w.log } :
              World (partyQ pq) (Tables.of k r d)).ledger = w.ledger := by
            rw [ledger_cons w _ _ rfl]
            show Ledger.step (Tables.of k r d) w.ledger _ = w.ledger
            simp only [Ledger.step]
            exact files_same' w.ledger _ (by rw [ht.ledger.disks])
          have hap := aprr_of ht.ledger (hsp_put (p1 := p₁.dropOwner y.2) hp (fun _ h => h) (fun b rd hb => by rw [show (p₁.dropOwner y.2).ready = drop' p₁.ready y.2 from rfl, lookup_drop'] at hb; split_ifs at hb; exact hb) rfl) (congrArg Ledger.approved hlg) (congrArg Ledger.runs hlg) rfl
          apply LedgerTied.congr ht.ledger (hap := hap.1) (hrr := hap.2)
          all_goals first | rfl | (rw [hlg]) | skip
          intro h' hne
          try rw [hlg]
          refine ht.ledger.grants h' ?_
          by_cases e : h' = h
          · subst e; rw [hq]; simp
          · simpa [update_of_ne e] using hne
        exact tied_word (ht := ht) (hh := fun _ h => h) (hq := hq) (hp := hp) (hf := rfl) (hro := rfl)
          (hready := readyTied_drop pq (by exact ht.ready h q p hq hp) y.2)
          (happ := approvedTied_drop (approvedTied_enter (ht.approvals h q p hq hp) box (p.calls + 1)) hpt.runs hpt.nodup y.2)
          (hoapp := fun _ _ _ _ _ _ ha => ha) (hcalls := rfl) (hkg := ⟨Nat.le_succ_of_le hk1, Nat.le_succ_of_le hk2⟩)
          (hpt := procTied_drop (procTied_enter (s' := t.st.put h (p₁.dropOwner y.2)) hpt box hfl.symm ⟨rfl, rfl, rfl⟩ (p.calls + 1)) y.2)
          (hoth := fun _ _ _ _ _ _ hpt1 => procTied_congr hpt1 ⟨rfl, rfl, rfl⟩) (hd := ⟨rfl, rfl, rfl, rfl⟩) (hled := hled)
          (hgood := ht.good) (hz := by intro y v hv; cases hv) (htitles := ht.titles) (hzr := by intro rb hb; cases hb)
          (hbd := Or.inr (PartyQ.bounded_dropSteps (ht.bounded h q hq) y.2))
          (hwait := fun x hx => by
            show (q.party.waiting x).isSome = true
            cases e : q.party.waiting x with
            | some v => rfl
            | none =>
              exfalso
              have e' : s₁.party.waiting x = none := e
              simp only [PartyQ.dropSteps, e'] at hx
              cases hx)
          (hhost := hosted_drop (ht.hosted h p hp) y.2) (htakes := by have := takes_call _ q pq (.abort y) box (ht.takes h q hq) _ (show SignerQ.call pq (Tables.of k r d) (.abort y) box q = _ from hcall); rwa [eq1] at this)
          (hlinks := ⟨fun e he => by simp only [Proc.dropOwner, List.mem_filter] at he; exact he.1,
            fun b rd hb => by rw [show (p₁.dropOwner y.2).ready = drop' p₁.ready y.2 from rfl, lookup_drop'] at hb; split_ifs at hb; exact hb⟩)
      · have eq1 : s₁.endRun y = (.sent none, s₁) := by
          unfold SignerQ.endRun SignerQ.own; rw [hnum, if_neg (show ¬ y.1 = p₁.number from hy)]
        have eq2 : (t.1.put h p₁).finish h p₁ y = (.sent none, t.1.put h p₁) := by
          unfold St.finish; rw [if_neg (show ¬ y.1 = p₁.number from hy)]
        rw [eq1, eq2]
        refine ⟨(congrArg Prod.fst (take_keep' pq w h (.abort y) (.sent none) s₁ rfl (ht.fit h))).trans rfl, ?_⟩
        have hled : LedgerTied k (Tables.of k r d) (t.st.put h (p₁)) t.held t.state
            (w.take h (.abort y) (.ok (.sent none, s₁))).2 := by
          rw [take_keep' pq w h _ _ _ rfl (ht.fit h)]
          have hlg : ({ w with
                proc := update w.proc h (some s₁)
                calls := update w.calls h (w.calls h + 1)
                log := ⟨h, (w.started h).1, (w.started h).2, .abort y, .sent none, w.disk h⟩ :: w.log } :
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
          (hhost := ht.hosted h p hp) (htakes := by have := takes_call _ q pq (.abort y) box (ht.takes h q hq) _ (show SignerQ.call pq (Tables.of k r d) (.abort y) box q = _ from hcall); rwa [eq1] at this)
    · have e1 : World.move k N (partyQ pq) (Tables.of k r d) u (.ask h (.abort y) f c) w = (.word false, w) := by
        simp only [World.move, hq]; rw [if_neg (fun h' => hv ⟨hpass.1 h'.1, h'.2⟩)]
      have e2 : stopAns k N t.1 h y f c = (.word false, t.1) := by unfold stopAns; rw [hp]; simp only; rw [if_neg hv]; rfl
      rw [e1, e2]
      exact ⟨rfl, ht.mono k N fin out last pq (by omega)⟩
end Refine.MoulinMajorityFull
