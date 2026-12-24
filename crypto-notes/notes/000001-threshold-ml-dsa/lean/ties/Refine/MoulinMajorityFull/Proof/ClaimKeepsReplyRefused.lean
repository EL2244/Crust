import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyBranch
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyStale
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyStep
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordTie
import Refine.MoulinMajorityFull.Proof.LocalChain
import Refine.MoulinMajorityFull.Proof.LocalRulesNext
import Refine.MoulinMajorityFull.Proof.PartyTakesAll
open _root_.Rust Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → Approvals.D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)

theorem tied_stale {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → Approvals.D G (Bool × Win)}
    {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {pq : QParts B W} {X : Tables} {n : ℕ} {hist : List Point}
    {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last} {h : Party G} {q : SignerQ B W} {p : Proc G}
    (ht : Tied k N fin out last X pq n hist w t) (hq : w.proc h = some q) (hp : t.st.procs h = some p) (x : Public)
    (z : Shown) (box : Box) (hbox : box.disk = w.disk h)
    (hx : ∀ (L : Ledger G) (e : Logged G), e.call = x → Ledger.step X L e = L.files e)
    (hzs : ∀ y v, z ≠ .started (some y) v) (hzr : ∀ rb, z ≠ .report rb)
    (htk : SignerQ.Takes X { q with party := { q.party with host := q.party.host.enter box }, calls := q.calls + 1 })
    {e : ℕ × RunOf G} (he : e ∈ p.runs) (hw : q.party.waiting e.1 = none) (hnsj : ∀ d, x ≠ .start d ∧ x ≠ .join d) :
    Tied k N fin out last X pq (n + 1) hist
      (w.take h x (.ok (z, { q with party := { q.party with host := q.party.host.enter box }, calls := q.calls + 1 }))).2
      ((t.st.put h ({ p with calls := p.calls + 1 }.dropOwner e.2.owner), t.held, t.2.2) : Beside k N fin out last) := by
  obtain ⟨hpt, hc, hk1, hk2, hf⟩ := (ht.procs h).2 q p hq hp
  obtain ⟨-, hfar, hrdy⟩ := hpt.closed e he hw
  have hled : LedgerTied k X (t.st.put h ({ p with calls := p.calls + 1 }.dropOwner e.2.owner)) t.held t.state
      (w.take h x (.ok (z, { q with party := { q.party with host := q.party.host.enter box }, calls := q.calls + 1 }))).2 := by
    rw [take_keep' pq w h _ _ _ hbox (ht.fit h)]
    have hlg : ({ w with
          proc := update w.proc h (some { q with party := { q.party with host := q.party.host.enter box }, calls := q.calls + 1 })
          calls := update w.calls h (w.calls h + 1)
          log := ⟨h, (w.started h).1, (w.started h).2, x, z, w.disk h⟩ :: w.log } : World (partyQ pq) X).ledger = w.ledger := by
      rw [ledger_cons w _ _ rfl]
      show Ledger.step X w.ledger _ = w.ledger
      rw [hx _ _ rfl]
      exact files_same' w.ledger _ (by rw [ht.ledger.disks])
    have hap := aprr_of ht.ledger (hsp_put (p1 := { p with calls := p.calls + 1 }.dropOwner e.2.owner) hp (fun _ h => h)
      (fun b rd hb => by
        simp only [Proc.dropOwner] at hb
        rw [lookup_drop'] at hb
        split_ifs at hb; exact hb) rfl)
      (congrArg Ledger.approved hlg) (congrArg Ledger.runs hlg) rfl
    apply LedgerTied.congr ht.ledger (hap := hap.1) (hrr := hap.2)
    all_goals first | rfl | (rw [hlg]) | skip
    intro h' hne
    try rw [hlg]
    refine ht.ledger.grants h' ?_
    by_cases e' : h' = h
    · intro h0; rw [e', hq] at h0; cases h0
    · simpa [update_of_ne e'] using hne
  have hrun : ∀ e' ∈ ({ p with calls := p.calls + 1 } : Proc G).runs,
      ((q.party.waiting e'.1).isSome) → e'.1 ≠ e.2.owner ∧ e'.2.owner ≠ e.2.owner := by
    intro e' he' hs'
    obtain ⟨⟨o', f', ch'⟩, hw'⟩ := Option.isSome_iff_exists.1 hs'
    obtain ⟨rr, hrr, r1, r2, -, -⟩ := hpt.runs e'.1 o' f' ch' hw'
    have hre := eq_of_fst_nodup hpt.nodup hrr he' r1
    obtain ⟨n1, n2⟩ := hfar e'.1 o' f' ch' hw'
    exact ⟨n1, by rw [← hre, r2]; exact n2⟩
  exact tied_word (ht := ht) (hh := fun _ h => h) (hq := hq) (hp := hp) (hf := hbox) (hro := rfl)
    (hready := readyTied_dropStale (by exact ht.ready h q p hq hp) e.2.owner hrdy)
    (happ := approvedTied_dropStale (approvedTied_enter (ht.approvals h q p hq hp) box (p.calls + 1)) e.2.owner hrun)
    (hoapp := fun _ _ _ _ _ _ ha => ha) (hcalls := rfl) (hkg := ⟨Nat.le_succ_of_le hk1, Nat.le_succ_of_le hk2⟩)
    (hpt := procTied_dropStale (procTied_enter (s' := t.st.put h ({ p with calls := p.calls + 1 }.dropOwner e.2.owner)) hpt box
      (hbox.trans hf.symm) ⟨rfl, rfl, rfl⟩ (p.calls + 1)) he hw)
    (hoth := fun _ _ _ _ _ _ hpt1 => procTied_congr hpt1 ⟨rfl, rfl, rfl⟩) (hd := ⟨rfl, rfl, rfl, rfl⟩) (hled := hled)
    (hgood := ht.good) (hz := hzs) (htitles := ht.titles) (hzr := hzr) (hhost := hosted_drop (ht.hosted h p hp) e.2.owner)
    (htakes := htk) (hcap := Or.inl hnsj)
    (hlinks := ⟨fun e' he' => by simp only [Proc.dropOwner, List.mem_filter] at he'; exact he'.1, fun b rd hb => by
      simp only [Proc.dropOwner] at hb
      rw [lookup_drop'] at hb
      split_ifs at hb; exact hb⟩)

theorem chain_step1 {D O E β : Type} (X : Tables) (run : D → Line → Aeneas.Std.Result (Aeneas.Std.core.result.Result O E × Line))
    (kind : Aeneas.Std.core.result.Result O E → Halt → Prop) (P : Prg β) (R : Aeneas.Std.core.result.Result O E → Line → β → Prop)
    (hkind : ∀ t e, kind t e → ∃ y, t = .Err y) (hR : ∀ t L b, R t L b → ∃ o, t = .Ok o)
    (c : Chain D) (m : Option Bytes) (k : Got → Prog Query Query.Ans (Except Halt β)) (l₀ : Line)
    (hc : upto X P.run (Line.start c.tape none) = (.waits m k, l₀)) (r : Got) (h : Host)
    (hrun : Meets X id kind (run c.duty (Line.start (c.tape ++ [.got r]) (some h))) P (Line.start (c.tape ++ [.got r]) (some h)) R)
    (hgood : ∀ z ∈ pointsAsked X P.run (Line.start (c.tape ++ [.got r]) (some h)), Risky z → ¬ Bad X z) :
    match resume X k r h l₀.left with
    | (.waits m' _, l) => c.step run h (some r) = .ok (.waiting m', { c with tape := c.tape ++ .got r :: l.made, left := l.left }, l.host.getD h)
    | (.done (.ok b), l) => ∃ o, c.step run h (some r) = .ok (.done o, { c with tape := c.tape ++ .got r :: l.made, left := l.left }, l.host.getD h) ∧ R (.Ok o) l b
    | (.done (.error e), l) => ∃ y, c.step run h (some r) = .ok (.ended y, { c with tape := c.tape ++ .got r :: l.made, left := l.left }, l.host.getD h) ∧ kind (.Err y) e
    | (.stop, _) => True
    | (.spent, _) => True := by
  have hm := hrun
  unfold Meets at hm
  have hm := hm hgood
  rw [show (Line.start (c.tape ++ [.got r]) (some h)) = Line.start (c.tape ++ .got r :: []) (some h) from rfl,
    replay X P.run c.tape [] (some h) m k l₀ hc r, exec_upto] at hm
  have ho := upto_out X (k r) { Line.start [] (some h) with left := l₀.left } rfl
  unfold resume
  rcases hu : upto X (k r) { Line.start [] (some h) with left := l₀.left } with ⟨_ | _ | _ | _, l⟩
  · rename_i x
    rcases x with e | b
    · simp only [hu] at hm ho
      obtain ⟨t, L', hc', rfl, hr⟩ := hm
      obtain ⟨y, rfl⟩ := hkind _ _ hr
      refine ⟨y, ?_, hr⟩
      try simp only [id] at ho
      unfold Chain.step
      simp only [Option.map_some, Option.toList_some]
      erw [hc']
      simp only [Aeneas.Std.bind_tc_ok, id, List.append_assoc, List.singleton_append]
      obtain ⟨_, _, _, out, _, _⟩ := L'
      simp only at ho
      subst ho
      rfl
    · simp only [hu] at hm ho
      obtain ⟨t, L', hc', rfl, hr⟩ := hm
      obtain ⟨o, rfl⟩ := hR _ _ _ hr
      refine ⟨o, ?_, hr⟩
      try simp only [id] at ho
      unfold Chain.step
      simp only [Option.map_some, Option.toList_some]
      erw [hc']
      simp only [Aeneas.Std.bind_tc_ok, id, List.append_assoc, List.singleton_append]
      obtain ⟨_, _, _, out, _, _⟩ := L'
      simp only at ho
      subst ho
      rfl
  · simp only [hu] at hm ho
    obtain ⟨t, L', hc', rfl, _⟩ := hm (by rw [ho]; exact Option.some_ne_none _)
    try simp only [id] at ho
    unfold Chain.step
    simp only [Option.map_some, Option.toList_some]
    erw [hc']
    simp only [Aeneas.Std.bind_tc_ok, id, List.append_assoc, List.singleton_append]
    obtain ⟨_, _, _, out, _, _⟩ := L'
    simp only at ho
    subst ho
    rfl
  · trivial
  · trivial

theorem refused_ledger_step (X : Tables) (L : Ledger G) (e : Logged G) (y : Handle) (cm pr : Bytes) (n : ℕ)
    (he : e.call = .step y cm pr n) : Ledger.step X L e = L.files e := by
  simp only [Ledger.step, he]
theorem refused_noRun {X : Tables} (y : Handle) (cm pr : Bytes) (n : ℕ) (box : Box) (q : SignerQ B W)
    (hc : q.calls < 2 ^ 39) (hn : y.1 = q.number) (hs : q.party.host.sound = true)
    (hw : q.party.waiting y.2 = none) :
    SignerQ.call pq X (.step y cm pr n) box q =
      .ok (.sent none, { q with party := { q.party with host := q.party.host.enter box }, calls := q.calls + 1 }) := by
  unfold SignerQ.call
  rw [if_neg (not_not.2 hc)]
  show SignerQ.step _ _ y cm pr n = _
  unfold SignerQ.step SignerQ.own
  rw [if_pos hn]
  unfold PartyQ.step PartyQ.sound
  have hs1 : (q.party.host.enter box).sound = true := hs
  simp only [hs1, if_true]
  have hw1 : ({ q.party with host := q.party.host.enter box } : PartyQ (DutyQ B W) B ApprovalsQ).waiting y.2 = none := hw
  rw [hw1]
  first | (simp only [Functor.map, Aeneas.Std.bind_ok, pure]; rfl) | (simp only [Functor.map, Aeneas.Std.bind_ok, pure])

theorem refused_call {X : Tables} (y : Handle) (cm pr : Bytes) (n : ℕ) (box : Box) (q : SignerQ B W)
    (hc : q.calls < 2 ^ 39) (hn : y.1 = q.number) (hs : q.party.host.sound = true) {o : ℕ} {ch : Chain (DutyQ B W)}
    (hw : q.party.waiting y.2 = some (o, n, ch)) (hmax : n < Aeneas.Std.Usize.max) {yE : EndQ} {c' : Chain (DutyQ B W)}
    (hstep : ch.step (pq.run X) (q.party.host.enter box) (some (some (cm, pr, n))) =
      .ok (.ended yE, c', q.party.host.enter box))
    (hleft : c'.left = none) (hyE : yE ≠ .source) :
    SignerQ.call pq X (.step y cm pr n) box q =
      .ok (.sent none, { q with party := ({ q.party with host := q.party.host.enter box } : PartyQ (DutyQ B W) B ApprovalsQ).dropSteps o, calls := q.calls + 1 }) := by
  rw [q_step_advance pq X y cm pr n box q hc hn hs hw hmax]
  have hs' : ({ (q.entered box).party with waiting := Function.update (q.entered box).party.waiting y.2 none } :
      PartyQ (DutyQ B W) B ApprovalsQ).host.sound = true := hs
  rw [advance_of_step (pq.run X) _ y.2 o (n + 1) ch (some (some (cm, pr, n))) hs' hstep
    ⟨fun m h => (by cases h), fun w h => (by rw [hleft] at h; cases h)⟩]
  have hl : PartyQ.leftOf c' = none := by unfold PartyQ.leftOf; rw [hleft]
  have hs1 : (q.party.host.enter box).sound = true := hs
  have hdrop : ({ (q.entered box).party with waiting := Function.update (q.entered box).party.waiting y.2 none } :
      PartyQ (DutyQ B W) B ApprovalsQ).dropSteps o =
      ({ q.party with host := q.party.host.enter box } : PartyQ (DutyQ B W) B ApprovalsQ).dropSteps o := by
    simp only [PartyQ.dropSteps]
    congr 1
    funext c''
    by_cases e : c'' = y.2
    · subst e; simp [Function.update_self, SignerQ.entered, hw]
    · simp [Function.update_of_ne e, SignerQ.entered]
  cases yE with
  | source => exact absurd rfl hyE
  | _ =>
    simp only [PartyQ.afterStep, PartyQ.sound, hs1, if_true, PartyQ.settle, PartyQ.dropIfEnded, hl, Functor.map, SignerQ.stepShown, SignerQ.marking,
      Aeneas.Std.bind_ok, Function.comp]
    exact congrArg (fun m => Aeneas.Std.Result.ok (Shown.sent none, ({ q with party := m, calls := q.calls + 1 } : SignerQ B W))) hdrop

theorem reply_refused (hpq : pq.Sound) (hR : Reach k M) (hw64 : System.Platform.numBits = 64) {d : Drawn} {h : Party G} {y : Handle} {cm pr : Bytes} {n : ℕ}
    {f : Fault} {c m0 : ℕ} {w : World (partyQ (G := G) pq) (Tables.of k r d)} {t : Beside k N fin out last}
    {hist : List Point} {u : Fin 3 → Sixty} {q : SignerQ B W} {p : Proc G} {rn : RunOf G}
    (ha : ReplyAt k N fin out last pq r M d h y cm pr n f c m0 w t hist q p rn)
    (hstore : (rn.kind = 1 ∨ rn.kind = 4) ∧ n = storesAt rn.kind ∧
      (f.taken = true ∨ ¬ f.writes = true ∨ (t.st.put h { p with calls := p.calls + 1 }).Has h rn.storedUnder)) :
    ReplyGoal k N fin out last pq r d h y cm pr n f c m0 w hist u q (.sent none) []
      ((t.st.put h { p with calls := p.calls + 1 }).put h ({ p with calls := p.calls + 1 }.dropOwner rn.owner), t.held,
        unfeed (feedBelow t u)) := by
  obtain ⟨ht, hm0, hwq, hp, hpass, hwpass, hqc, hlive, hlk, hfl⟩ := ha
  obtain ⟨hpt, hcalls, hkg1, hkg2, hfiles⟩ := (ht.procs h).2 q p hwq hp
  have hn' : y.1 = q.number := hlive.2.trans hpt.number.symm
  have hs : q.party.host.sound = true := by
    have h1 := hpt.mem.dead
    cases e : q.party.host.sound with
    | true => rfl
    | false => rw [hlive.1, e] at h1; exact absurd h1 (by decide)
  have hmem : (y.2, rn) ∈ p.runs := mem_of_lookup hlk
  have hpp : (t.st.put h { p with calls := p.calls + 1 }).put h ({ p with calls := p.calls + 1 }.dropOwner rn.owner) =
      t.st.put h ({ p with calls := p.calls + 1 }.dropOwner rn.owner) := put_put' _ _ _ _
  rw [hpp]
  unfold ReplyGoal
  simp only [List.append_nil]
  cases hwq' : q.party.waiting y.2 with
  | none =>
    have hcall := refused_noRun (X := Tables.of k r d) pq y cm pr n ⟨u, f, w.disk h, c⟩ q hqc hn' hs hwq'
    rw [hcall]
    exact ⟨(congrArg Prod.fst (take_keep' pq w h _ _ _ rfl (ht.fit h))).trans rfl,
      tied_stale ht hwq hp _ _ _ rfl (fun L e he => refused_ledger_step _ L e y cm pr n he) (by intro y v hv; cases hv)
        (by intro rb hb; cases hb) (takes_call _ q pq _ _ (ht.takes h q hwq) _ hcall) hmem hwq' (fun _ => ⟨nofun, nofun⟩)⟩
  | some x =>
    obtain ⟨o, fl, ch⟩ := x
    obtain ⟨rr, hrr, r1, r2, r3, hct⟩ := hpt.runs y.2 o fl ch hwq'
    have hre : rr = (y.2, rn) := eq_of_fst_nodup hpt.nodup hrr hmem r1
    subst hre
    have hfln : fl = n := r3.symm.trans hfl
    subst hfln
    obtain ⟨γ, P, pp, R, view, dL, tL, hR', hrun, hAt, hjoin, -, hrisky, hns, hsw, hfp, hat, hst, hlisted, hshort⟩ := hct
    obtain ⟨m, l₀, hup⟩ := hAt
    have hl0 : l₀.left = none := by
      have := upto_waits_left (X := Tables.of k r d) P.run (Line.start ch.tape none)
      rw [hup] at this; exact this
    have hstores : StoresIn (Tables.of k r d) rn.storedUnder 0 pp.prog := by
      have hfS : rn.round = storesAt rn.kind := by
        have e1 := reply_wire_k14 hstore.1; have e2 := hstore.2.1; omega
      have := hst hstore.1 (le_of_eq hfS)
      rwa [hfS, Nat.sub_self] at this
    have href : (q.party.host.enter ⟨u, f, w.disk h, c⟩).Refuses rn.storedUnder := by
      unfold Host.Refuses
      rcases hstore.2.2 with htk | hwr | hhas
      · left
        simp [Host.lacks, Host.enter, Box.faults, htk]
      · right
        simpa [Host.enter, Box.faults] using hwr
      · left
        obtain ⟨e, he, eh, ehost⟩ := hhas
        obtain ⟨a, b, ha, hb⟩ := (ht.disks h).ofStored e he ehost
        have : (w.disk h (fix 64 rn.storedUnder)).isSome := by rw [← eh, ← ha, fix_ofFn, hb]; rfl
        simp only [Host.lacks, Host.enter]
        rw [Option.isSome_iff_ne_none] at this
        simp [Option.isNone_iff_eq_none, this]
    obtain ⟨⟨e, made, he, hnext⟩, hpts⟩ := refused_store hstores _ href (cm, pr, fl) none
    have hres := resume_next (Tables.of k r d) pp.prog (some (cm, pr, fl)) (q.party.host.enter ⟨u, f, w.disk h, c⟩) none
    have hl1 : ({ Line.start [] (some (q.party.host.enter ⟨u, f, w.disk h, c⟩)) with left := none } : Line) =
        ⟨[], some (q.party.host.enter ⟨u, f, w.disk h, c⟩), [], none, none, false⟩ := rfl
    rw [hl1, hnext] at hres
    have hgood : ∀ z ∈ pointsAsked (Tables.of k r d) P.run
        (Line.start (ch.tape ++ [.got (some (cm, pr, fl))]) (some (q.party.host.enter ⟨u, f, w.disk h, c⟩))),
        Risky z → ¬ Bad (Tables.of k r d) z := by
      rw [chain_points (Tables.of k r d) P.run ch.tape m pp.prog l₀ hup _ _, hl0, hl1]
      intro z hz hrz
      rcases List.mem_append.1 hz with hz | hz
      · exact hrisky z hz hrz
      · exact absurd (hpts z hz hrz) (List.not_mem_nil)
    have hsp : ShortPast (Line.start (ch.tape ++ [.got (some (cm, pr, fl))]) (some (q.party.host.enter ⟨u, f, w.disk h, c⟩))) := by
      have hmx : 2 ^ 64 - 1 ≤ Aeneas.Std.Usize.max := by
        simp [Aeneas.Std.Usize.max, Aeneas.Std.UScalarTy.numBits, Aeneas.Std.Usize.numBits, hw64]
      intro c' p' n' hin
      simp only [Line.start, List.mem_append, List.mem_singleton] at hin
      rcases hin with hin | hin
      · exact hshort.1 c' p' n' hin
      · obtain ⟨rfl, rfl, rfl⟩ : c' = cm ∧ p' = pr ∧ n' = fl := by
          simp only [Answer.got.injEq, Option.some.injEq, Prod.mk.injEq] at hin; exact hin
        have h1 := hwpass.2.1 c' (by simp [Public.strings])
        have h2 := hwpass.2.1 p' (by simp [Public.strings])
        have h3 := hwpass.2.2.1 n' (by simp [Public.nums])
        refine ⟨by omega, by omega, by omega⟩
    have hcs := chain_step1 (Tables.of k r d) (pq.run (Tables.of k r d)) endKindQ P R endKindQ_err hR' ch m pp.prog l₀ hup
      (some (cm, pr, fl)) (q.party.host.enter ⟨u, f, w.disk h, c⟩) (hrun _ _ hsp) hgood
    rw [hl0, hres] at hcs
    obtain ⟨yE, hstep, hkE⟩ := hcs
    have hyE : yE ≠ .source := by
      rintro rfl
      rcases he with rfl | rfl <;> simp [endKindQ] at hkE
    have hmax : fl < Aeneas.Std.Usize.max := by
      have h3 : 4294967295 ≤ Aeneas.Std.Usize.max := by scalar_tac
      have h4 : fl ≤ 27 := by rw [hstore.2.1]; unfold storesAt; split <;> omega
      omega
    have hcall := refused_call (X := Tables.of k r d) pq y cm pr fl ⟨u, f, w.disk h, c⟩ q hqc hn' hs hwq' hmax hstep rfl hyE
    rw [hcall]
    have hro : rn.owner = o := r2
    subst hro
    refine ⟨(congrArg Prod.fst (take_keep' pq w h _ _ _ rfl (ht.fit h))).trans rfl, ?_⟩
    have hled : LedgerTied k (Tables.of k r d) (t.st.put h ({ p with calls := p.calls + 1 }.dropOwner rn.owner)) t.held t.state
        (w.take h (.step y cm pr fl) (.ok (.sent none, { q with party := ({ q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ } : PartyQ (DutyQ B W) B ApprovalsQ).dropSteps rn.owner, calls := q.calls + 1 }))).2 := by
      rw [take_keep' pq w h _ _ _ rfl (ht.fit h)]
      have hlg : ({ w with
            proc := update w.proc h (some { q with party := ({ q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ } : PartyQ (DutyQ B W) B ApprovalsQ).dropSteps rn.owner, calls := q.calls + 1 })
            calls := update w.calls h (w.calls h + 1)
            log := ⟨h, (w.started h).1, (w.started h).2, .step y cm pr fl, .sent none, w.disk h⟩ :: w.log } :
          World (partyQ pq) (Tables.of k r d)).ledger = w.ledger := by
        rw [ledger_cons w _ _ rfl]
        show Ledger.step (Tables.of k r d) w.ledger _ = w.ledger
        rw [refused_ledger_step _ _ _ y cm pr fl rfl]
        exact files_same' w.ledger _ (by rw [ht.ledger.disks])
      have hap := aprr_of ht.ledger (hsp_put (p1 := { p with calls := p.calls + 1 }.dropOwner rn.owner) hp (fun _ h => h)
        (fun b rd hb => by
          simp only [Proc.dropOwner] at hb
          rw [lookup_drop'] at hb
          split_ifs at hb; exact hb) rfl)
        (congrArg Ledger.approved hlg) (congrArg Ledger.runs hlg) rfl
      apply LedgerTied.congr ht.ledger (hap := hap.1) (hrr := hap.2)
      all_goals first | rfl | (rw [hlg]) | skip
      intro h' hne
      try rw [hlg]
      refine ht.ledger.grants h' ?_
      by_cases e' : h' = h
      · intro h0; rw [e', hwq] at h0; cases h0
      · simpa [update_of_ne e'] using hne
    exact tied_word (ht := ht) (hh := fun _ h => h) (hq := hwq) (hp := hp) (hf := rfl) (hro := rfl)
      (hready := readyTied_drop pq (by exact ht.ready h q p hwq hp) rn.owner)
      (happ := approvedTied_drop (approvedTied_enter (ht.approvals h q p hwq hp) ⟨u, f, w.disk h, c⟩ (p.calls + 1)) hpt.runs
        hpt.nodup rn.owner)
      (hoapp := fun _ _ _ _ _ _ ha => ha) (hcalls := rfl) (hkg := ⟨Nat.le_succ_of_le hkg1, Nat.le_succ_of_le hkg2⟩)
      (hpt := procTied_drop (procTied_enter (s' := t.st.put h ({ p with calls := p.calls + 1 }.dropOwner rn.owner)) hpt
        ⟨u, f, w.disk h, c⟩ hfiles.symm ⟨rfl, rfl, rfl⟩ (p.calls + 1)) rn.owner)
      (hoth := fun _ _ _ _ _ _ hpt1 => procTied_congr hpt1 ⟨rfl, rfl, rfl⟩) (hd := ⟨rfl, rfl, rfl, rfl⟩) (hled := hled)
      (hgood := ht.good) (hz := by intro y v hv; cases hv) (htitles := ht.titles) (hzr := by intro rb hb; cases hb)
      (hhost := hosted_drop (ht.hosted h p hp) rn.owner)
      (htakes := takes_call _ q pq _ _ (ht.takes h q hwq) _ hcall)
      (hbd := Or.inr (PartyQ.bounded_dropSteps (ht.bounded h q hwq) rn.owner))
      (hwait := fun x hx => by
        show (q.party.waiting x).isSome = true
        cases e : q.party.waiting x with
        | some v => rfl
        | none =>
          exfalso
          simp only [PartyQ.dropSteps] at hx
          simp [e] at hx)
      (hlinks := ⟨fun e' he' => by simp only [Proc.dropOwner, List.mem_filter] at he'; exact he'.1, fun b rd hb => by
        simp only [Proc.dropOwner] at hb
        rw [lookup_drop'] at hb
        split_ifs at hb; exact hb⟩)

end Refine.MoulinMajorityFull
