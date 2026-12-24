import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyChainAll
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyClosed
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)

theorem reply_ask_none {k : Kit G} {N : ℕ} {s : St G} {h : Party G} (hs : s.procs h = none) (x : Public) (f : Fault) (c : ℕ) :
    St.ask k N s h x f c = pure (.word false, s) := by simp [St.ask, hs]
theorem reply_unfeed_feedBelow {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
    {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} (t : Beside k N fin out last) (u : Fin 3 → Sixty) :
    ((t.st, t.held, unfeed (feedBelow t u)) : Beside k N fin out last) = t := rfl

theorem ledger_step_step (X : Tables) (L : Ledger G) (e : Logged G) (y : Handle) (cm pr : Bytes) (n : ℕ)
    (he : e.call = .step y cm pr n) : Ledger.step X L e = L.files e := by
  simp only [Ledger.step, he]
theorem tied_quiet {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
    {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {pq : QParts B W} {X : Tables} {n : ℕ} {hist : List Point}
    {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last} {h : Party G} {q : SignerQ B W} {p : Proc G}
    (ht : Tied k N fin out last X pq n hist w t) (hq : w.proc h = some q) (hp : t.st.procs h = some p) (x : Public)
    (z : Shown) (box : Box) (hbox : box.disk = w.disk h)
    (hx : ∀ (L : Ledger G) (e : Logged G), e.call = x → Ledger.step X L e = L.files e)
    (hzs : ∀ y v, z ≠ .started (some y) v) (hzr : ∀ rb, z ≠ .report rb)
    (htk : SignerQ.Takes X { q with party := { q.party with host := q.party.host.enter box }, calls := q.calls + 1 })
    (hns : ∀ d, x ≠ .start d ∧ x ≠ .join d := by exact fun _ => ⟨nofun, nofun⟩) :
    Tied k N fin out last X pq (n + 1) hist
      (w.take h x (.ok (z, { q with party := { q.party with host := q.party.host.enter box }, calls := q.calls + 1 }))).2
      ((t.st.put h { p with calls := p.calls + 1 }, t.held, t.2.2) : Beside k N fin out last) := by
  obtain ⟨hpt, hc, hk1, hk2, hf⟩ := (ht.procs h).2 q p hq hp
  have hled : LedgerTied k X (t.st.put h { p with calls := p.calls + 1 }) t.held t.state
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
    have hap := aprr_of ht.ledger (hsp_put (p1 := { p with calls := p.calls + 1 }) hp (fun _ h => h) (fun _ _ h => h) rfl)
      (congrArg Ledger.approved hlg) (congrArg Ledger.runs hlg) rfl
    apply LedgerTied.congr ht.ledger (hap := hap.1) (hrr := hap.2)
    all_goals first | rfl | (rw [hlg]) | skip
    intro h' hne
    try rw [hlg]
    refine ht.ledger.grants h' ?_
    by_cases e : h' = h
    · intro h0; rw [e, hq] at h0; cases h0
    · simpa [update_of_ne e] using hne
  exact tied_word (ht := ht) (hh := fun _ h => h) (hq := hq) (hp := hp) (hf := hbox) (hro := rfl)
    (hready := by exact ht.ready h q p hq hp)
    (happ := approvedTied_enter (ht.approvals h q p hq hp) box (p.calls + 1))
    (hoapp := fun _ _ _ _ _ _ ha => ha) (hcalls := rfl) (hkg := ⟨Nat.le_succ_of_le hk1, Nat.le_succ_of_le hk2⟩)
    (hpt := procTied_enter (s' := t.st.put h { p with calls := p.calls + 1 }) hpt box (hbox.trans hf.symm) ⟨rfl, rfl, rfl⟩
      (p.calls + 1))
    (hoth := fun _ _ _ _ _ _ hpt1 => procTied_congr hpt1 ⟨rfl, rfl, rfl⟩) (hd := ⟨rfl, rfl, rfl, rfl⟩) (hled := hled)
    (hgood := ht.good) (hz := hzs) (htitles := ht.titles) (hzr := hzr) (hhost := ht.hosted h p hp) (htakes := htk)
    (hcap := Or.inl hns)

theorem lookup_of_mem {κ ν : Type} [DecidableEq κ] {l : List (κ × ν)} (hn : (l.map Prod.fst).Nodup) {e : κ × ν}
    (he : e ∈ l) : l.lookup e.1 = some e.2 := by
  induction l with
  | nil => simp at he
  | cons x l ih =>
    obtain ⟨a, v⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 he with rfl | he'
    · simp [List.lookup]
    · have hne : e.1 ≠ a := by
        intro h0; apply hn.1; rw [← h0]; exact List.mem_map.2 ⟨e, he', rfl⟩
      have hb : (e.1 == a) = false := by simp [hne]
      simp only [List.lookup, hb]; exact ih hn.2 he'

theorem q_step_noRun {X : Tables} (y : Handle) (cm pr : Bytes) (n : ℕ) (box : Box) (q : SignerQ B W)
    (hc : q.calls < 2 ^ 39) (hn : y.1 = q.number) (hs : q.party.host.sound = true)
    (hw : ∀ o fl ch, q.party.waiting y.2 = some (o, fl, ch) → fl ≠ n) :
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
  cases hwq : q.party.waiting y.2 with
  | none =>
    show (fun z => _) <$> (pure (Except.error EndQ.noRun, _) : Aeneas.Std.Result _) = _
    first | (simp only [Functor.map, Aeneas.Std.bind_ok, pure]; rfl) | (simp only [Functor.map, Aeneas.Std.bind_ok, pure])
  | some x =>
    obtain ⟨o, fl, ch⟩ := x
    have hne := hw o fl ch hwq
    simp only [if_pos hne]
    first | (simp only [Functor.map, Aeneas.Std.bind_ok, pure]; rfl) | (simp only [Functor.map, Aeneas.Std.bind_ok, pure])

theorem keeps_reply (hG : G.Ok) (hk : k.Ok) (hw64 : System.Platform.numBits = 64) (hpq : pq.Sound) (hR : Reach k M) (d : Drawn) (h : Party G) (y : Handle) (cm pr : Bytes) (n : ℕ) (f : Fault) (c : ℕ) :
    StepKeepsS k N fin out last pq r M d (.ask h (.step y cm pr n) f c) := by
  intro m0 w t hist u ht hside hnames hn res hres hst
  obtain ⟨s', d', b', hpath, hres2⟩ := fed_path k N fin out last (Tables.of k r d) _ u t res hres
  rw [hres2]
  cases hwq : w.proc h with
  | none =>
    have hsp : t.st.procs h = none := (ht.procs h).1.1 hwq
    have e0 : St.host k N (.ask h (.step y cm pr n) f c) t.st = pure (.word false, t.st) := reply_ask_none hsp _ _ _
    rw [e0] at hpath
    obtain ⟨e1, e2⟩ := hpath
    obtain ⟨e3, e4⟩ := Prod.mk.inj e1
    obtain ⟨e5, e6⟩ := Prod.mk.inj e2
    obtain ⟨e7, e8⟩ := Prod.mk.inj e6
    rw [e3, e4, e5, e7, e8]
    simp only [World.move, hwq, Move.keep, Move.isOra, List.append_nil, if_false, Bool.false_eq_true]
    exact ⟨trivial, (reply_unfeed_feedBelow t u).symm ▸ ht.mono k N fin out last pq (by omega)⟩
  | some q =>
    obtain ⟨p, hp⟩ : ∃ p, t.st.procs h = some p := by
      cases hsp : t.st.procs h with
      | none => exact absurd ((ht.procs h).1.2 hsp) (by simp [hwq])
      | some p => exact ⟨p, rfl⟩
    obtain ⟨hpt, hcalls, hkg1, hkg2, hfiles⟩ := (ht.procs h).2 q p hwq hp
    have hpost := relay_step_post k N last (Tables.of k r d) t.st t.held (feedBelow t u) [] h y cm pr n f c _ _ hpath
    simp only [StepPost, hp] at hpost
    have hmove : World.move k N (partyQ pq) (Tables.of k r d) u (.ask h (.step y cm pr n) f c) w =
        if w.Passes k N h (.step y cm pr n) ∧ c + 4 < 2 ^ 64 ∧
            (f.fails = true → ∀ d', Public.step y cm pr n ≠ .start d' ∧ Public.step y cm pr n ≠ .join d') then
          w.take h (.step y cm pr n) (SignerQ.call pq (Tables.of k r d) (.step y cm pr n) ⟨u, f, w.disk h, c⟩ q)
        else (.word false, w) := by
      simp only [World.move, hwq]; rfl
    rw [hmove]
    have hPass : w.Passes k N h (.step y cm pr n) ↔ t.st.Passes k N h p (.step y cm pr n) := by
      simp [World.Passes, St.Passes, World.Admits, St.Admits, World.Caps, St.Caps, hcalls]
    by_cases hpass : t.st.Passes k N h p (.step y cm pr n) ∧ c + 4 < 2 ^ 64
    · have hqc : q.calls < 2 ^ 39 := by rw [hpt.qcalls, ← hcalls]; exact (hPass.2 hpass.1).calls39
      rw [if_pos ⟨hPass.2 hpass.1, hpass.2, fun _ _ => ⟨nofun, nofun⟩⟩]
      rw [if_pos hpass] at hpost
      by_cases hlive : p.dead = false ∧ y.1 = p.number
      · rw [if_neg (by rintro (u1 | u1) <;> simp_all)] at hpost
        have hn' : y.1 = q.number := hlive.2.trans hpt.number.symm
        have hs : q.party.host.sound = true := by
          have h1 := hpt.mem.dead
          cases e : q.party.host.sound with
          | true => rfl
          | false => rw [hlive.1, e] at h1; exact absurd h1 (by decide)
        cases hlk : p.runs.lookup y.2 with
        | none =>
          rw [hlk] at hpost
          obtain ⟨e1, e2⟩ := hpost
          obtain ⟨e3, e4⟩ := Prod.mk.inj e1
          obtain ⟨e5, e6⟩ := Prod.mk.inj e2
          obtain ⟨e7, e8⟩ := Prod.mk.inj e6
          rw [e3, e4, e5, e7, e8]
          have hw : ∀ o fl ch, q.party.waiting y.2 = some (o, fl, ch) → fl ≠ n := by
            intro o fl ch hwc; exfalso
            obtain ⟨rr, hrr, r1, -, -, -⟩ := hpt.runs y.2 o fl ch hwc
            have := lookup_of_mem hpt.nodup hrr
            rw [r1, hlk] at this; cases this
          have hcall := q_step_noRun (X := Tables.of k r d) pq y cm pr n ⟨u, f, w.disk h, c⟩ q hqc hn' hs hw
          rw [hcall]
          simp only [Move.keep, Move.isOra, List.append_nil, if_false, Bool.false_eq_true]
          exact ⟨take_keep_fst _ _ _ _ _ rfl (ht.fit h),
            tied_quiet ht hwq hp _ _ _ rfl (fun L e he => ledger_step_step _ L e y cm pr n he)
              (by intro y v hv; cases hv) (by intro rb hb; cases hb) (takes_call _ q pq _ _ (ht.takes h q hwq) _ hcall)⟩
        | some rn =>
          rw [hlk] at hpost
          dsimp only at hpost
          by_cases hfl : rn.wire ≠ n
          · rw [if_pos hfl] at hpost
            obtain ⟨e1, e2⟩ := hpost
            obtain ⟨e3, e4⟩ := Prod.mk.inj e1
            obtain ⟨e5, e6⟩ := Prod.mk.inj e2
            obtain ⟨e7, e8⟩ := Prod.mk.inj e6
            rw [e3, e4, e5, e7, e8]
            have hw : ∀ o fl ch, q.party.waiting y.2 = some (o, fl, ch) → fl ≠ n := by
              intro o fl ch hwc
              obtain ⟨rr, hrr, r1, -, r3, -⟩ := hpt.runs y.2 o fl ch hwc
              have := lookup_of_mem hpt.nodup hrr
              rw [r1, hlk] at this
              obtain rfl := Option.some_inj.1 this
              rw [← r3]; exact hfl
            have hcall := q_step_noRun (X := Tables.of k r d) pq y cm pr n ⟨u, f, w.disk h, c⟩ q hqc hn' hs hw
            rw [hcall]
            simp only [Move.keep, Move.isOra, List.append_nil, if_false, Bool.false_eq_true]
            exact ⟨take_keep_fst _ _ _ _ _ rfl (ht.fit h),
              tied_quiet ht hwq hp _ _ _ rfl (fun L e he => ledger_step_step _ L e y cm pr n he)
                (by intro y v hv; cases hv) (by intro rb hb; cases hb) (takes_call _ q pq _ _ (ht.takes h q hwq) _ hcall)⟩
          · rw [if_neg hfl] at hpost
            have hfl' : rn.wire = n := not_not.1 hfl
            by_cases hstore : (rn.kind = 1 ∨ rn.kind = 4) ∧ n = storesAt rn.kind ∧
                (f.taken = true ∨ ¬ f.writes = true ∨
                  (t.st.put h { p with calls := p.calls + 1 }).Has h rn.storedUnder)
            · rw [if_pos hstore] at hpost
              have ha : ReplyAt k N fin out last pq r M d h y cm pr n f c m0 w t hist q p rn :=
                ⟨ht, hn rfl, hwq, hp, hpass, hPass.2 hpass.1, hqc, hlive, hlk, hfl', hside, hnames⟩
              obtain ⟨e1, e2⟩ := hpost
              obtain ⟨e3, e4⟩ := Prod.mk.inj e1
              obtain ⟨e5, e6⟩ := Prod.mk.inj e2
              obtain ⟨e7, e8⟩ := Prod.mk.inj e6
              rw [e3, e4, e5, e7, e8]
              have hg := reply_refused k N fin out last pq r M hpq hR hw64 (u := u) ha hstore
              unfold ReplyGoal at hg
              simp only [Move.keep, Move.isOra, if_false, Bool.false_eq_true, List.append_nil] at hg ⊢
              exact hg
            · rw [if_neg hstore] at hpost
              obtain ⟨r1, b1, l1, y', d2, b2, l2, q', hhedge, hresp, hres', hz', hkey⟩ := hpost
              have ha : ReplyAt k N fin out last pq r M d h y cm pr n f c m0 w t hist q p rn :=
                ⟨ht, hn rfl, hwq, hp, hpass, hPass.2 hpass.1, hqc, hlive, hlk, hfl', hside, hnames⟩
              obtain ⟨rfl, e6⟩ := Prod.mk.inj hz'
              obtain ⟨rfl, e8⟩ := Prod.mk.inj e6
              rw [e8]
              have hfw : Forwarded N fin out k last (Tables.of k r d) t u h y cm pr n f c p rn res.1 s' d' b' (l2 ++ q') :=
                ⟨⟨r1, b1, l1, hhedge, y', l2, q', hresp, hres', rfl⟩, fun hc => List.mem_append_right _ (hkey hc)⟩
              have hkeep : (Move.ask h (.step y cm pr n) f c : Move G).keep hist (l2 ++ q') = hist ++ (l2 ++ q') := by
                simp [Move.keep, Move.isOra]
              rw [hkeep]
              cases hwq' : q.party.waiting y.2 with
              | none =>
                have hg := reply_closed k N fin out last pq r M hpq hR ha hfw
                  (fun z hz hb => hst ⟨rfl, Or.inr (Or.inl ⟨z, by rw [e8]; exact hz, hb⟩)⟩) hwq'
                unfold ReplyGoal at hg
                exact hg
              | some x =>
                obtain ⟨o, fl, ch⟩ := x
                have hrn : fl = n := by
                  obtain ⟨rr, hrr, r1', -, r3, -⟩ := hpt.runs y.2 o fl ch hwq'
                  have := lookup_of_mem hpt.nodup hrr
                  rw [r1', hlk] at this
                  obtain rfl := Option.some_inj.1 this
                  rw [← r3]; exact hfl'
                rw [hrn] at hwq'
                have hg := reply_chain k N fin out last pq r M hG hk hw64 hpq hR ha hstore hfw (by rw [← e8]; exact hst) hwq'
                  hside.owners.apart
                unfold ReplyGoal at hg
                exact hg
      · rw [if_pos (by by_contra hc; push Not at hc; exact hlive ⟨by simpa using hc.1, hc.2⟩)] at hpost
        obtain ⟨e1, e2⟩ := hpost
        obtain ⟨e3, e4⟩ := Prod.mk.inj e1
        obtain ⟨e5, e6⟩ := Prod.mk.inj e2
        obtain ⟨e7, e8⟩ := Prod.mk.inj e6
        rw [e3, e4, e5, e7, e8]
        have hQ : SignerQ.call pq (Tables.of k r d) (.step y cm pr n) ⟨u, f, w.disk h, c⟩ q =
            .ok (.sent none, { q with party := { q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ }, calls := q.calls + 1 }) := by
          unfold SignerQ.call
          rw [if_neg (not_not.2 hqc)]
          show SignerQ.step _ _ y cm pr n = _
          unfold SignerQ.step SignerQ.own
          by_cases hn : y.1 = q.number
          · have hdead : p.dead = true := by
              by_contra hd; exact hlive ⟨by simpa using hd, hn.trans hpt.number⟩
            have hs : q.party.host.sound = false := by
              have h1 := hpt.mem.dead
              cases e : q.party.host.sound with
              | false => rfl
              | true => rw [hdead, e] at h1; exact absurd h1 (by decide)
            obtain ⟨hw0, hr0⟩ := hpt.cleared hs
            rw [if_pos hn]
            have hw1 : q.party.waiting = fun _ => none := funext hw0
            have hr1 : q.party.ready = fun _ => none := funext hr0
            unfold PartyQ.step PartyQ.sound
            have hs1 : (q.party.host.enter ⟨u, f, w.disk h, c⟩).sound = false := hs
            simp only [hs1, Bool.false_eq_true, if_false]
            rw [hw1, hr1]
            first | (simp only [Functor.map]; rfl) | (simp only [Functor.map, Aeneas.Std.bind_ok, pure]; rfl) | (simp only [Functor.map, Aeneas.Std.bind_ok, pure])
          · rw [if_neg hn]; rfl
        rw [hQ]
        simp only [Move.keep, Move.isOra, List.append_nil, if_false, Bool.false_eq_true]
        exact ⟨take_keep_fst _ _ _ _ _ rfl (ht.fit h),
          tied_quiet ht hwq hp _ _ _ rfl (fun L e he => ledger_step_step _ L e y cm pr n he)
            (by intro y v hv; cases hv) (by intro rb hb; cases hb) (takes_call _ q pq _ _ (ht.takes h q hwq) _ hQ)⟩
    · rw [if_neg (by rintro ⟨u1, u2, -⟩; exact hpass ⟨hPass.1 u1, u2⟩)]
      rw [if_neg hpass] at hpost
      obtain ⟨e1, e2⟩ := hpost
      obtain ⟨e3, e4⟩ := Prod.mk.inj e1
      obtain ⟨e5, e6⟩ := Prod.mk.inj e2
      obtain ⟨e7, e8⟩ := Prod.mk.inj e6
      rw [e3, e4, e5, e7, e8]
      simp only [Move.keep, Move.isOra, List.append_nil, if_false, Bool.false_eq_true]
      exact ⟨trivial, (reply_unfeed_feedBelow t u).symm ▸ ht.mono k N fin out last pq (by omega)⟩
end Refine.MoulinMajorityFull
