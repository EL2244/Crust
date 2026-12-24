import Refine.MoulinMajorityFull.Proof.ClaimKeepsDrop
import Refine.MoulinMajorityFull.Proof.ClaimKeepsPure
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartCount
import Refine.MoulinMajorityFull.Proof.PartyTakesAll
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest)

theorem tied_le {X : Tables} {n n' : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) (e : n ≤ n') :
    Tied k N fin out last X pq n' hist w t :=
  { ht with
    procs := fun h => ⟨(ht.procs h).1, fun q p hq hp => let x := (ht.procs h).2 q p hq hp
      ⟨x.1, x.2.1, x.2.2.1.trans e, x.2.2.2.1.trans e, x.2.2.2.2⟩⟩
    count := ⟨ht.count.1.trans (by omega), ht.count.2.1.trans (by omega), ht.count.2.2.trans (by omega)⟩ }

def startCall (new : Bool) (d : Bytes) : Public := if new then .join d else .start d

def StartGoal (d : Drawn) (x : Move G) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (u : Fin 3 → Sixty) (res : x.Reply × Beside k N fin out last × List Point) : Prop :=
  (World.move k N (partyQ pq) (Tables.of k r d) u x w).1 = res.1 ∧
    Tied k N fin out last (Tables.of k r d) pq (n + (!x.isOra).toNat) (x.keep hist res.2.2)
      (World.move k N (partyQ pq) (Tables.of k r d) u x w).2 res.2.1

theorem start_none (d : Drawn) (h : Party G) (new : Bool) (dd : Bytes) (f : Fault) (c : ℕ) (n : ℕ) (hist : List Point)
    (w : World (partyQ (G := G) pq) (Tables.of k r d)) (t : Beside k N fin out last) (u : Fin 3 → Sixty)
    (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (hq : w.proc h = none)
    (res) (hres : res ∈ ((fedQ k N fin out last).step (Tables.of k r d) (.ask h (startCall new dd) f c) u t).support) :
    StartGoal k N fin out last pq r d (.ask h (startCall new dd) f c) n hist w u res := by
  have hsp : t.1.procs h = none := (ht.procs h).1.1 hq
  have hh : St.host k N (.ask h (startCall new dd) f c) t.1 = Prog.ret (.word false, t.1) := by
    simp only [St.host, St.ask, hsp]; rfl
  rw [fedQ_pure k N fin out last _ _ u t _ hh] at hres
  have e := (PMF.mem_support_pure_iff _ _).1 hres
  subst e
  refine ⟨by simp only [World.move, hq], ?_⟩
  simp only [World.move, hq, Move.keep, Move.isOra, Bool.false_eq_true, if_false, List.append_nil, Bool.not_false,
    Bool.toNat_true]
  exact tied_le k N fin out last pq ht (by omega)

theorem passes_start {d : Drawn} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) (Tables.of k r d)}
    {t : Beside k N fin out last} (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) {h : Party G} {q : SignerQ B W}
    {p : Proc G} (hq : w.proc h = some q) (hp : t.st.procs h = some p) (new : Bool) (dd : Bytes) :
    w.Passes k N h (startCall new dd) ↔ t.st.Passes k N h p (startCall new dd) := by
  have hcalls : w.calls h = p.calls := ((ht.procs h).2 q p hq hp).2.1
  have hholds : ∀ y, w.Holds y ↔ t.st.Holds y := by
    intro y
    obtain ⟨hw, hh, -⟩ := ht.committees
    constructor
    · rintro ⟨x, hx, e⟩
      rw [← hw] at hx
      obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
      exact ⟨x', hx', by rw [hh x' hx']; exact e⟩
    · rintro ⟨x, hx, e⟩
      exact ⟨(x.1, x.2.1), by rw [← hw]; exact List.mem_map.2 ⟨x, hx, rfl⟩, by rw [← hh x hx]; exact e⟩
  have hstored : ∀ nm old key, w.Stored k nm old key ↔ t.st.Stored k nm old key := by
    intro nm old key
    constructor
    · rintro ⟨h', a, b, r', hh', hb, hr, hold, hkey⟩
      obtain ⟨e, he, e1, -, e3, r'', hr'', hro, hrho, hT, -⟩ := (ht.disks h').toStored a b hb
      obtain ⟨f1, c1, n1, b1⟩ := savedIn_eq_some.1 hr
      obtain ⟨f2, c2, n2, b2⟩ := savedIn_eq_some.1 hr''
      have er : r' = r'' := Saved.bytes_inj f1 f2 c1 c2 (b1.trans b2.symm)
      subst er
      refine ⟨e, he, n2.symm.trans n1, ?_, ?_, by rw [e1]; exact hh'⟩
      · rw [← hro]; exact hold
      · rw [ht.stored.keys e he, ← hrho, ← hT]; exact hkey
    · rintro ⟨e, he, en, eh, ek, ehost⟩
      obtain ⟨a, b, ea, hb⟩ := (ht.disks e.host).ofStored e he rfl
      obtain ⟨e', he', e1, -, e3, r', hr', hro, hrho, hT, -⟩ := (ht.disks e.host).toStored a b hb
      have ee : e' = e := ht.stored.once e' he' e he e1 (e3.trans ea)
      subst ee
      refine ⟨e'.host, a, b, r', ehost, hb, by rw [← en]; exact hr', by rw [hro, eh], ?_⟩
      rw [hrho, hT, ← ht.stored.keys e' he', ek]
  have hcaps := caps_tie ht h (startCall new dd)
  cases new <;>
  simp only [startCall, Bool.false_eq_true, if_false, if_true, World.Passes, St.Passes, World.Admits, St.Admits, hcalls,
    hholds, hstored] at hcaps ⊢ <;> simp only [hcaps]

theorem start_refused (d : Drawn) (h : Party G) (new : Bool) (dd : Bytes) (f : Fault) (c : ℕ) (n : ℕ) (hist : List Point)
    (w : World (partyQ (G := G) pq) (Tables.of k r d)) (t : Beside k N fin out last) (u : Fin 3 → Sixty)
    (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q)
    (hp : t.st.procs h = some p)
    (hno : ¬ (t.st.Passes k N h p (startCall new dd) ∧ (startCall new dd).lastCount c < 2 ^ 64 ∧
      (f.fails = true → ∀ e, startCall new dd ≠ .start e ∧ startCall new dd ≠ .join e)))
    (res) (hres : res ∈ ((fedQ k N fin out last).step (Tables.of k r d) (.ask h (startCall new dd) f c) u t).support) :
    StartGoal k N fin out last pq r d (.ask h (startCall new dd) f c) n hist w u res := by
  have hh : St.host k N (.ask h (startCall new dd) f c) t.1 = Prog.ret (.word false, t.1) := by
    have hno' : ¬ (t.1.Passes k N h p (startCall new dd) ∧ (startCall new dd).lastCount c < 2 ^ 64 ∧
        (f.fails = true → ∀ e, startCall new dd ≠ .start e ∧ startCall new dd ≠ .join e)) := hno
    simp only [St.host, St.ask, show t.1.procs h = some p from hp]; rw [if_neg hno']; rfl
  rw [fedQ_pure k N fin out last _ _ u t _ hh] at hres
  have e := (PMF.mem_support_pure_iff _ _).1 hres
  subst e
  have hw : ¬ (w.Passes k N h (startCall new dd) ∧ (startCall new dd).lastCount c < 2 ^ 64 ∧
      (f.fails = true → ∀ e, startCall new dd ≠ .start e ∧ startCall new dd ≠ .join e)) := fun hw =>
    hno ⟨(passes_start k N fin out last pq r ht hq hp new dd).1 hw.1, hw.2⟩
  have hm : World.move k N (partyQ pq) (Tables.of k r d) u (.ask h (startCall new dd) f c) w = (.word false, w) := by
    simp only [World.move, hq]; rw [if_neg hw]
  unfold StartGoal
  rw [hm]
  refine ⟨rfl, ?_⟩
  simp only [Move.keep, Move.isOra, Bool.false_eq_true, if_false, List.append_nil, Bool.not_false, Bool.toNat_true]
  exact tied_le k N fin out last pq ht (by omega)

theorem tied_noforward (d : Drawn) (h : Party G) (new : Bool) (dd : Bytes) (f : Fault) (c n : ℕ) (hist hist' : List Point)
    (w : World (partyQ (G := G) pq) (Tables.of k r d)) (t : Beside k N fin out last) (u : Fin 3 → Sixty)
    (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q)
    (hp : t.st.procs h = some p) (hpass : w.Passes k N h (startCall new dd)) (hh : ∀ z ∈ hist, z ∈ hist')
    (hgood : ∀ z ∈ hist', ¬ Bad (Tables.of k r d) z)
    (htakes : ({ q with party := { q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ }, calls := q.calls + 1 } :
      SignerQ B W).Takes (Tables.of k r d)) :
    Tied k N fin out last (Tables.of k r d) pq (n + 1) hist'
      (w.take h (startCall new dd) (.ok (.started none none,
        { q with party := { q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ }, calls := q.calls + 1 }))).2
      ((St.count k h new dd (.started none none) (t.st.put h { p with calls := p.calls + 1 }), t.held, t.2.2) :
        Beside k N fin out last) := by
  let box : Box := ⟨u, f, w.disk h, c⟩
  let q' : SignerQ B W := { q with party := { q.party with host := q.party.host.enter box }, calls := q.calls + 1 }
  let p1 : Proc G := { p with calls := p.calls + 1 }
  obtain ⟨hpt, hc, hk1, hk2, hfl⟩ := (ht.procs h).2 q p hq hp
  have hf' : q'.party.host.files = w.disk h := rfl
  have hlg : ({ w with
        proc := update w.proc h (some q')
        calls := update w.calls h (w.calls h + 1)
        log := ⟨h, (w.started h).1, (w.started h).2, startCall new dd, .started none none, w.disk h⟩ :: w.log } :
      World (partyQ pq) (Tables.of k r d)).ledger = w.ledger := by
    rw [ledger_cons w _ _ rfl]
    show Ledger.step (Tables.of k r d) w.ledger _ = w.ledger
    have hfs := files_same' w.ledger ⟨h, (w.started h).1, (w.started h).2, startCall new dd, .started none none, w.disk h⟩
      (congrFun ht.ledger.disks h)
    cases new <;> simp only [startCall, Bool.false_eq_true, if_false, if_true] at hfs ⊢ <;> simp only [Ledger.step, hfs]
  refine tied_counted (hxs := by cases new <;> rfl) (hpass := hpass) (ht := ht) (hh := hh) (hq := hq) (hp := hp) (hf := hf')
    (hro := rfl)
    (hready := by exact ht.ready h q p hq hp)
    (happ := (approvedTied_enter (ht.approvals h q p hq hp) box (p.calls + 1)).mono hh rfl)
    (hoapp := fun _ _ _ _ _ _ ha => ha.mono hh rfl) (hcalls := rfl) (hkg := ⟨Nat.le_succ_of_le hk1, Nat.le_succ_of_le hk2⟩)
    (hpt := procTied_enter (s' := t.st.put h p1) hpt box hfl.symm ⟨rfl, rfl, rfl⟩ (p.calls + 1))
    (hoth := fun _ _ _ _ _ _ hpt1 => procTied_congr hpt1 ⟨rfl, rfl, rfl⟩) (hd := ⟨rfl, rfl, rfl, rfl⟩) (hled := ?_)
    (hgood := hgood) (hz := by intro y v hv; cases hv) (htitles := ht.titles) (hzr := by intro rb hb; cases hb)
    (hhost := by exact ht.hosted h p hp) (htakes := htakes)
  rw [take_keep' pq w h _ _ q' hf' (ht.fit h)]
  have hap := aprr_of ht.ledger (hsp_put (p1 := p1) hp (fun _ h => h) (fun _ _ h => h) rfl) (congrArg Ledger.approved hlg)
    (congrArg Ledger.runs hlg) rfl
  apply LedgerTied.congr ht.ledger (hap := hap.1) (hrr := hap.2)
  all_goals first | rfl | (rw [hlg]) | skip
  intro h' hne
  try rw [hlg]
  refine ht.ledger.grants h' ?_
  by_cases e : h' = h
  · subst e; intro e0; rw [hq] at e0; cases e0
  · simpa [update_of_ne e] using hne

theorem start_dead (d : Drawn) (h : Party G) (new : Bool) (dd : Bytes) (f : Fault) (c : ℕ) (n : ℕ) (hist : List Point)
    (w : World (partyQ (G := G) pq) (Tables.of k r d)) (t : Beside k N fin out last) (u : Fin 3 → Sixty)
    (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q)
    (hp : t.st.procs h = some p)
    (hok : t.st.Passes k N h p (startCall new dd) ∧ (startCall new dd).lastCount c < 2 ^ 64 ∧
      (f.fails = true → ∀ e, startCall new dd ≠ .start e ∧ startCall new dd ≠ .join e))
    (hdead : p.dead = true)
    (res) (hres : res ∈ ((fedQ k N fin out last).step (Tables.of k r d) (.ask h (startCall new dd) f c) u t).support) :
    StartGoal k N fin out last pq r d (.ask h (startCall new dd) f c) n hist w u res := by
  obtain ⟨hpt, hcalls, hkg1, hkg2, hfiles⟩ := (ht.procs h).2 q p hq hp
  let p1 : Proc G := { p with calls := p.calls + 1 }
  have hh : St.host k N (.ask h (startCall new dd) f c) t.1 =
      Prog.ret (.started none none, St.count k h new dd (.started none none) (t.1.put h p1)) := by
    have hok' : t.1.Passes k N h p (startCall new dd) ∧ (startCall new dd).lastCount c < 2 ^ 64 ∧
        (f.fails = true → ∀ e, startCall new dd ≠ .start e ∧ startCall new dd ≠ .join e) := hok
    have hd1 : p1.dead = true := hdead
    cases new <;>
    · simp only [startCall, Bool.false_eq_true, if_false, if_true] at hok'
      simp only [St.host, St.ask, show t.1.procs h = some p from hp, startCall, Bool.false_eq_true, if_false, if_true]
      rw [if_pos hok']
      simp only [St.start]
      rw [if_pos hdead]
      cases readTask dd <;> rfl
  rw [fedQ_pure k N fin out last _ _ u t _ hh] at hres
  have e := (PMF.mem_support_pure_iff _ _).1 hres
  subst e
  have hsound : q.party.host.sound = false := by
    have e := hpt.mem.dead
    rw [hdead] at e
    cases hs : q.party.host.sound
    · rfl
    · rw [hs] at e; exact absurd e (by decide)
  let box : Box := ⟨u, f, w.disk h, c⟩
  have hw : w.Passes k N h (startCall new dd) ∧ (startCall new dd).lastCount c < 2 ^ 64 ∧
      (f.fails = true → ∀ e, startCall new dd ≠ .start e ∧ startCall new dd ≠ .join e) :=
    ⟨(passes_start k N fin out last pq r ht hq hp new dd).2 hok.1, hok.2⟩
  have hqc : q.calls < 2 ^ 39 := by rw [hpt.qcalls, ← hcalls]; exact hw.1.calls39
  have hwait : ∀ c, q.party.waiting c = none := (hpt.cleared hsound).1
  have hrdy : ∀ b, q.party.ready b = none := (hpt.cleared hsound).2
  let q' : SignerQ B W := { q with party := { q.party with host := q.party.host.enter box }, calls := q.calls + 1 }
  have hcall : SignerQ.call pq (Tables.of k r d) (startCall new dd) box q = .ok (.started none none, q') := by
    have hs' : (q.party.host.enter box).sound = false := hsound
    have hs2 : PartyQ.sound { q.party with host := q.party.host.enter box } =
        (.error .source, { q.party with host := q.party.host.enter box }) := by
      unfold PartyQ.sound
      rw [if_neg (by simp only [hs', Bool.false_eq_true, not_false_eq_true])]
      have e1 : (fun _ => none : ℕ → Option _) = q.party.waiting := funext fun x => (hwait x).symm
      have e2 : (fun _ => none : ℕ → Option _) = q.party.ready := funext fun x => (hrdy x).symm
      rw [e1, e2]
    cases new
    · unfold SignerQ.call startCall; rw [if_neg (not_not.2 hqc)]; simp only [Bool.false_eq_true, if_false]
      unfold SignerQ.startOn; rw [hs2]; rfl
    · unfold SignerQ.call startCall; rw [if_neg (not_not.2 hqc)]; simp only [if_true]
      unfold SignerQ.startOn; rw [hs2]; rfl
  have hm : World.move k N (partyQ pq) (Tables.of k r d) u (.ask h (startCall new dd) f c) w =
      w.take h (startCall new dd) (.ok (.started none none, q')) := by
    simp only [World.move, hq]; rw [if_pos hw]; exact congrArg _ hcall
  have hf' : q'.party.host.files = w.disk h := rfl
  unfold StartGoal
  rw [hm]
  refine ⟨by rw [take_keep' pq w h _ _ q' hf' (ht.fit h)], ?_⟩
  simp only [Move.keep, Move.isOra, Bool.false_eq_true, if_false, List.append_nil, Bool.not_false, Bool.toNat_true]
  exact tied_noforward k N fin out last pq r d h new dd f c n hist hist w t u ht q p hq hp hw.1 (fun z hz => hz) ht.good
    (takes_call _ q pq (startCall new dd) box (ht.takes h q hq) _ hcall)

end Refine.MoulinMajorityFull
