import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartT1
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}

def Lower.os {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} (b : Lower k last) : OnState G :=
  ((b.1.1, b.1.2), (b.2.1.1, b.2.2))

def startShare (t : MoulinMajority.Task G) (d : Duty G) : Vals := match t with | .keygen _ => 0 | _ => d.share

structure Grows (os os' : OnState G) : Prop where
  links : os'.1.1.links.length = os.1.1.links.length + 1
  linksAt : ∀ (i : ℕ) (l : Link G), os.1.1.links[i]? = some l → os'.1.1.links[i]? = some l
  committees : os'.1.1.committees = os.1.1.committees
  recs : os'.1.1.stored = os.1.1.stored
  pk : os'.1.1.pk = os.1.1.pk
  barred : os'.1.1.barred = os.1.1.barred
  early : ∀ (i : ℕ) a, os.1.2.2.1.runs[i]? = some a → os'.1.2.2.1.runs[i]? = some a
  late : os'.1.2.2.2 = os.1.2.2.2
  kems : os.2.1.kems <+: os'.2.1.kems
  names : os.2.1.names <+: os'.2.1.names
  pairs : os'.2.1.pairs = os.2.1.pairs
  fresh : ∃ l, os'.1.1.links[os.1.1.links.length]? = some l ∧ l.n = 0
  seeds : os'.2.2.1 = os.2.2.1

def admittedQ (q : SignerQ B W) (box : Box) (tk : Asked) (new : Bool) (c' : Chain (DutyQ B W)) (h' : Host) : SignerQ B W :=
  let qs := ({ q.party with host := q.party.host.enter box } : PartyQ (DutyQ B W) B ApprovalsQ).spend tk new
  let n := qs.started + 1
  let s : SignerQ B W :=
    { q with party := { qs with started := n, host := h', waiting := Function.update qs.waiting n (some (n, 1, c')) },
             calls := q.calls + 1 }
  if tk.kind = 1 then { s with keyGens := s.keyGens - 1 } else s

def startedRun (p : Proc G) (new : Bool) (x : TaskOf) (j : Party G) (dd : Bytes) (c : ℕ) : RunOf G :=
  { c := c, party := j, kind := if new then 4 else if x.kind = 4 then 2 else x.kind, owner := p.started + 1, parts := (decodeParts dd).getD [],
    committee := x.committee, new := x.new, rho := (p.keyFor new x).1, t := (p.keyFor new x).2,
    origin := if new then x.keyShare else [],
    slots := if x.kind = 4 then (sizeOf ((decodeParts dd).getD [])).1 else 0,
    w := if x.kind = 4 then (sizeOf ((decodeParts dd).getD [])).2 else 0 }

theorem startedProc_runs (p : Proc G) (new : Bool) (x : TaskOf) (j : Party G) (dd : Bytes) (c : ℕ) :
    (startedProc p new x j dd c).runs = (p.started + 1, startedRun p new x j dd c) :: p.runs := rfl

theorem call_admitted (pq : QParts B W) (X : Tables) (q : SignerQ B W) (box : Box) (new : Bool) (dd : Bytes) {tk : Asked}
    {place : ℕ} {need : NeedQ} (hs : (q.party.host.enter box).sound = true) (hc : q.calls < 2 ^ 39)
    (hr : q.party.started + 1 < 2 ^ 64) (htk : taskIn dd = some tk)
    (hadm : PartyQ.admitAny (pq.rd X) X { q.party with host := q.party.host.enter box } dd tk new = some (place, need, true))
    {c' : Chain (DutyQ B W)} {h' : Host} {m : Bytes}
    (hstep : Chain.step (pq.run X) ({ duty := dutyOf dd place need } : Chain (DutyQ B W)) (q.party.host.enter box) none =
      .ok (.waiting (some m), c', h')) (hh' : h'.sound = true)
    (hfit : PartyQ.Fits (D := DutyQ B W) (B := B) (.waiting (some m)) c') :
    SignerQ.call pq X (liveCall new dd) box q =
      .ok (.started (some (q.number, q.party.started + 1)) (emptyNone m), admittedQ q box tk new c' h') := by
  rw [code_live pq X q box new dd hs hc]
  have hs2 : PartyQ.sound { q.party with host := q.party.host.enter box } =
      (.ok (), { q.party with host := q.party.host.enter box }) := by
    unfold PartyQ.sound; rw [if_pos hs]
  have hadm' : ((taskIn dd).bind fun a => (PartyQ.admitAny (pq.rd X) X { q.party with host := q.party.host.enter box } dd a new).map
      fun b => (a, b)) = some (tk, place, need, true) := by
    rw [htk, Option.bind_some, hadm, Option.map_some]
  let qs := ({ q.party with host := q.party.host.enter box } : PartyQ (DutyQ B W) B ApprovalsQ).spend tk new
  have hqs_started : qs.started = q.party.started := by
    show (PartyQ.spend _ tk new).started = _
    unfold PartyQ.spend; split_ifs <;> rfl
  have hqs_host : qs.host = q.party.host.enter box := by
    show (PartyQ.spend _ tk new).host = _
    unfold PartyQ.spend; split_ifs <;> rfl
  have hqs_sound : PartyQ.sound { qs with started := qs.started + 1 } = (.ok (), { qs with started := qs.started + 1 }) := by
    unfold PartyQ.sound; rw [if_pos (by show qs.host.sound = true; rw [hqs_host]; exact hs)]
  have hafter : (({ qs with started := qs.started + 1 } : PartyQ (DutyQ B W) B ApprovalsQ).afterStep (.waiting (some m)) h').sound =
      (.ok (), { qs with started := qs.started + 1, host := h' }) := by
    unfold PartyQ.afterStep PartyQ.sound; rw [if_pos hh']
  have hbegin : qs.begin (pq.run X) none { duty := dutyOf dd place need } =
      .ok (qs.started + 1, .ok (.send m),
        { qs with started := qs.started + 1, host := h', waiting := Function.update qs.waiting (qs.started + 1) (some (qs.started + 1, 1, c')) }) := by
    unfold PartyQ.begin
    rw [if_pos (by rw [hqs_started]; exact hr)]
    unfold PartyQ.advance
    dsimp only
    rw [hqs_sound]
    simp only
    have hstep' : Chain.step (pq.run X) ({ duty := dutyOf dd place need } : Chain (DutyQ B W))
        ({ qs with started := qs.started + 1 } : PartyQ (DutyQ B W) B ApprovalsQ).host none = .ok (.waiting (some m), c', h') := by
      rw [show ({ qs with started := qs.started + 1 } : PartyQ (DutyQ B W) B ApprovalsQ).host = q.party.host.enter box from hqs_host]
      exact hstep
    rw [hstep']
    simp only [Aeneas.Std.bind_tc_ok, Aeneas.Std.uncurry_apply_pair]
    rw [if_neg (not_not.2 hfit), hafter]
    simp only [map_eq_bind_pure_comp, pure_bind, Function.comp]
    rfl
  unfold PartyQ.openRun
  rw [hs2]
  simp only
  rw [hadm']
  simp only
  rw [hbegin]
  simp only [Aeneas.Std.bind_tc_ok, Aeneas.Std.uncurry_apply_pair, pure_bind]
  unfold SignerQ.started admittedQ
  rw [← hqs_started]
  by_cases hk : tk.kind = 1
  · simp only [htk, Option.elim, hk, decide_true, if_true]
    rfl
  · simp only [htk, Option.elim, hk, decide_false, if_false, Bool.false_eq_true]
    rfl

def AdmittedStep (k : Kit G) {N : ℕ} {fin : α → St G → Dn G β} {out : β → Approvals.D G (Bool × Win)}
    {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} (pq : QParts B W) (X : Tables) (t : Beside k N fin out last)
    (q : SignerQ B W) (box : Box) (p : Proc G) (new : Bool) (x : TaskOf) (place : ℕ) (need : NeedQ) (dd : Bytes)
    (j : Party G) (d' : Hosts G) (b' : Lower k last) (m : Bytes) : Prop :=
  ∃ (c' : Chain (DutyQ B W)) (h' : Host) (g : Option (Grant G)) (rr : Report),
    Chain.step (pq.run X) ({ duty := dutyOf dd place need } : Chain (DutyQ B W)) (q.party.host.enter box) none =
      .ok (.waiting (some m), c', h') ∧ c'.duty = dutyOf dd place need ∧ h'.sound = true ∧
    h'.files = (q.party.host.enter box).files ∧ h'.ek X = (q.party.host.enter box).ek X ∧
    h'.seed = (q.party.host.enter box).seed ∧ h'.hedge = (q.party.host.enter box).hedge ∧
    PartyQ.Fits (D := DutyQ B W) (B := B) (.waiting (some m)) c' ∧
    StartNeeds k X t.held j dd g rr ∧ d' = { afterStart t.held j dd g rr with seen := d'.seen } ∧
    Grows t.below b'.os ∧ ChainTied pq k.K X t.st.committees b'.os (startedRun { p with calls := p.calls + 1 } new x j dd t.st.links) c' ∧
    CoreBare b'.os ∧ Apart b'.os ∧ NamesIn b'.os ∧
    (∀ parts task keys, testsOf X t.wires j dd = some (parts, task, keys) →
      (∃ l, b'.os.1.1.links[t.below.1.1.links.length]? = some l ∧ l.task = task) ∧
      b'.os.1.2.2.1.runs = t.below.1.2.2.1.runs ++ [firstRun task j] ∧
      (∃ L, b'.os.2.2.2 = t.below.2.2.2 ++ L ∧ L.length = ((openTargets task j).filter (· ∉ G.corrupt)).length) ∧
      b'.os.2.1.pk = t.below.2.1.pk)

variable (k : Kit G)

theorem opensAt_hedged {k : Kit G} {s : OnState G} {j : Party G} {t : MoulinMajority.Task G} {keys : Party G → ℕ} {d : Duty G}
    (h : OpensAt k s j t keys d) (y : Bytes) (c : ℕ) : OpensAt k (s.hedged y c) j t keys d :=
  ⟨h.core, h.hostKey, h.honest, h.room, h.pos, h.keys⟩

end Refine.MoulinMajorityFull
