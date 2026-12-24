import Refine.MoulinMajorityFull.Proof.ClaimKeepsRunBase
import MoulinMajority.Proof.Approvals.JoinPath
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → Approvals.D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool)

def liveCall (new : Bool) (dd : Bytes) : Public := if new then .join dd else .start dd

def startedProc (p : Proc G) (new : Bool) (x : TaskOf) (j : Party G) (dd : Bytes) (c : ℕ) : Proc G :=
  let n := p.started + 1
  let r : RunOf G := {
    c := c, party := j, kind := if new then 4 else if x.kind = 4 then 2 else x.kind, owner := n, parts := (decodeParts dd).getD [],
    committee := x.committee, new := x.new, rho := (p.keyFor new x).1, t := (p.keyFor new x).2,
    origin := if new then x.keyShare else [],
    slots := if x.kind = 4 then (sizeOf ((decodeParts dd).getD [])).1 else 0,
    w := if x.kind = 4 then (sizeOf ((decodeParts dd).getD [])).2 else 0 }
  { p.spend new x with runs := (n, r) :: p.runs, started := n }

def St.Capped (s : St G) (dd : Bytes) (x : TaskOf) : Prop :=
  (x.kind = 2 → ∃ t ∈ s.batchTask dd, Carried' t) ∧ (x.kind = 4 → ∃ t ∈ s.batchTask dd, CarriedPacked t) ∧
    (x.kind = 4 → PackFits (G := G) s.committees ((decodeParts dd).getD []))
abbrev PartyQ.admitAny {D : Type} (rd : AdmitReads) (X : Tables) (q : PartyQ D B ApprovalsQ) (dd : Bytes) (t : Asked) (new : Bool) :
    Option (ℕ × NeedQ × Bool) := if packedTask dd = true then q.admitPacked rd X t new else q.admit rd X t new

theorem live_path (X : Tables) (h : Party G) (new : Bool) (dd : Bytes) (f : Fault) (c : ℕ) (t : Beside k N fin out last)
    (u : Fin 3 → Sixty) (p : Proc G) (hp : t.st.procs h = some p)
    (hok : t.st.Passes k N h p (liveCall new dd) ∧ (liveCall new dd).lastCount c < 2 ^ 64 ∧
      (f.fails = true → ∀ e, liveCall new dd ≠ .start e ∧ liveCall new dd ≠ .join e))
    (res) (hres : res ∈ ((fedQ k N fin out last).step X (.ask h (liveCall new dd) f c) u t).support) :
    ∃ s0 d' b', Approvals.Path (GateRun k last X)
      ((t.1.put h { p with calls := p.calls + 1 }).start h { p with calls := p.calls + 1 } f c new dd)
      (t.held, feedBelow t u, []) (res.1, s0) (d', b', res.2.2) ∧ res.2.1 = (St.count k h new dd res.1 s0, d', unfeed b') := by
  obtain ⟨s', d', b', hpath, he⟩ := fed_path k N fin out last X _ u t res hres
  have key : ∀ {s'' : St G} (hq : Approvals.Path (GateRun k last X)
      ((fun r => (r.1, St.count k h new dd r.1 r.2)) <$>
        (t.1.put h { p with calls := p.calls + 1 }).start h { p with calls := p.calls + 1 } f c new dd)
      (t.held, feedBelow t u, []) (res.1, s'') (d', b', res.2.2)), res.2.1 = (s'', d', unfeed b') →
      ∃ s0 d' b', Approvals.Path (GateRun k last X)
        ((t.1.put h { p with calls := p.calls + 1 }).start h { p with calls := p.calls + 1 } f c new dd)
        (t.held, feedBelow t u, []) (res.1, s0) (d', b', res.2.2) ∧ res.2.1 = (St.count k h new dd res.1 s0, d', unfeed b') := by
    intro s'' hq he'
    obtain ⟨b, hb, e⟩ := Join.path_map hq
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    refine ⟨b.2, d', b', ?_, ?_⟩
    · rw [e1]; exact hb
    · rw [he', e2, e1]
  cases new
  · simp only [St.host, St.ask, hp, liveCall, Bool.false_eq_true, if_false] at hpath
    simp only [liveCall, Bool.false_eq_true, if_false] at hok
    rw [if_pos hok] at hpath
    exact key hpath he
  · simp only [St.host, St.ask, hp, liveCall, if_true] at hpath
    simp only [liveCall, if_true] at hok
    rw [if_pos hok] at hpath
    exact key hpath he

theorem start_cases {flt : Fault} (X : Tables) (s : St G) (h : Party G) (p : Proc G) (hdead : p.dead = false) (c : ℕ) (new : Bool)
    (dd : Bytes) {z z' : Hosts G × Lower k last × List Point} {a : Shown} {s' : St G}
    (hpath : Approvals.Path (GateRun k last X) (s.start h p flt c new dd) z (a, s') z') :
    (a = no ∧ s' = s ∧ z' = z ∧ ¬ ∃ x j, readTask dd = some x ∧ (readTask dd).bind (s.partyFor h p new) = some j ∧
        (p.Approves new x ∧ s.Free h flt new x) ∧ s.Capped dd x) ∨
    ∃ x j, readTask dd = some x ∧ (readTask dd).bind (s.partyFor h p new) = some j ∧ (p.Approves new x ∧ s.Free h flt new x) ∧
      s.Capped dd x ∧ ∃ z1 yh y,
        GateRun k last X (.inl (.inr (.hedge p.hedge (upTo (if x.kind = 2 ∨ x.kind = 4 then 2 else 0) c)))) z yh z1 ∧
        GateRun k last X (.inl (.inr (.start j dd))) z1 y z' ∧ (y = none → a = no ∧ s' = s) ∧
        ∀ m, y = some m → a = .started (some (p.number, p.started + 1)) (leaving m) ∧
          s' = { s.put h (startedProc p new x j dd s.links) with links := s.links + 1 } := by
  unfold St.start at hpath
  simp only [hdead, Bool.false_eq_true, if_false] at hpath
  cases hx : readTask dd with
  | none =>
    simp only [hx] at hpath
    obtain ⟨e1, e2⟩ := hpath
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
    exact Or.inl ⟨rfl, rfl, e2, fun ⟨x, j, h1, _⟩ => by simp at h1⟩
  | some x =>
    cases hj : s.partyFor h p new x with
    | none =>
      simp only [hx, Option.bind_some, hj] at hpath
      obtain ⟨e1, e2⟩ := hpath
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
      exact Or.inl ⟨rfl, rfl, e2, fun ⟨x', j', h1, h2, _⟩ => by simp [hj] at h2⟩
    | some j =>
      simp only [hx, Option.bind_some, hj] at hpath
      by_cases hc : (p.Approves new x ∧ s.Free h flt new x) ∧ (x.kind = 2 → ∃ t ∈ s.batchTask dd, Carried' t) ∧ (x.kind = 4 → ∃ t ∈ s.batchTask dd, CarriedPacked t) ∧
          (x.kind = 4 → PackFits (G := G) s.committees ((decodeParts dd).getD []))
      · rw [if_pos hc] at hpath
        obtain ⟨yh, z1, hact1, hpath2⟩ := hpath
        obtain ⟨y, z2, hact2, hpath3⟩ := hpath2
        refine Or.inr ⟨x, j, rfl, by simp [hj], hc.1, hc.2, z1, yh, y, hact1, ?_, ?_, ?_⟩
        · cases y with
          | none => obtain ⟨e1, e2⟩ := hpath3; rw [e2]; exact hact2
          | some m => obtain ⟨e1, e2⟩ := hpath3; rw [e2]; exact hact2
        · intro hy; subst hy; obtain ⟨e1, e2⟩ := hpath3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1; exact ⟨rfl, rfl⟩
        · intro m hy; subst hy; obtain ⟨e1, e2⟩ := hpath3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1; exact ⟨rfl, rfl⟩
      · rw [if_neg hc] at hpath
        obtain ⟨e1, e2⟩ := hpath
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
        refine Or.inl ⟨rfl, rfl, e2, fun ⟨x', j', h1, h2, h3, h4⟩ => hc ?_⟩
        obtain rfl := Option.some_inj.1 h1
        exact ⟨h3, h4⟩

section
variable {B W : Type}
theorem code_live (pq : QParts B W) (X : Tables) (q : SignerQ B W) (box : Box) (new : Bool) (dd : Bytes)
    (hs : (q.party.host.enter box).sound = true) (hc : q.calls < 2 ^ 39) :
    SignerQ.call pq X (liveCall new dd) box q =
      (PartyQ.openRun (pq.run X) (pq.rd X) X { q.party with host := q.party.host.enter box } dd new) >>= fun y =>
        pure (({ q with party := y.2, calls := q.calls + 1 } : SignerQ B W).started dd y.1) := by
  have hs2 : PartyQ.sound { q.party with host := q.party.host.enter box } = (.ok (), { q.party with host := q.party.host.enter box }) := by
    unfold PartyQ.sound; rw [if_pos hs]
  cases new
  · unfold SignerQ.call liveCall; rw [if_neg (not_not.2 hc)]; simp only [Bool.false_eq_true, if_false]
    unfold SignerQ.startOn; rw [hs2]
  · unfold SignerQ.call liveCall; rw [if_neg (not_not.2 hc)]; simp only [if_true]; unfold SignerQ.startOn; rw [hs2]

theorem code_refuses (pq : QParts B W) (X : Tables) (q : SignerQ B W) (box : Box) (new : Bool) (dd : Bytes)
    (hs : (q.party.host.enter box).sound = true) (hc : q.calls < 2 ^ 39)
    (hno : ¬ ∃ t place need, taskIn dd = some t ∧
      PartyQ.admitAny (pq.rd X) X { q.party with host := q.party.host.enter box } dd t new = some (place, need, true)) :
    SignerQ.call pq X (liveCall new dd) box q =
      .ok (.started none none, { q with party := { q.party with host := q.party.host.enter box }, calls := q.calls + 1 }) := by
  rw [code_live pq X q box new dd hs hc]
  have hs2 : PartyQ.sound { q.party with host := q.party.host.enter box } = (.ok (), { q.party with host := q.party.host.enter box }) := by
    unfold PartyQ.sound; rw [if_pos hs]
  unfold PartyQ.openRun
  rw [hs2]
  simp only
  split
  · rename_i t0 place0 need0 e0
    exfalso; apply hno
    rw [Option.bind_eq_some_iff] at e0
    obtain ⟨t1, ht1, e1⟩ := e0
    rw [Option.map_eq_some_iff] at e1
    obtain ⟨a1, ha1, e2⟩ := e1
    simp only [Prod.mk.injEq] at e2
    obtain ⟨-, rfl⟩ := e2
    exact ⟨t1, place0, need0, ht1, ha1⟩
  · simp [SignerQ.started]
    rfl
end

end Refine.MoulinMajorityFull
