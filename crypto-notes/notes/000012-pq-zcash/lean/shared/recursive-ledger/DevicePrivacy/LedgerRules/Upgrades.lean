import DevicePrivacy.LedgerRules.LiveJoin
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Upgrades. Fixed: lgE, L, lag, dI, dH, MAX, pid, the switches, and of the history slot its state, exp, step, root, mark,
    undo, doc, Nf. Free at any height: branch, C, maxN, room, one, virtual slot, wallet dials, and the slot's evidence
    (shape, check, builder, capacity, start-up condition). The authority slot, one of the four slots of tower-specification §15, is not read by the node at all. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace DevicePrivacy.LedgerRules.ChainCircuits
open Safe
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist}

/-- P with the free dials of Q; Hs with the evidence of G -/
@[reducible] def Par.re (P Q : Par) : Par :=
  { Q with lgE := P.lgE, L := P.L, lag := P.lag, dI := P.dI, dH := P.dH, MAX := P.MAX, pid := P.pid, off := P.off }
@[reducible] def Hist.re (Hs G : Hist) : Hist := { Hs with shape := G.shape, chk := G.chk, build := G.build, cap := G.cap, start := G.start }
/-- the class of P, by equations -/
structure SameFixed (P Q : Par) : Prop where
  lgE : Q.lgE = P.lgE
  L : Q.L = P.L
  lag : Q.lag = P.lag
  dI : Q.dI = P.dI
  dH : Q.dH = P.dH
  MAX : Q.MAX = P.MAX
  pid : Q.pid = P.pid
  off : Q.off = P.off
theorem SameFixed.eq {Q : Par} (h : SameFixed P Q) : P.re Q = Q := by
  obtain ⟨a, b, c, d, e, f, g, i⟩ := h
  cases P; cases Q; simp only at a b c d e f g i; subst a b c d e f g i; rfl
/-- gap files under other dials and another capacity differ in evidence only -/
theorem hGap_re (Q two K K') : hGap (P.re Q) two K' = (hGap P two K).re (hGap (P.re Q) two K') := rfl

variable {Q : Par} {G : Hist} {vs : List (View W)} {as : List (Anc W)} {s s' : St W (Hs.S W)}
theorem Run.up (Q G) {s : Hs.S W} (h : Run o P Hs vs s) : Run o (P.re Q) (Hs.re G) vs s := by
  induction h with
  | nil => exact .nil
  | snoc _ f e ih => exact ih.snoc f e
theorem Run.down {s : (Hs.re G).S W} (h : Run o (P.re Q) (Hs.re G) vs s) : Run o P Hs vs s := by
  induction h with
  | nil => exact .nil
  | snoc _ f e ih => exact ih.snoc f e
theorem Spec.up (Q G) (h : Spec o P Hs vs as s) : Spec o (P.re Q) (Hs.re G) vs as s :=
  { h with run := h.run.up Q G, anc := ⟨h.anc.len, fun n an e =>
    let ⟨a, b, ⟨sn, r, c⟩, d⟩ := h.anc.opn n an e; ⟨a, b, ⟨sn, r.up Q G, c⟩, d⟩⟩ }
theorem Spec.down (h : Spec o (P.re Q) (Hs.re G) vs as s) : Spec o P Hs vs as s :=
  { h with run := h.run.down, anc := ⟨h.anc.len, fun n an e =>
    let ⟨a, b, ⟨sn, r, c⟩, d⟩ := h.anc.opn n an e; ⟨a, b, ⟨sn, r.down, c⟩, d⟩⟩ }
theorem ArchOk.up (Q G) {a} (h : ArchOk o P Hs a) : ArchOk o (P.re Q) (Hs.re G) a := ⟨h.spec.up Q G, h.root, h.room⟩
theorem ArchOk.down {a : Arch W (Hs.S W)} (h : ArchOk o (P.re Q) (Hs.re G) a) : ArchOk o P Hs a := ⟨h.spec.down, h.root, h.room⟩

/-- the dials and the evidence in force for the block at each height; a block with its mint leaves -/
abbrev Sched := Nat → Par × Hist
abbrev MB (W : Type) := Blk W × List W
variable (o P Hs) (sch : Sched)
def applyS (s : St W (Hs.S W)) (b : MB W) : Except Ck (St W (Hs.S W)) :=
  apply o (P.re (sch s.n).1) (Hs.re (sch s.n).2) s b.1 b.2
def archS : List (MB W) → Arch W (Hs.S W)
  | [] => Arch.init o P Hs
  | b :: ch => let a := archS ch; Arch.push o (P.re (sch a.st.n).1) (Hs.re (sch a.st.n).2) a b.1 b.2
inductive ChainS : List (MB W) → St W (Hs.S W) → Prop
  | nil : ChainS [] (genesis o P Hs)
  | cons {ch s b s'} : ChainS ch s → applyS o P Hs sch s b = .ok s' → ChainS (b :: ch) s'
def viewsM (ch : List (MB W)) : List (View W) := ch.reverse.map fun b => b.1.view o P b.2
def leavesM (ch : List (MB W)) : List (List W) := ch.reverse.map fun b => b.1.leaves ++ b.2
/-- every member in force is well formed and has a sound slot -/
def Sched.Ok : Prop := ∀ t, (P.re (sch t).1).Ok ∧ Nonempty (Sound o (P.re (sch t).1) (Hs.re (sch t).2))
variable {o P Hs sch} {ch : List (MB W)}
theorem Chain.toS {ch} (h : Chain o P Hs ch s) : ChainS o P Hs (fun _ => (P, Hs)) (ch.map (·, [])) s := by
  induction h with
  | nil => exact .nil
  | cons _ a ih => exact ih.cons a
theorem const_ok (hP : P.Ok) (law : Sound o P Hs) : Sched.Ok o P Hs fun _ => (P, Hs) := fun _ => ⟨hP, ⟨law⟩⟩
/-- Upgrades. After any schedule whose members are well formed with sound slots (Sched.Ok), the archive is sound for every member of the class, so each theorem on ArchOk or Spec (prove, accept, lift, undo, join, size) holds with the parameters in force at the next block. -/
theorem archS_ok (ok : sch.Ok o P Hs) (ch : List (MB W)) (Q G) : ArchOk o (P.re Q) (Hs.re G) (archS o P Hs sch ch) := by
  refine ArchOk.up Q G ?_
  induction ch with
  | nil => exact .init
  | cons b ch ih => obtain ⟨hQ, ⟨law⟩⟩ := ok (archS o P Hs sch ch).st.n; exact ((ih.up _ _).push hQ law b.1 b.2).down
theorem ChainS.arch (c : ChainS o P Hs sch ch s) : let a := archS o P Hs sch ch
    a.st = s ∧ a.views = viewsM o P ch ∧ a.leaves = leavesM ch := by
  induction c with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | @cons ch s b s' _ a ih =>
    obtain ⟨rfl, i2, i3⟩ := ih
    unfold applyS at a
    simp only [archS, Arch.push, a, i2, i3]
    exact ⟨trivial, by simp [viewsM]; rfl, by simp [leavesM]⟩
theorem ChainS.spec (ok : sch.Ok o P Hs) (c : ChainS o P Hs sch ch s) (Q G) :
    Spec o (P.re Q) (Hs.re G) (viewsM o P ch) (archS o P Hs sch ch).ancs s := by
  obtain ⟨rfl, i, _⟩ := c.arch; exact i ▸ (archS_ok ok ch Q G).spec
theorem ChainS.n (ok : sch.Ok o P Hs) (c : ChainS o P Hs sch ch s) : s.n = ch.length := by
  simpa [viewsM] using (c.spec ok P Hs).n
/-- what the checks in force said of each body -/
theorem ChainS.body (ok : sch.Ok o P Hs) (c : ChainS o P Hs sch ch s) {b} (a : applyS o P Hs sch s b = .ok s') :
    ∀ y ∈ b.1.flatten, BodyOk o (P.re (sch ch.length).1) (Hs.re (sch ch.length).2) (archS o P Hs sch ch).ancs ch.length y := by
  obtain ⟨hQ, ⟨law⟩⟩ := ok s.n
  have := ((c.spec ok _ _).apply_inv hQ law a).1
  rw [c.n ok] at this; simpa [viewsM] using this
/-- blocks are no wider than the largest room so far -/
theorem ChainS.wide (ok : sch.Ok o P Hs) (c : ChainS o P Hs sch ch s) {r} (h : ∀ t < ch.length, (sch t).1.room ≤ r) :
    ∀ v ∈ viewsM o P ch, v.pairs.length ≤ r := by
  induction c with
  | nil => nofun
  | @cons ch s b _ c a ih =>
    intro v m
    simp only [viewsM, List.reverse_cons, List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at m
    obtain m | rfl := m
    · exact ih (fun t l => h t (Nat.lt_succ_of_lt l)) v m
    · obtain ⟨hP, ⟨law⟩⟩ := ok s.n
      have k : (b.1.leaves ++ b.2).length ≤ (sch s.n).1.room := ((c.spec ok _ _).apply_inv hP law a).2.2
      have := h s.n (by rw [c.n ok]; exact Nat.lt_succ_self _)
      have := leaves_length (o := o) (P := P) (ms := b.2) b.1
      rw [List.length_append] at k; omega
theorem Chain.wide (hP : P.Ok) (law : Sound o P Hs) {ch} (c : Chain o P Hs ch s) : ∀ v ∈ views o P ch, v.pairs.length ≤ P.room := fun v m =>
  c.toS.wide (const_ok hP law) (fun _ _ => Nat.le_refl _) v (by simpa [viewsM, views] using m)
/-- earlier anchors stay -/
theorem ChainS.suffix {l} (c : ChainS o P Hs sch (l ++ ch) s) : ∃ s0, ChainS o P Hs sch ch s0 ∧
    (archS o P Hs sch ch).ancs <+: (archS o P Hs sch (l ++ ch)).ancs := by
  induction l generalizing s with
  | nil => exact ⟨s, c, List.prefix_refl _⟩
  | cons b l ih =>
    cases c with
    | cons c a =>
      obtain ⟨s0, c0, p⟩ := ih c
      refine ⟨s0, c0, p.trans ?_⟩
      simp only [List.cons_append, archS, Arch.push]; split
      · exact List.prefix_refl _
      · exact List.prefix_append _ _
/-- the schedule bears on which chains are accepted, not on their state -/
theorem ChainS.det {sch'} (ok : sch.Ok o P Hs) (ok' : Sched.Ok o P Hs sch') (c : ChainS o P Hs sch ch s)
    (c' : ChainS o P Hs sch' ch s') : s = s' := by
  induction c generalizing s' with
  | nil => cases c'; rfl
  | @cons _ s0 _ _ _ a ih =>
    cases c' with
    | cons c' a' =>
      cases ih c'
      obtain ⟨_, _, hs, e, rfl⟩ := (apply_iff (ok s0.n).1).1 a
      obtain ⟨_, _, hs', e', rfl⟩ := (apply_iff (ok' s0.n).1).1 a'
      cases e.symm.trans e'; rfl
/-- one undo serves all heights -/
theorem ChainS.undo (ok : sch.Ok o P Hs) (law : Law o P Hs) (c : ChainS o P Hs sch ch s) {b}
    (a : applyS o P Hs sch s b = .ok s') : undo Hs s' (mark P Hs s) = s := by
  obtain ⟨hQ, ⟨lq⟩⟩ := ok s.n
  have h := c.spec ok (sch s.n).1 (sch s.n).2
  obtain ⟨_, _, hs, e, rfl⟩ := (h.apply_iff hQ lq).1 a
  have u := law.undo h.run.down (h.apply_inv hQ lq a).2.1 e
  have h := h.down
  rw [← h.n] at u
  simp only [ChainCircuits.undo, mark, ChainCircuits.nextSt, u, List.tail_cons]
  refine (congrArg (fun l => ({ s with ancs := l } : St W (Hs.S W))) (filter_split _ _ ?_)).trans rfl
  rw [h.ancs, List.pairwise_reverse, List.pairwise_map]
  refine (h.anc.sorted.filter _).imp fun {a b} l q => ?_
  have := law.mono (P.x_mono (Nat.le_of_lt l)); have := of_decide_eq_true q
  exact decide_eq_true (Nat.le_trans this ‹_›)

/-! The gap-file slot: any schedule of dials and capacities. -/
def schedGap (P : Par) (two : Bool) (f : Nat → Par × Nat) : Sched := fun t => ((f t).1, hGap (P.re (f t).1) two (f t).2)
theorem schedGap_ok {two K f} (ho : Gap.Ord o.lt) (hn : NumInj o) (hl : two = true → P.lag = 0) (h : ∀ t, (P.re (f t).1).Ok) :
    (schedGap P two f).Ok o P (hGap P two K) := fun t => ⟨h t, ⟨hGap_sound o two (h t) (f t).2 ho hn hl⟩⟩
theorem archS_hGap {two K f} (ho : Gap.Ord o.lt) (hn : NumInj o) (hl : two = true → P.lag = 0)
    (h : ∀ t, SameFixed P (f t).1 ∧ (f t).1.Ok) (ch : List (MB W)) {Q} (q : SameFixed P Q) (K') : ArchOk o Q (hGap Q two K') (archS o P (hGap P two K) (schedGap P two f) ch) := by
  rw [← q.eq]; exact archS_ok (schedGap_ok ho hn hl fun t => (h t).1.eq.symm ▸ (h t).2) ch Q (hGap (P.re Q) two K')
end DevicePrivacy.LedgerRules.ChainCircuits
