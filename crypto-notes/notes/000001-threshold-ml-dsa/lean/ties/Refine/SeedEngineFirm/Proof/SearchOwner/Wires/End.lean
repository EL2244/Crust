import Refine.SeedEngineFirm.Proof.SearchOwner.Wires.Links
import Refine.SeedEngineFirm.Proof.HonestSearch.Sender
/-! # A member at the end of the batch -/
noncomputable section
namespace Refine.SeedEngineFirm.Dispute.Owner.Wires
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang line_mem)
open Refine.SeedEngineFirm.Proof.Safe (batch_of link_ok in_batch now_eq Good moves mem_moves flows reached_good)
open Refine.SeedEngineFirm.Proof.Bridge (Live live_ends reached_held reached_settled once_of)
open Refine.SeedEngineFirm.Honest (Beside Values Shared OneSetup Slotted Sited Entered IsLast)
open Refine.SeedEngineFirm.Honest.Pair (cutAt)
open Refine.SeedEngineFirm.Honest.Gap (bare)
open Refine.SeedEngineFirm.Honest.Gap (From)
open Refine.SeedEngineFirm.Honest.Parts (passes passes_le)
variable {aes : Cipher} {k : keys.Keys} {T : Table} {H : ℕ → Vec} {x y : Member} {b : Seen} {U j w : ℕ} {d : ℕ → Dying} {E : Desk} {G : ℕ → ℕ → Vec}

theorem Pace.alive (h : Pace aes k T H x) : x.phase ≠ .Dead := by
  induction h with
  | join x _ n => rw [(now_eq n nofun).2]; nofun
  | pass x y _ _ _ _ n => rw [(now_eq n nofun).2]; nofun
  | send x y out h n e => rcases (Bridge.round_keeps h.good n (Honest.Gap.round_of n e).2).2 with c | c <;> rw [c] <;> nofun
  | take x reply a _ n e => exact (Bridge.taken_phase n e).2
  | form x _ _ _ _ ih => exact ih
  | gift x y h g _ _ _ ih => obtain ⟨m, e, -⟩ := Bridge.gift_grows h.firm g; rw [e]; exact ih
/-- Member j stood as y after the last reply. -/
structure Last (aes : Cipher) (b : Seen) (d : Dying) (E : Desk) (T : Table) (H : ℕ → Vec) (j : ℕ) (y : Member) : Prop where
  pace : Pace aes d.k T H y
  noted : Noted aes d.k T H y E none
  same : y.plan = b.P ∧ y.me = j ∧ y.rid = b.rid ∧ d.x.me = j ∧ d.x.mem.points = y.mem.points ∧ b.x.publics = y.mem.publics ∧
    d.x.setup = y.setup ∧ d.x.crew = y.crew ∧ ∀ r ≤ rounds b.P, b.views r = y.views[r]!
  done : y.done = rounds b.P ∧ y.now ≠ .Joining ∧ Bridge.Ripe y ∧ rounds b.P < y.sent.length
  opened : GivenOnce aes { d.x with asked := some 0 } ∧ Failed aes d E
variable (W : Words64) {X : Ext} (A : Aes X aes) (al : Aligns X)
include W A al
theorem last_of (h : Stand aes b U d E T G) (hj : j ∈ members U) : ∃ y, Last aes b (d j) E T (G j) j y := by
  obtain ⟨eb, pub, K, o, s, y, n, e⟩ := h.each j hj
  obtain ⟨setup, seed, O⟩ := h.keys
  obtain ⟨e1, -, e3, e4, e5, -⟩ := o.seen
  have r := beside n
  have run := batch n
  obtain ⟨ns, ph⟩ := now_eq s.2.1 nofun
  have bp : (d j).b.P = b.P := by rw [eb]
  have px : (d j).x.plan = y.plan := by rw [e]; unfold Member.openBatch; split <;> rfl
  have p : y.plan = b.P := px.symm.trans (e1.symm.trans bp)
  have L : Live y := by
    rw [e] at ns ph
    unfold Member.openBatch at ns ph
    split at ph
    · next c => rw [if_pos c] at ns; exact ⟨ns, run, c.2.elim (fun t => .inr (.inl (now_eq (p := .Working) t nofun).2))
        fun t => .inr (.inr (.inl (now_eq (p := .Closed) t nofun).2))⟩
    · next c => rw [if_neg c] at ns; exact ⟨ns, run, .inr (.inr (.inr ph))⟩
  have pc := (pace W A al K n (p ▸ h.rules.1) L).1
  have c : y.plan.run = false ∧ (y.now = .Working ∨ y.now = .Closed) := by
    by_contra c
    rw [e, Member.openBatch, if_neg c] at ph
    exact pc.alive ph
  have f : Failed aes (d j) E := ⟨y, r, run, h.failed.1, p ▸ h.failed.2, e, s⟩
  have g : GivenOnce aes y.openBatch.2 := .openBatch y (once W A al K n)
  rw [Member.openBatch, if_pos c] at e g
  have me : (d j).x.me = j := s.2.2.1.1.symm.trans (O.2 j hj).2.2.1
  obtain ⟨_, ac⟩ := (safeFirm_holds W X aes A al y pc.base.1).2.1
  obtain ⟨v, -⟩ := Bridge.beside_agree W below safeFirm_holds A al K r run
  have full := h.failed.2
  rw [Bridge.seen_of rfl (List.ne_nil_of_length_pos (by omega))] at v
  have dn : y.done = rounds b.P := by have := ac.logs.1; rw [← v] at this; omega
  have sent : y.sent.getD (rounds y.plan) [] ≠ [] := by have := s.2.2.2.1; rwa [e] at this
  have k8 : (d j).x.views = y.views := by rw [e]
  have lv : (d j).views.val.length = rounds b.P + 1 := by rw [← List.length_map (bytes ·.val), e4, k8, ← v, full]
  refine ⟨y, pc, n, ⟨p, by rw [← me, e], by rw [show b.rid = (d j).b.rid by rw [eb], e3, e], me, by rw [e], by rw [← pub, e], by rw [e], by rw [e],
    fun r hr => ?_⟩, ⟨dn, by rcases c.2 with c | c <;> rw [c] <;> nofun, ((reached_held pc.base.1).2 L.1 run).2.2
      (c.2.elim (fun t => .inl (now_eq t nofun).2) fun t => .inr (.inl (now_eq t nofun).2)) sent, ?_⟩, by rw [e]; exact g, f⟩
  · rw [show b.views r = (d j).b.views r by rw [eb], e5 r (by omega), ← k8, ← e4, Slots.view, bang (by simp; omega), bang (by simp; omega)]; simp
  · by_contra c; exact sent (List.getD_eq_default _ _ (p ▸ not_lt.1 c))
variable {e : Dying} (K : Either e.k) (h : Last aes b e E T H j y)
include h
omit W A al in
theorem Last.blind (hw : w < b.P.nodes.val.length) (d : DrawnFrom b.P w .Blind) : (y.mem.points w).There := by
  obtain ⟨p, -⟩ := h.same
  rw [← p] at hw d
  refine h.done.2.2.1.points w hw (fun q hq a ha c => ?_) fun _ => .inr d
  rcases ((flows h.pace.firm).wires q hq a ha).2.2.2.2 with t | t <;> rw [c] at t
  · simp only [Safe.Early, h.pace.run, Bool.false_eq_true, if_false] at t
    exact absurd (.inl d) (Honest.Gap.not_blind fun _ _ _ => t)
  · obtain ⟨_, _, o | o, -⟩ := d <;> simp [o, Local] at t
omit W A al in
theorem Last.ready (hw : w < b.P.nodes.val.length) : (node b.P w).ready.val < y.done := by
  obtain ⟨p, -⟩ := h.same
  rw [h.done.1]
  rw [← p] at hw ⊢
  exact node_eq hw ▸ (batch_of h.pace.firm h.pace.run).ready.1 _ (List.getElem_mem hw)
include K
/-- Each point of the table follows from seeds and table. -/
theorem Last.from (R : Entered b.P) (s : ∀ G ∈ b.P.regions.val, G.stream = .Source ∨ G.stream = .Mask ∨ G.stream = .Blind) (hw : w < b.P.nodes.val.length) :
    From T b.P j (allDrawn aes b.P e.k [b.rid]) w (T.points j w) ∧ ∀ G i, (node b.P w).op = .Drawn G i → Knows b.P w j →
      T.values w = (allDrawn aes b.P e.k [b.rid]).values w := by
  have rd := h.ready hw
  have bl := h.blind hw
  obtain ⟨p, rfl, id, -⟩ := h.same
  rw [← p] at R s hw rd bl ⊢
  rw [← id]
  obtain ⟨i1, i2⟩ := h.pace.sure W A al K R
  have kind G i (o : (node y.plan w).op = .Drawn G i) : (DrawnFrom y.plan w .Source ∨ DrawnFrom y.plan w .Mask) ∨ DrawnFrom y.plan w .Blind := by
    have N := (h.pace.firm.nodes w hw).2.2.2.2
    rw [o] at N
    rcases s _ (region_eq N.1 ▸ List.getElem_mem N.1 : region y.plan G.val ∈ _) with c | c | c
    exacts [.inl (.inl ⟨G, i, .inl o, c⟩), .inl (.inr ⟨G, i, .inl o, c⟩), .inr ⟨G, i, .inl o, c⟩]
  refine ⟨?_, fun G i o kn => (h.pace.knowing W A al K R).2 w hw G i o kn ((kind G i o).imp (⟨h.done.2.1, ·⟩) bl)⟩
  by_cases g : (node y.plan w).op = .Given
  · exact .given g
  by_cases d : DrawnFrom y.plan w .Blind
  · exact h.pace.base.2.2.points w (bl d) ▸ i1.points w hw (absurd · g) (bl d)
  · exact i2 w hw (rd.trans_le passes_le.1) g fun G i o => (kind G i o).resolve_right d
/-- Each known value follows from seeds and table. -/
theorem Last.worth (R : Slotted b.P) (O : OwnWires b.P) (s : ∀ G ∈ b.P.regions.val, G.stream = .Source ∨ G.stream = .Mask ∨ G.stream = .Blind)
    (hw : w < b.P.nodes.val.length) (g : (node b.P w).op ≠ .Given) (kn : Knows b.P w j) : Worth T b.P j (allDrawn aes b.P e.k [b.rid]) w (T.values w) := by
  have dv := (h.from W A al K R.link.2.1 s hw).2
  have rd := h.ready hw
  obtain ⟨p, rfl, id, -⟩ := h.same
  rw [← p] at R O hw g kn rd dv ⊢
  rw [← id] at dv ⊢
  have F := h.pace.firm
  rcases Safe.op_cases y.plan w with o | o | ⟨G, i, o | o⟩ | o
  · exact absurd o g
  · exact h.pace.shown W A al K R.link.2.1 (once_of F O) o hw rd.le kn
  · exact dv G i o kn ▸ .drawn o kn
  · exact absurd o (Safe.no_second F hw G i)
  · by_cases q : ∃ U, (node y.plan w).op = .OfSet U
    exacts [.set q.choose_spec kn, (h.pace.sums W A al K R (once_of F O)).2 w hw ⟨o, not_exists.1 q⟩ (rd.trans_le passes_le.1) kn]
/-- The link at the end. -/
theorem Last.made (R : Slotted b.P) {l} (hl : l ∈ b.P.link) : l.after.val + 4 < rounds b.P ∧
    Made b.P T j l.after.val b.rid (b.views (l.after.val + 3)) (2 * (l.after.val + 4) + 1) := by
  obtain ⟨p, me, id, -, -, -, -, -, vw⟩ := h.same
  have dn := h.done.1
  have late := Bridge.late_link (p ▸ h.pace.firm) hl
  obtain ⟨g, i⟩ := h.pace.linking W A al K (p ▸ R) (p ▸ hl) h.done.2.1
  have := (passes_le (x := y)).1
  obtain ⟨-, i2, i3⟩ := i _ rfl
  rw [vw _ (by omega), ← (i3 (by omega)).2, ← p, ← me, ← id]
  exact ⟨p ▸ late, i2.pre, fun _ => i2.quot (by omega), fun _ => i2.list (by omega), fun _ => i2.rows (by omega)⟩

end Refine.SeedEngineFirm.Dispute.Owner.Wires
