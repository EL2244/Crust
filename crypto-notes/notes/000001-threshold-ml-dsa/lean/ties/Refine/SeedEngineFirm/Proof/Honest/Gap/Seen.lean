import Refine.SeedEngineFirm.Proof.Honest.Gap.Paced
import Refine.SeedEngineFirm.Proof.Honest.Gap.From
/-! # The points of the table along the course -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Gap
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (batch_of link_ok in_batch IsRing now_eq Good At moves mem_moves flows)
open Whole (Keys Joint Sends Blind send_cases)
open Refine.SeedEngineFirm.Desk (shownAt)
variable {aes : Cipher} {k : ℕ → keys.Keys} {P : Plan} {T : Table} {x y z u : ℕ → Member} {d n w : ℕ} {m : ℕ → Bytes} {rid : Bytes}

theorem not_blind (h : ∀ G a, (node P w).op = .Drawn G a ∨ (node P w).op = .Second G a → DrawnFrom P w .Source ∨ DrawnFrom P w .Mask) : ¬ Blind P w := by
  rintro (⟨G, a, e, s⟩ | ⟨G, a, e, s⟩) <;> obtain ⟨G', a', e', s'⟩ | ⟨G', a', e', s'⟩ := h G a e <;>
    rcases e with e | e <;> rcases e' with e' | e' <;> cases e.symm.trans e' <;> cases s.symm.trans s'
/-- The replies that a party takes are those of the table. -/
theorem Gets.reply (F : FirmOk P) (hd : d < rounds P) (h : Gets aes k T P d y u m) {j} (hj : j ∈ members (preparers P)) (p : (y j).plan = P)
    (e : (y j).done = d) {q} (hq : q ∈ places P (d + 1)) : ∀ a ∈ (step P q).public,
      decode (step P q).ring (step P q).count.val (shownAt P ((listed (preparers P)).map m) (d + 1) q) = some (T.publics a.val) := by
  obtain ⟨now, c, reply, t, o⟩ := h j hj
  obtain ⟨ok, em, -⟩ := took now t
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
  obtain ⟨v, ev, eo⟩ := o i hi
  subst p e
  intro a ha
  have := (Whole.after_place F hd (fun i hi => Option.isSome_iff_ne_none.2 fun c => ok ⟨i, hi, c⟩) hi eo).1 a ha
  have lp := ((F.mem_places (by omega) hd).1 hq).1
  rw [ev, ← c.publics a.val (em ▸ this ▸ (has_of_decode (F.toFramed.sized lp).ring ev).there), em, this]
/-- The parties agree with the table, and its points on wires that stand before round n follow from seeds and table. -/
def Seen (aes : Cipher) (k : ℕ → keys.Keys) (T : Table) (P : Plan) (rid : Bytes) (x : ℕ → Member) (n : ℕ) : Prop :=
  ∀ j ∈ members (preparers P), (x j).rid = rid ∧ Sure T P j (allDrawn aes P (k j) [rid]) (x j).mem ∧
    ∀ w < P.nodes.val.length, (node P w).ready.val < n → (node P w).op ≠ .Given →
      (∀ G a, (node P w).op = .Drawn G a → DrawnFrom P w .Source ∨ DrawnFrom P w .Mask) → From T P j (allDrawn aes P (k j) [rid]) w (T.points j w)
variable (W : Words64) {X : Ext} (A : Aes X aes) (L : Aligns X) (b : P.run = false) (E : Entered P)
include W A L
theorem typed {a : Member} (R : Member.Reached aes a) (e : a.plan = P) : ∃ s, Stands P s a.mem :=
  let ⟨_, ⟨_, r⟩, _⟩ := safeFirm_holds W X aes A L a R; ⟨_, e ▸ r.store⟩
include b E
theorem Seen.sends (s : Paced aes k T P x d) (S : Sends aes k T P d x z y m) (c : ∀ j ∈ members (preparers P), T.Covers j (y j).mem)
    (h : Seen aes k T P rid x d) : Seen aes k T P rid y (d + 1) := fun j hj => by
  obtain ⟨id, sure, old⟩ := h j hj
  have C := s.common
  have G := C.good hj
  obtain ⟨-, p, me⟩ := C.each j hj
  have now := (S.all.state j hj).2.2.1
  have pre := (S.all.sent j hj).1
  obtain ⟨send, -, R⟩ := S.each j hj
  have F := C.firm
  obtain ⟨v, e1, -, e2, e3, e4, -⟩ := prepare_link G now pre
  have Q := Whole.prepared G now pre
  obtain ⟨a, o, ea, q⟩ := Parts.quiet_link (x := (x j).toParty.form) G.1.1 e1
  have sz : Sure T P j (allDrawn aes P (k j) [rid]) (z j).mem := by
    have := (Sure.form (a := (x j).toParty) G.1.1 (by rwa [p, me]) Q.before.waits.1).quiet (q (p.symm ▸ E))
    rw [p, me, ← show v.mem = a from congrArg (·.mem) ea] at this
    exact ⟨e2 ▸ this.points, e3 ▸ this.values, e4 ▸ this.publics⟩
  refine ⟨(send_cases G send).1.2.2.2.2.trans id, ?_, fun w hw r g dr => ?_⟩
  · obtain ⟨hd, st, e | e⟩ := sent_mem G now (p ▸ b) pre send <;> rw [e]
    · exact ⟨sz.points, sz.values, sz.publics⟩
    · rw [p, id]; exact Sure.drawn F b (by exact ⟨sz.points, sz.values, sz.publics⟩) _
  by_cases lt : (node P w).ready.val < d
  · exact old w hw lt g dr
  have dr' G a (e : (node P w).op = .Drawn G a ∨ (node P w).op = .Second G a) := dr G a (e.resolve_right (Safe.no_second F hw G a))
  have left : Safe.Left P d w := fun q hq a ha e => by
    rcases ((flows F).wires q hq a ha).2.2.2.2 with t | t
    · obtain ⟨G, i, o⟩ := t.drawn
      have N := (F.nodes w hw).2.2.2.2
      rw [← e, o.resolve_right (Safe.no_second F (e ▸ hw) G i)] at N
      have := (Safe.round_in (F.steps q hq)).1
      rw [e] at N
      omega
    · rw [e] at t; omega
  have there : ((z j).mem.points w).There := by
    have a := Q.after
    obtain ⟨⟨zp, zm, -⟩, zd, -⟩ := Q.keeps
    have M := a.mems
    have V := a.waits
    rw [zp, zd, p, (s.each j hj).1] at M V
    rcases Safe.op_cases P w with e | e | ⟨G, i, e⟩ | e
    exacts [absurd e g, M.points w hw left (.inr (.inl ⟨e, by omega⟩)), M.points w hw left (.inr (.inr (Safe.early_batch b (dr' G i e)))),
      ((V.2 w hw e left).resolve_right fun c => by omega).1]
  exact (cover_before G now pre send (c j hj)).points w (p ▸ not_blind dr') there ▸ sz.points w hw (absurd · g) there
omit E in
theorem Seen.gets (C : Joint aes k P y) (C' : Joint aes k P u) (hd : d < rounds P) (e : ∀ j ∈ members (preparers P), (y j).done = d)
    (K : Gets aes k T P d y u m) (h : Seen aes k T P rid y n) : Seen aes k T P rid u n := fun j hj => by
  obtain ⟨id, sure, old⟩ := h j hj
  have F := C.firm
  have p := (C.each j hj).2.1
  have rep := fun q => K.reply F hd hj p (e j hj) (q := q)
  obtain ⟨now, c, reply, t, -⟩ := K j hj
  obtain ⟨ok, em, -⟩ := took now t
  obtain ⟨s, St⟩ := typed W A L (C'.each j hj).1 (C'.each j hj).2.1
  refine ⟨(take_done now t).2.2.2.2.2.trans id, sure_of F.toFramed St c fun w hw g => ?_, old⟩
  obtain ⟨E, l, q, -, all⟩ := Parts.after_eq (C.good hj).1.1 (by rw [p, e j hj]; exact hd) reply
  obtain ⟨rfl, there⟩ := all ok
  rw [q, p, e j hj] at em
  rw [p, e j hj] at there
  rw [em] at c ⊢
  refine shown_from F b hd sure (fun q hq a ha => ?_) hw g
  have r := Parts.shown_reply (E := E) (m := (y j).mem) F (fun q hq => ((F.mem_places (by omega) hd).1 hq).1) hq ha
  have := r.symm.trans (c.publics a.val (r ▸ there q hq))
  exact ⟨this, this ▸ ⟨_, rep q hq a ha⟩⟩
theorem Paced.seen (h : Paced aes k T P x d) : ∃ rid, Seen aes k T P rid x d := by
  induction h with
  | first x y C C' e =>
    obtain ⟨j0, h0⟩ := Whole.someone C.firm
    refine ⟨(x j0).rid, fun j hj => ?_⟩
    obtain ⟨now, em, n, c, reply, t⟩ := e j hj
    obtain ⟨-, -, -, ⟨hd, q⟩, -⟩ := (join_pass now t).resolve_left fun c => n c.1
    have id := (C.same j hj j0 h0).2
    refine ⟨(Whole.join_take now t).1.2.2.2.2.trans id, ?_, fun _ _ c => absurd c (Nat.not_lt_zero _)⟩
    rw [(C.each j hj).2.1, id, em] at q
    have := ((show Sure T P j (allDrawn aes P (k j) [(x j0).rid]) bare from
      ⟨fun _ _ _ t => absurd rfl t, fun _ _ _ _ t => absurd rfl t, fun _ _ t => absurd rfl t⟩).drawn C.firm b .Source).drawn C.firm b .Mask
    rw [q]
    refine this.quiet (.trans ?_ ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
    split
    exacts [Parts.quiet_start E, .refl]
  | round x d z y m w s S c K C ih =>
    obtain ⟨rid, h⟩ := ih
    obtain ⟨j0, h0⟩ := Whole.someone C.firm
    have hd := (Whole.sent_is (s.common.good h0) (S.all.state j0 h0).2.2.1 (S.each j0 h0).1).1
    rw [(s.each j0 h0).1, (s.common.each j0 h0).2.1] at hd
    have sc j hj := send_cases (s.common.good hj) (S.each j hj).1
    exact ⟨rid, (h.sends W A L b E s S c).gets W A L b (s.common.keeps fun j hj => ⟨(S.each j hj).2.2, (sc j hj).1⟩) C hd
      (fun j hj => (sc j hj).2.1.trans (s.each j hj).1) K⟩
  | alone x d j y s hj a c C ih =>
    obtain ⟨rid, h⟩ := ih
    refine ⟨rid, fun l hl => ?_⟩
    by_cases q : l = j
    swap
    · rw [update_of_ne q]; exact h l hl
    subst q
    obtain ⟨id, sure, old⟩ := h l hl
    have G := s.common.good hl
    obtain ⟨-, p, me⟩ := s.common.each l hl
    obtain ⟨_, St⟩ := typed W A L (C.each l hl).1 (C.each l hl).2.1
    rw [update_self] at St ⊢
    refine ⟨(Whole.alone_keeps G.1.1 a).1.2.2.2.2.trans id, ?_, old⟩
    cases a with
    | settle _ e =>
      unfold Member.settle at e
      split at e <;> cases e
      obtain ⟨-, ⟨_, r⟩, -⟩ := safeFirm_holds W X aes A L _ (s.common.each l hl).1
      have := Sure.form (a := (x l).toParty) G.1.1 (by rwa [p, me]) fun v hv => (r.waiting.2.2.2 v hv).2
      rwa [p, me] at this
    | gift v g _ =>
      refine sure_of C.firm.toFramed St c fun w hw o => ?_
      suffices ((x l).on v).mem.points w = (x l).mem.points w from this ▸ sure.points w hw (absurd · o)
      cases g with
      | give u _ _ _ _ h => exact update_of_ne (fun e : w = u => o (p ▸ e ▸ h.2.1)) ..
      | _ => rfl
    | pour t Q _ u _ _ _ e => rw [Member.pour, if_neg fun c => (batch_of C.firm b).alone.1 (p ▸ c.2.1)] at e; cases e

end Refine.SeedEngineFirm.Honest.Gap
