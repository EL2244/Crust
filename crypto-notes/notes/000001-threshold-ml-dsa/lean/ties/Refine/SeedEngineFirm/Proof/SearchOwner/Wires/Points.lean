import Refine.SeedEngineFirm.Proof.SearchOwner.Wires.Step
/-! # The points of the table follow from seeds and table -/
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
open Refine.SeedEngineFirm.Honest.Gap (Cover From Sure sure_of shown_from not_blind)
open Refine.SeedEngineFirm.Honest.Parts (passes shown')
variable {aes : Cipher} {k : keys.Keys} {T : Table} {H : ℕ → Vec} {x y z : Member} {out reply : Bytes} {P : Plan} {u : Party} {ws : List Vec}

/-- The points and values that x draws. -/
abbrev seeded (aes : Cipher) (k : keys.Keys) (x : Member) : Mem := allDrawn aes x.plan k [x.rid]
theorem join_passes (G : Good x) (n : x.now = .Joining) : passes x = 0 := by
  obtain ⟨s, -, d, -⟩ := (G.2 (now_eq n nofun).1).1 (now_eq n nofun).2
  simp [passes, s, d]
/-- A reply: the state after it, and its places. -/
theorem Pace.took (h : Pace aes k T H x) (n : x.now = .Working) {a} (e : x.taken reply = .ok a) (go : a.1 = .ok () ∨ a.2.phase ≠ x.phase)
    (b : Back x reply) (c : T.Covers x.me a.2.mem) : x.stage = .Sent ∧ x.done < rounds x.plan ∧ ∃ E g o t p ph l more,
      a.2 = { x with mem := shown' x.plan E (places x.plan (x.done + 1)) x.mem, g := g, done := x.done + 1, stage := .Ready, views := x.views ++ [g]
                     more := more, link := o, tally := t, passed := p, phase := ph, works := l } ∧
      (∃ g', Party.weigh { x.toParty with mem := a.2.mem, g := g', done := x.done + 1, stage := .Ready } = .ok o) ∧
      ∀ p ∈ places x.plan (x.done + 1), ∀ u ∈ (step x.plan p).public, E p = T.publics u.val ∧ Values (step x.plan p).ring (step x.plan p).count.val (E p) ∧
        ∀ l < (loads x.plan (x.done + 1)).length, (loads x.plan (x.done + 1))[l]!.carry = .list p → (loads x.plan (x.done + 1))[l]!.senders.testBit x.me →
          decode (step x.plan p).ring (step x.plan p).count.val (cutAt x.plan (x.done + 1) x.me l x.sent[x.done + 1]!) = some (E p) := by
  have F := h.firm
  obtain ⟨s, ok, len, g, o, t, p, f, l, more, -, q, -⟩ := Bridge.taken_ok h.good n (h.track n).2.1 e go
  have hd := (((h.good.2 (now_eq n nofun).1).2.2 (now_eq n nofun).2).2.2 s).1
  obtain ⟨g', ew⟩ := Bridge.taken_link e s len ok
  obtain ⟨E, L, eq, -, all⟩ := Honest.Parts.after_eq F hd reply
  obtain ⟨rfl, there⟩ := all ok
  refine ⟨s, hd, E, g, o, t, p, f, l, more, eq ▸ q, ⟨g', by rw [q] at ew ⊢; exact ew⟩, fun p hp a ha => ?_⟩
  have r := Honest.Parts.shown_reply (E := E) (m := x.mem) F (fun q hq => ((F.mem_places (by omega) hd).1 hq).1) hp ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  obtain ⟨v, v1, v2, v3⟩ := b i hi
  have := (Honest.Whole.after_place F hd (fun i hi => Option.isSome_iff_ne_none.2 fun c => ok ⟨i, hi, c⟩) hi v2).1 a ha
  rw [eq, r] at this
  rw [q] at c
  exact ⟨r.symm.trans (eq ▸ c.publics a.val (eq ▸ r ▸ there _ hp)), this ▸ v1, this ▸ v3⟩
theorem Sends.sure (S : Sends aes k T x u z y out ws) (G : Good x) (n : x.now = .Working) (E : Entered x.plan) {m}
    (h : Sure T x.plan x.me m x.mem) : Sure T x.plan x.me m z.mem := by
  obtain ⟨e1, -, e2, e3, e4, -⟩ := S.link
  obtain ⟨a, o, ea, q⟩ := Honest.Parts.quiet_link (x := x.toParty.form) G.1.1 e1
  have := (Sure.form (a := x.toParty) G.1.1 h (Honest.Whole.prepared G n S.pre).before.waits.1).quiet (q E)
  rw [← show u.mem = a from congrArg (·.mem) ea] at this
  exact ⟨e2 ▸ this.points, e3 ▸ this.values, e4 ▸ this.publics⟩
/-- A wire that stands by now is there when the party is prepared. -/
theorem Sends.formed (S : Sends aes k T x u z y out ws) (G : Good x) (b : x.plan.run = false) (n : x.now = .Working) {w} (hw : w < x.plan.nodes.val.length)
    (r : (node x.plan w).ready.val = x.done) (g : (node x.plan w).op ≠ .Given)
    (dr : ∀ G a, (node x.plan w).op = .Drawn G a → DrawnFrom x.plan w .Source ∨ DrawnFrom x.plan w .Mask) : ¬ Honest.Whole.Blind x.plan w ∧
      (z.mem.points w).There ∧ (Local (node x.plan w).op → Knows x.plan w x.me → (z.mem.values w).There) := by
  have F := G.1.1
  have dr' G a (e : (node x.plan w).op = .Drawn G a ∨ (node x.plan w).op = .Second G a) := dr G a (e.resolve_right (Safe.no_second F hw G a))
  have left : Safe.Left x.plan x.done w := fun q hq a ha e => by
    rcases ((flows F).wires q hq a ha).2.2.2.2 with t | t
    · obtain ⟨G, i, o⟩ := t.drawn
      have N := (F.nodes w hw).2.2.2.2
      rw [← e, o.resolve_right (Safe.no_second F (e ▸ hw) G i)] at N
      have := (Safe.round_in (F.steps q hq)).1
      rw [e] at N
      omega
    · rw [e] at t; omega
  have a := (Honest.Whole.prepared G n S.pre).after
  obtain ⟨zp, zd, zm, -⟩ := S.same
  have M := a.mems
  have V := a.waits
  rw [zp, zd, zm] at M V
  have f e := (V.2 w hw e left).resolve_right fun c => by omega
  refine ⟨not_blind dr', ?_, fun e => (f e).2⟩
  rcases Safe.op_cases x.plan w with e | e | ⟨G, i, e⟩ | e
  exacts [absurd e g, M.points w hw left (.inr (.inl ⟨e, by omega⟩)), M.points w hw left (.inr (.inr (Safe.early_batch b (dr' G i e)))), (f e).1]
variable (W : Words64) {X : Ext} (A : Aes X aes) (al : Aligns X) (K : Either k)
include W A al
theorem typed (R : Member.Reached aes x) : ∃ s, Stands x.plan s x.mem := let ⟨_, ⟨_, r⟩, _⟩ := safeFirm_holds W X aes A al x R; ⟨_, r.store⟩
include K
theorem Pace.sure (h : Pace aes k T H x) (E : Entered x.plan) : Sure T x.plan x.me (seeded aes k x) x.mem ∧
    ∀ w < x.plan.nodes.val.length, (node x.plan w).ready.val < passes x → (node x.plan w).op ≠ .Given →
      (∀ G a, (node x.plan w).op = .Drawn G a → DrawnFrom x.plan w .Source ∨ DrawnFrom x.plan w .Mask) →
        From T x.plan x.me (seeded aes k x) w (T.points x.me w) := by
  have none {P j y} : Sure T P j y bare := ⟨fun _ _ _ t => absurd rfl t, fun _ _ _ _ t => absurd rfl t, fun _ _ t => absurd rfl t⟩
  induction h with
  | join x R n e => exact ⟨e ▸ none, fun _ _ c => by rw [join_passes (reached_good R) n] at c; omega⟩
  | pass x y reply h n e n' R c ih =>
    obtain ⟨-, -, v, rfl⟩ := pass_eq n e n'
    have d := (((h.good.2 (now_eq n nofun).1).1 (now_eq n nofun).2).2.2.1)
    refine ⟨((((ih E).1.drawn h.firm h.run .Source).drawn h.firm h.run .Mask).quiet (.trans ?_ ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩)),
      fun _ _ c => by simp [passes, d] at c⟩
    split
    exacts [Honest.Parts.quiet_start E, .refl]
  | send x y out h n e R c ih =>
    obtain ⟨u, z, ws, S⟩ := sends W A al K h n e c
    obtain ⟨m, w, l, ls, t, ey⟩ := S.shape
    have E' : Entered x.plan := by rwa [ey] at E
    obtain ⟨i1, i2⟩ := ih E'
    have sz := S.sure h.good n E' i1
    have : Sure T x.plan x.me (seeded aes k x) y.mem := by
      obtain ⟨hd, st, e | e⟩ := S.after <;> rw [e]
      · exact ⟨sz.points, sz.values, sz.publics⟩
      · exact Sure.drawn h.firm h.run (by exact ⟨sz.points, sz.values, sz.publics⟩) _
    rw [ey] at this ⊢
    refine ⟨this, fun w hw r g dr => ?_⟩
    by_cases lt : (node x.plan w).ready.val < x.done
    · exact i2 w hw (by simpa [passes, S.ready.1] using lt) g dr
    obtain ⟨nb, there, -⟩ := S.formed h.good h.run n hw (by simp only [passes, if_true] at r; omega) g dr
    exact S.cover.points w nb there ▸ sz.points w hw (absurd · g) there
  | take x reply a h n e go b R L c ih =>
    obtain ⟨s, hd, E', g, o, t, p, ph, l, more, q, -, rep⟩ := h.took n e go b c
    obtain ⟨_, St⟩ := typed W A al R
    rw [q] at E St c ⊢
    obtain ⟨i1, i2⟩ := ih E
    exact ⟨sure_of h.firm.toFramed St c fun w hw g => shown_from h.firm h.run hd i1 (fun p hp u hu => ⟨(rep p hp u hu).1, (rep p hp u hu).2.1⟩) hw g,
      fun w hw r => i2 w hw (by simpa [passes, s] using r)⟩
  | form x h s R c ih =>
    obtain ⟨-, ⟨_, r⟩, -⟩ := safeFirm_holds W X aes A al _ h.base.1
    exact ⟨Sure.form (a := x.toParty) h.firm (ih E).1 fun v hv => (r.waiting.2.2.2 v hv).2, (ih E).2⟩
  | gift x y h g R c _ ih =>
    obtain ⟨_, St⟩ := typed W A al R
    obtain ⟨m, e, -⟩ := Bridge.gift_grows h.firm g
    have em : y.mem = m := congrArg (·.mem) e
    have p : ∀ w, (node x.plan w).op ≠ .Given → y.mem.points w = x.mem.points w := fun w o => by
      cases g with
      | give u _ _ _ _ h => exact update_of_ne (fun e : w = u => o (e ▸ h.2.1)) ..
      | _ => rfl
    rw [e] at E St ⊢
    rw [em] at c p
    exact ⟨sure_of h.firm.toFramed St c fun w hw o => p w o ▸ (ih E).1.points w hw (absurd · o), (ih E).2⟩

end Refine.SeedEngineFirm.Dispute.Owner.Wires
